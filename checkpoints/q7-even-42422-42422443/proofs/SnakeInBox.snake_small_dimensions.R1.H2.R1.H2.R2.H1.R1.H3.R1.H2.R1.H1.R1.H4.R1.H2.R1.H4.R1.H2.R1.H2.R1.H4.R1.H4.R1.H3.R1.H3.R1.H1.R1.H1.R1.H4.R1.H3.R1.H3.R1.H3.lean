import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s39664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902529086) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 94561624227845) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139100906021037) (lf 9371783754641110941742) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810643) (lf 6493947545257412608012) (lf 1810643) (lf 1810643))) (node (node (lf 1646725) (lf 3195173) (lf 1646725) (lf 1646725)) (node (lf 12416524453) (lf 125351842578437) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 9298167937122211463254) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821465) (lf 1153009475469443092) (lf 17248821465) (lf 17248821465))) (node (node (lf 11879456911) (lf 3424597) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221927) (lf 12482723894) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1022405086409916438) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 7010555469509138186272) (lf 811051) (lf 811051))) (node (node (lf 10268893333) (lf 3539327) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 17046683760) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 1044959919260631078) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 1153025970023153712) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1138823) (lf 3293443) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1144008872278605868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 1144013269855240244) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 6936804511016068513804) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3522861) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 113260301500446) (lf 12550791339) (lf 12550791339)) (node (lf 1630279) (lf 1022401787203895308) (lf 1630279) (lf 1630279)) (node (lf 64328208785445) (lf 6493947550754970746902) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 125356808634426) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906480325) (lf 1022407285701640218) (lf 15906480325) (lf 15906480325)) (node (lf 8389533805) (lf 7231979448788838760480) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671579275) (lf 12080701492) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407757334) (lf 8412553054010376405022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 1022421581366280248) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800631) (lf 1153025970828460092) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 98963563118597) (lf 1368103) (lf 1368103)) (node (lf 105015844126878) (lf 9371900854828492554298) (lf 105015844126878) (lf 105015844126878)) (node (lf 1761487) (lf 7010438366023221690382) (lf 1761487) (lf 1761487))) (node (node (lf 918813498284261508) (lf 3391803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511147) (lf 117659287601196) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489772093574) (lf 1022399588314824718) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 6936768487716607623190) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 954846693886673028) (lf 3457387) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 123159127523406) (lf 1466419) (lf 1466419)) (node (lf 1958095) (lf 1022418281220735008) (lf 1958095) (lf 1958095)) (node (lf 1957999) (lf 6789194542823244169252) (lf 1957999) (lf 1957999))) (node (node (lf 10551816850933027127318) (lf 14362001413) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 94905178124558541550665754) (lf 9372080983420424912926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430134423) (lf 1044938474623098940) (lf 14430134423) (lf 14430134423)) (node (lf 17248887001) (lf 1153042464174211142) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 335877) (lf 3277079) (lf 335877) (lf 335877)) (node (lf 1384489) (lf 102263641997370) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010400) (lf 9371954907919625748556) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 193520556769312) (lf 8117414147233648443406) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 113811198697611) (lf 3293509) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488486564) (lf 126455514972206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777865) (lf 1022401787740766228) (lf 1777865) (lf 1777865)) (node (lf 62129454227529) (lf 7969714100451206758426) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 14362214486) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1022421580024102948) (lf 1728595) (lf 1728595)) (node (lf 1144045712428351662) (lf 8560118003799113007142) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 105014032031887) (lf 917511) (lf 105014032031887) (lf 105014032031887)) (node (lf 846779546229620890) (lf 7896161321232462676012) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691792317210438467608) (lf 140752723689542) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14020088513050675216444)))) (node (node (node (node (lf 548871) (lf 17249067199) (lf 548871) (lf 548871)) (node (lf 123156108083344) (lf 918828890909671468) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 1144013269854765108) (lf 138551150198964) (lf 138551150198964)) (node (lf 1728715) (lf 7010483400919983849484) (lf 1728715) (lf 1728715))) (node (node (lf 1384601) (lf 3326245) (lf 1384601) (lf 1384601)) (node (lf 15637881001) (lf 126452763590758) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115943860034904068) (lf 1144031961552912470) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 1153018271562596372) (lf 1859683) (lf 1859683))) (node (node (lf 1187981) (lf 3178841) (lf 1187981) (lf 1187981)) (node (lf 105015105904807) (lf 14362001462) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124504285601153092) (lf 1022418280549646358) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941731) (lf 1153018272367902752) (lf 1941731) (lf 1941731))) (node (node (lf 10805780629) (lf 10603446279) (lf 10805780629) (lf 10805780629)) (node (lf 828761849185206420) (lf 7895981169550786134046) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 102762974726248130400632900) (lf 1022420481317765168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 1153042462697816112) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 927837189676056622) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 34638576148511) (lf 1008919572671742006) (lf 34638576148511) (lf 34638576148511)) (node (lf 139103322218709) (lf 1153022669072302092) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 11476885643) (lf 3309873) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 125354929586206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630151012419) (lf 1022413881831981068) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076771388835266596) (lf 7969687076654419230742) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (node (lf 3288703017) (lf 139650460008506) (lf 3288703017) (lf 3288703017)) (node (lf 15906480269) (lf 846761398985261082) (lf 15906480269) (lf 15906480269)) (node (lf 7315693645) (lf 1153025968949411872) (lf 7315693645) (lf 7315693645))) (node (node (lf 837756402512576650) (lf 12483338298) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772813353) (lf 7896125284738862252062) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419557713788998) (lf 1022438074040942648) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089207) (lf 1153030368875036732) (lf 2089207) (lf 2089207)))) (node (node (node (lf 122887) (lf 3260687) (lf 122887) (lf 122887)) (node (lf 56628540203047) (lf 102263507337270) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650795946142) (lf 8486511182484352008250) (lf 139650795946142) (lf 139650795946142)) (node (lf 1695903) (lf 6789095451536813932558) (lf 1695903) (lf 1695903))) (node (node (lf 1171471) (lf 3244349) (lf 1171471) (lf 1171471)) (node (lf 103915460059277) (lf 11543642156) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 1022408384407977998) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 7010609507207108591638) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 138552290541646) (lf 3691405347) (lf 3691405347)) (node (lf 13893197967) (lf 1022421579755667488) (lf 13893197967) (lf 13893197967)) (node (lf 7584210991) (lf 1153018272636338212) (lf 7584210991) (lf 7584210991))) (node (node (lf 88521357615255) (lf 15033475168) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559987) (lf 9371756731943835041836) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 140750105829436) (lf 135804116066455) (lf 135804116066455)) (lf 140753999036632))) (node (node (node (lf 598033) (lf 3162395) (lf 598033) (lf 598033)) (node (lf 7046766631) (lf 1135019265209892940) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 1008919573745631310) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 1153040261392826382) (lf 15101304993) (lf 15101304993))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488437388) (lf 12080037940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 1022413882368851988) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 7010609509406131847194) (lf 15638257833) (lf 15638257833))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 126458870415456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745107) (lf 1022438072698765348) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 6936804530807277813808) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671546511) (lf 16912449543) (lf 10671546511) (lf 10671546511)) (node (lf 4094124077) (lf 963864885774172204) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 1044959922884509788) (lf 14564384981) (lf 14564384981)) (lf 141304224653501)))) (node (node (node (node (lf 286739) (lf 17249067261) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1008900883457245228) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 8560009903114404757516) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3260711) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 139646903238768) (lf 3959808043) (lf 3959808043)) (node (lf 117111747322053) (lf 1035953266137808996) (lf 117111747322053) (lf 117111747322053)) (node (lf 811043) (lf 7231970434992514236436) (lf 811043) (lf 811043))) (node (node (lf 1204243) (lf 3293529) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 917558) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 1022424877619511318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 8560118000500578123808) (lf 1958091) (lf 1958091))) (node (node (lf 14563942553) (lf 11543830572) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930775) (lf 810734801861902366) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530389) (lf 1022435874480783408) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566549) (lf 7969849224932702535736) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1144009971924451374) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 1135030259721961526) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843415) (lf 1153030365653811212) (lf 1843415) (lf 1843415))) (node (node (lf 9887652990688889487364) (lf 3359031) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350157) (lf 139648580960286) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 1022421578413490188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062977070778040484) (lf 6936696430122569564182) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10182836929063844724740) (lf 3424615) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 91882494582086001678942224) (lf 123158993305676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1695823) (lf 1022425977399590938) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1153029267484344352) (lf 7315497005) (lf 7315497005))) (node (node (lf 34636831121435) (lf 13691314252) (lf 34636831121435) (lf 34636831121435)) (node (lf 11511025036863824265240) (lf 963857189192777758) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384979) (lf 1022421581634715708) (lf 14564384979) (lf 14564384979)) (node (lf 17114783959) (lf 1153049060572987452) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3195157) (lf 1171591) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 8926396470) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228325425) (lf 9371972912422530613306) (lf 4228325425) (lf 4228325425)) (node (lf 17114521759) (lf 6789122473134578204686) (lf 17114521759) (lf 17114521759))) (node (node (lf 81604190059559036492267526) (lf 3473729) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 11677384750) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 1022420479036063758) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 1153025968278323222) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 47832447049751) (lf 3506545) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (node (lf 15101173961) (lf 1022438072430329888) (lf 15101173961) (lf 15101173961)) (node (lf 8523735119) (lf 7010609514903689986084) (lf 8523735119) (lf 8523735119))) (node (node (lf 88521357582479) (lf 15301640199) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399648923) (lf 8264979109117012951084) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603593) (lf 1022425980218163268) (lf 48934106603593) (lf 48934106603593)) (lf 140753059381432))) (node (node (node (lf 79791760605869320014184452) (lf 3359007) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 1026937269984591877) (lf 3825606697) (lf 3825606697)) (node (lf 14161584323) (lf 963886876006727764) (lf 14161584323) (lf 14161584323)) (node (lf 2105569) (lf 1153003977911222292) (lf 2105569) (lf 2105569))) (node (node (lf 1140973581) (lf 3375437) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994319) (lf 116560312827956) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980291) (lf 1022421578950361108) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 1153030366593335322) (lf 909421) (lf 909421))) (node (node (lf 5972893719) (lf 3506557) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 126459138850916) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1022418281623388198) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 1153022671488221232) (lf 974965) (lf 974965))) (node (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 9371972904725949218860) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622493385) (lf 6493893502061884063756) (lf 123709622493385) (lf 123709622493385)) (lf 140754468831420)))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 94565516541957) (lf 12013887651) (lf 12013887651)) (node (lf 8523341883) (lf 8486511179185817124916) (lf 8523341883) (lf 8523341883)) (node (lf 68725718556749) (lf 1153011673955860492) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 2885902347) (lf 3391789) (lf 2885902347) (lf 2885902347)) (node (lf 11611234467) (lf 98966650126366) (lf 11611234467) (lf 11611234467)) (node (lf 8412634141899923931268) (lf 1144052852273938544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 7231979442191768993812) (lf 1859747) (lf 1859747))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 113262180548666) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980237) (lf 1044959918186889238) (lf 13758980237) (lf 13758980237)) (node (lf 1663147) (lf 7305757417884556427296) (lf 1663147) (lf 1663147))) (node (node (lf 1270031589404983306) (lf 11678048302) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 93694038668630720082395158) (lf 1144001175226859550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 140752723509296) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 7231979464182001549372) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 954862085975212084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911243935) (lf 7896125300132025040954) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101255887) (lf 5682272792713718054926) (lf 15101255887) (lf 15101255887))) (node (node (lf 9887797121270329483268) (lf 3522871) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238059478307651596) (lf 102266124582956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023109831) (lf 1022438071088152588) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 8560009908611962896406) (lf 1892455) (lf 1892455))) (node (node (lf 10182981059645284720644) (lf 3228009) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318457409704) (lf 138552156323916) (lf 97318457409704) (lf 97318457409704)) (node (lf 13893197967) (lf 140752723329050) (lf 13893197967) (lf 13893197967)) (node (lf 16980484301) (lf 1153040262600785952) (lf 16980484301) (lf 16980484301))) (node (node (lf 17044242358287) (lf 13825531982) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 8486529181489698734110) (lf 1531963) (lf 1531963)) (node (lf 14564384919) (lf 1022425979681292348) (lf 14564384919) (lf 14564384919)) (node (lf 17249001657) (lf 8117540274411494113342) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 139271) (lf 3326229) (lf 139271) (lf 139271)) (node (lf 8486285992611741450374) (lf 954865384510095418) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094107681) (lf 8486466156383682871372) (lf 4094107681) (lf 4094107681)) (node (lf 53332555800609) (lf 1153012773601722382) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81605370723245044522893318) (lf 3178821) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884133) (lf 116559910174766) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 1022438071222370318) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 6493974574551758274586) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546408279848181766) (lf 3424627) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (node (lf 113263389507728) (lf 1022413883442593828) (lf 113263389507728) (lf 113263389507728)) (node (lf 16040911055) (lf 8117450188125295378468) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805829775) (lf 15435874311) (lf 10805829775) (lf 10805829775)) (node (lf 102816351084699) (lf 918828889500385324) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792317210438565960) (lf 140752723673156) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2072701))) (node (node (node (lf 1646727) (lf 3211553) (lf 1646727) (lf 1646727)) (node (lf 11879653543) (lf 1135023663256404052) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 9371972926716181774420) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 6789122476433113088020) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 3288473613) (lf 3408207) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155307) (lf 126455917625396) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695947) (lf 1022438071625023508) (lf 1695947) (lf 1695947)) (node (lf 892971) (lf 7010501426313609642016) (lf 892971) (lf 892971))) (node (node (lf 3825475609) (lf 3408255) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995733) (lf 15435956326) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 1022424878693253158) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 7305766433879904206896) (lf 974899) (lf 974899))) (node (node (lf 6509830169) (lf 1035914784774340638) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810925) (lf 9371756733043346669614) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564368537) (lf 1153002877862707212) (lf 14564368537) (lf 14564368537)) (lf 1720444884832141422))))) (node (node (node (node (node (lf 155653) (lf 17249067255) (lf 155653) (lf 155653)) (node (lf 123156108132504) (lf 94566925910060) (lf 123156108132504) (lf 123156108132504)) (node (lf 139100905971885) (lf 954858786031042606) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810635) (lf 1153006176397639692) (lf 1810635) (lf 1810635))) (node (node (lf 1253521) (lf 3227941) (lf 1253521) (lf 1253521)) (node (lf 15637749925) (lf 125353251962980) (lf 15637749925) (lf 15637749925)) (node (lf 97926090784102505085681668) (lf 8486529212276024311894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272225) (lf 6789140490831622602772) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187983) (lf 3490133) (lf 1187983) (lf 1187983)) (node (lf 105015240155279) (lf 13690830902) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 1022407285433204758) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 7231916398394055458848) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 1105925) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 140752723427366) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 1153029268558086192) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1144008872412823596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 7010591487311040937996) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403045515) (lf 3408175) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 116558836432926) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 1022405085738827788) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 6789095455934860443670) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (node (lf 3288719405) (lf 126456320278586) (lf 3288719405) (lf 3288719405)) (node (lf 13758931085) (lf 1022408385213284378) (lf 13758931085) (lf 13758931085)) (node (lf 7584194637) (lf 7305766425083811184672) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550660251) (lf 442373) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730988573316399126) (lf 837756399626174494) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573102740) (lf 1022424879901212728) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798679) (lf 7969876248729490063420) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 98964972896308) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650796044462) (lf 9298122885732774887482) (lf 139650796044462) (lf 139650796044462)) (node (lf 2089175) (lf 1153003977508569102) (lf 2089175) (lf 2089175))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489704943750) (lf 1022401787338113038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 7010555464011580047382) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822230218758660702340) (lf 3506539) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 125358150811726) (lf 3691421747) (lf 3691421747)) (node (lf 1695887) (lf 846764697520144416) (lf 1695887) (lf 1695887)) (node (lf 7584211047) (lf 6936768495413189017636) (lf 7584211047) (lf 7584211047))) (node (node (lf 10551816850933027127310) (lf 14362386518) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178124558541550600218) (lf 8264925065921484406828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 1044959920737026108) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 1153042465382170712) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 598021) (lf 3293463) (lf 598021) (lf 598021)) (node (lf 2751782949) (lf 1135009369605242938) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969645944864) (lf 8265096221399022469198) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101305049) (lf 1153024868229808142) (lf 15101305049) (lf 15101305049))) (node (node (lf 113811198828687) (lf 3342661) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707655931444491223180) (lf 11677859886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1908937) (lf 1022405086275698708) (lf 1908937) (lf 1908937)) (node (lf 13282128667113555558440) (lf 1153009475872096282) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 963853893275631750) (lf 3187075) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638464533) (lf 138552827412566) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1022424878559035428) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 1153022670817132582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579279) (lf 1106032) (lf 10671579279) (lf 10671579279)) (node (lf 855786745484361882) (lf 954857686519414828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691792317210304249880) (lf 1022438076188426328) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 14020088513050138345532)))) (node (node (node (node (lf 155659) (lf 17114783935) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 927836086473162757) (lf 1335331) (lf 1335331)) (node (lf 138551150198956) (lf 8264979113515059462196) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728667) (lf 7231844329804901122060) (lf 1728667) (lf 1728667))) (node (node (lf 1646745) (lf 3162407) (lf 1646745) (lf 1646745)) (node (lf 1400875) (lf 1135033558861054054) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 8486529217773582450784) (lf 117111747289283) (lf 117111747289283)) (node (lf 827491) (lf 7010591491709087449108) (lf 827491) (lf 827491))) (node (node (lf 11879587985) (lf 3211609) (lf 11879587985) (lf 11879587985)) (node (lf 96218744414351) (lf 15033172022) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 846759199962005526) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941707) (lf 6936804522011184791584) (lf 1941707) (lf 1941707))) (node (node (lf 12416393365) (lf 10604306462) (lf 12416393365) (lf 12416393365)) (node (lf 846776247694688404) (lf 9371720695450234617886) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974708232082422267924) (lf 1022421580829409328) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 1153049059767681072) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 95666438012974) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 113257214492726) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218701) (lf 7010609501709550452748) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 13624369291) (lf 3424565) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 126454441230366) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 1022418279878557708) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 1153006177068728342) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 113263388508236) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 1022420479841370138) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 7305793446681575456800) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 8486430102297896402974) (lf 3825655849) (lf 3825655849)) (node (lf 12618104419557713788950) (lf 1044959920468590648) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023655) (lf 8117540273311982485564) (lf 2023655) (lf 2023655)))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 116557158711350) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 1008908578629353530) (lf 4228358201) (lf 4228358201)) (node (lf 2089119) (lf 7010456380421731205134) (lf 2089119) (lf 2089119))) (node (node (lf 25840603766799) (lf 3350935) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511141) (lf 138550008840236) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1022413881966198798) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 8117414151631694954518) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 47830836387863) (lf 3441009) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 139651802185806) (lf 3691405331) (lf 3691405331)) (node (lf 13893165199) (lf 1022424878290599968) (lf 13893165199) (lf 13893165199)) (node (lf 8523735143) (lf 7010591500505180471332) (lf 8523735143) (lf 8523735143))) (node (node (lf 88521357615247) (lf 15033491552) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559979) (lf 918828887084285996) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076770979996205891734) (lf 1022424880303865918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753999036600))) (node (node (node (lf 335897) (lf 3195163) (lf 335897) (lf 335897)) (node (lf 3288670245) (lf 963883575726948357) (lf 3288670245) (lf 3288670245)) (node (lf 97322144410151951708749891) (lf 1026933972255146062) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843417) (lf 1153042460416114702) (lf 1843417) (lf 1843417))) (node (node (lf 7600842271574581174406) (lf 3260743) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (node (lf 5302214723) (lf 1022418280415428628) (lf 5302214723) (lf 5302214723)) (node (lf 15638241481) (lf 1153024869035114522) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 15033303136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916739) (lf 1044959919126413348) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662171696) (lf 7010591507102250238000) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (node (lf 8389107771) (lf 9371909854331165917228) (lf 8389107771) (lf 8389107771)) (node (lf 15101272279) (lf 140752723869788) (lf 15101272279) (lf 15101272279)) (lf 141304224522429)))) (node (node (node (node (lf 548883) (lf 17249067233) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1026915279751708677) (lf 12013838499) (lf 12013838499)) (node (lf 4228341815) (lf 954862084565925940) (lf 4228341815) (lf 4228341815)) (node (lf 53332555767885) (lf 1153009474932572172) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 1006739467) (lf 3309863) (lf 1006739467) (lf 1006739467)) (node (lf 3959775267) (lf 1144052852743716988) (lf 3959775267) (lf 3959775267)) (node (lf 125908377215173) (lf 9371981942711529554020) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876195) (lf 7969840197942238478356) (lf 1876195) (lf 1876195))) (node (node (lf 1543675923) (lf 3342681) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 16912449590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601103884) (lf 1022425977131155478) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958059) (lf 1153022670414479392) (lf 1958059) (lf 1958059))) (node (node (lf 14564139161) (lf 11677319173) (lf 14564139161) (lf 14564139161)) (node (lf 31339772698647) (lf 9297969747952281223198) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 1022438073504071728) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566517) (lf 8560145035292481929272) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597603) (lf 3260681) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 98964972421172) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 1144037459110920246) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843407) (lf 1153040261258608652) (lf 1843407) (lf 1843407))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 95669054717996) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768226848774) (lf 1022424876948422668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 7010483406417541988374) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10182981044251920580612) (lf 3457383) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318524526761) (lf 125358016593996) (lf 97318524526761) (lf 97318524526761)) (node (lf 1504262753983479878) (lf 1022435873004388378) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16980484325) (lf 8560181050895361425440) (lf 16980484325) (lf 16980484325))) (node (node (lf 18144022421519) (lf 13825064965) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622761) (lf 9371909846634584522782) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 882808887701962812) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7969876249829001691198) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 138547391594550) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228325409) (lf 1135009369001164858) (lf 4228325409) (lf 4228325409)) (node (lf 17114456223) (lf 7010483402019495477262) (lf 17114456223) (lf 17114456223))) (node (node (lf 81605370651179753903570950) (lf 3522881) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 102266258800686) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 1022424877082640398) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1153030366324899862) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 3539313) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 126458065109076) (lf 12148170915) (lf 12148170915)) (node (lf 15101173905) (lf 1044959918857977888) (lf 15101173905) (lf 15101173905)) (node (lf 8523735087) (lf 1153024869706203172) (lf 8523735087) (lf 8523735087))) (node (node (lf 105014166282391) (lf 15301927012) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399583387) (lf 9371783753541599313964) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106603545) (lf 1022435875822960708) (lf 48934106603545) (lf 48934106603545)) (lf 1024123))) (node (node (node (lf 1187975) (lf 3490079) (lf 1187975) (lf 1187975)) (node (lf 7046832169) (lf 1026937272199315540) (lf 7046832169) (lf 7046832169)) (node (lf 13624729795) (lf 8486511196778003169364) (lf 13624729795) (lf 13624729795)) (node (lf 1843361) (lf 1153006176934510612) (lf 1843361) (lf 1843361))) (node (node (lf 2214731791) (lf 3457357) (lf 2214731791) (lf 2214731791)) (node (lf 34637770711055) (lf 117659824472116) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679563) (lf 1022424877485293588) (lf 1679563) (lf 1679563)) (node (lf 893027) (lf 1153049058291286042) (lf 893027) (lf 893027))) (node (node (lf 2214797333) (lf 3539325) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 15301738596) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 846767996055027750) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 7010609521500759752752) (lf 958547) (lf 958547))) (node (node (lf 2214846489) (lf 17046757502) (lf 2214846489) (lf 2214846489)) (node (lf 4094074925) (lf 9371981911925203976236) (lf 4094074925) (lf 4094074925)) (node (lf 15101272277) (lf 6936615359831718608908) (lf 15101272277) (lf 15101272277)) (lf 140754468700348)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 94566926385196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309039) (lf 9298167918430513791028) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 7231916387398939181068) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3440941) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 10603642910) (lf 12550774955) (lf 12550774955)) (node (lf 8412670170696942895236) (lf 1022395190134030348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7969849205141493235732) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 116560715481146) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 140747555495958) (lf 121509793849541) (lf 121509793849541)) (node (lf 1071986468854513834) (lf 7969840204539308245024) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855654) (lf 7527109338470707314718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990910679573217476) (lf 140749300523056) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 7969849227131725791292) (lf 2023543) (lf 2023543)))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 1026919680013271092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 9371864826031473524794) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101255839) (lf 5903633721598635327502) (lf 15101255839) (lf 15101255839))) (node (node (lf 112711552835723) (lf 3178809) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7896134315035445444742) (lf 1044959917515800588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 1153009475603660822) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136283283) (lf 3260777) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457409680) (lf 139651667968076) (lf 97318457409680) (lf 97318457409680)) (node (lf 1695943) (lf 1022407286104293408) (lf 1695943) (lf 1695943)) (node (lf 16980484269) (lf 8560280130087163756576) (lf 16980484269) (lf 16980484269))) (node (node (lf 34636696870935) (lf 14227767301) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638710399003) (lf 9371972897029367824414) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415303) (lf 972880880249536572) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 1153040264614051902) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 204807) (lf 3162391) (lf 204807) (lf 204807)) (node (lf 1035920284480454790) (lf 1026922978548154426) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4094042145) (lf 8412724216084984234060) (lf 4094042145) (lf 4094042145)) (node (lf 193520556802136) (lf 7010555459613533536270) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 96216999387275) (lf 3195205) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646789) (lf 1044959917650018318) (lf 1646789) (lf 1646789)) (node (lf 57731273498665) (lf 6789122479731647971354) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 118207768879251) (lf 3473779) (lf 118207768879251) (lf 118207768879251)) (node (lf 837768498751226002) (lf 123159664394326) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159128408208) (lf 1022418281489170468) (lf 123159128408208) (lf 123159128408208)) (node (lf 16040911023) (lf 6789194543922755797030) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221098) (lf 9371864818334892130348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103971162662587912732344344) (lf 1022435875957178438) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 68727329235005))) (node (node (node (lf 1187973) (lf 3244321) (lf 1187973) (lf 1187973)) (node (lf 12416524455) (lf 117655261069317) (lf 12416524455) (lf 12416524455)) (node (lf 42336097181763) (lf 1035944470044786772) (lf 42336097181763) (lf 42336097181763)) (node (lf 17248821469) (lf 6936696429023057936404) (lf 17248821469) (lf 17248821469))) (node (node (lf 3288604689) (lf 3440975) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510351) (lf 12080513076) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 6936723457217891975200) (lf 909411) (lf 909411))) (node (node (lf 5972959257) (lf 3441023) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076883) (lf 1022425978204897318) (lf 51133264076883) (lf 51133264076883)) (node (lf 811059) (lf 7969849220534656024624) (lf 811059) (lf 811059))) (node (node (lf 6509830161) (lf 1144001175697211422) (lf 6509830161) (lf 6509830161)) (node (lf 11658900734477227950124) (lf 837765192095285294) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101272265) (lf 5903633720499123699724) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529086))))) (node (node (node (node (node (lf 90119) (lf 141304358953151) (lf 90119) (lf 90119)) (node (lf 123156108132496) (lf 837764097616855084) (lf 123156108132496) (lf 123156108132496)) (node (lf 103916332548268) (lf 1008901981559586862) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810587) (lf 6493974566855176880140) (lf 1810587) (lf 1810587))) (node (node (lf 1384593) (lf 3260709) (lf 1384593) (lf 1384593)) (node (lf 12416589993) (lf 1135032459349426276) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 1026938370301657174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 7010501419716539875348) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10805715085) (lf 3408215) (lf 10805715085) (lf 10805715085)) (node (lf 131404458762415) (lf 13825065014) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458639373) (lf 1022408384944848918) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 7305703374689027883040) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 10603446277) (lf 12416393367) (lf 12416393367)) (node (lf 846777897163571364) (lf 7527046288075924013086) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972254741) (lf 1022418282294476848) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1153030368069730352) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 95666571755566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 1135009369000722486) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 7231952416195958210572) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3440943) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 117658348077086) (lf 12550758563) (lf 12550758563)) (node (lf 56630687899719) (lf 1022407284762116108) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 6936669408524805292054) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 12483166266) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906611405) (lf 1022413882771505178) (lf 15906611405) (lf 15906611405)) (node (lf 7584194605) (lf 7969849211738563002400) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627475) (lf 1089590) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 9297996769550045495326) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1022425979412856888) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 8117450201319434911804) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 1135006071070359604) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650796044446) (lf 9371909862027747311674) (lf 139650796044446) (lf 139650796044446)) (node (lf 1761439) (lf 5903651735997144842254) (lf 1761439) (lf 1761439))) (node (node (lf 918828891447050372) (lf 3473723) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059301) (lf 125355869110316) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646665) (lf 1022405085873045518) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1153018271696814102) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 954862087049461892) (lf 3285391) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959857203) (lf 126457662455886) (lf 3959857203) (lf 3959857203)) (node (lf 16040714383) (lf 1022420480244023328) (lf 16040714383) (lf 16040714383)) (node (lf 8523751535) (lf 7010555471708161441828) (lf 8523751535) (lf 8523751535))) (node (node (lf 10551816850933027094542) (lf 14362001415) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 94905178115550791936065562) (lf 9371729710346070769708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14430036119) (lf 140750105632828) (lf 14430036119) (lf 14430036119)) (lf 17248755897))) (node (node (node (lf 204817) (lf 3326231) (lf 204817) (lf 204817)) (node (lf 3288670247) (lf 963882476215304197) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969377509408) (lf 954876378217087054) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1843421) (lf 1153025967741452302) (lf 1843421) (lf 1843421))) (node (node (lf 6420178585566483398790) (lf 3162439) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486540) (lf 138550143057966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638143177) (lf 1022407285298987028) (lf 15638143177) (lf 15638143177)) (node (lf 15638257893) (lf 7010555466210603302938) (lf 15638257893) (lf 15638257893))) (node (node (lf 963857191877664902) (lf 3219847) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661720085) (lf 139652339056726) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151171) (lf 1022425978070679588) (lf 5839151171) (lf 5839151171)) (node (lf 1657386792662171752) (lf 1153024869840420902) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 9371900847131911159852) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 1044959922616074328) (lf 123709622509781) (lf 123709622509781)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 286731) (lf 17114718399) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 954857684640038917) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 8412553066105004310580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1663131) (lf 7305631306099873546252) (lf 1663131) (lf 1663131))) (node (node (lf 1646761) (lf 3211559) (lf 1646761) (lf 1646761)) (node (lf 3154485291) (lf 138546787516421) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311491) (lf 1026943867859796064) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 7231952420594004721684) (lf 843875) (lf 843875))) (node (node (lf 1319057) (lf 3227993) (lf 1319057) (lf 1319057)) (node (lf 105015105904783) (lf 15301640246) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124496039062568972) (lf 1022420479572934678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941675) (lf 7010591498306157215776) (lf 1941675) (lf 1941675))) (node (node (lf 14563877013) (lf 11543085061) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163456660) (lf 9297942726354516951070) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510599237843) (lf 1022424879364341808) (lf 121510599237843) (lf 121510599237843)) (node (lf 135255098540210) (lf 7010609525898806263864) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1597579) (lf 3178761) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 1135002772535476270) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576082975) (lf 1035945568885194806) (lf 34638576082975) (lf 34638576082975)) (node (lf 139103053717709) (lf 7305757406889440149516) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 10604118046) (lf 33538393350181) (lf 33538393350181)) (node (lf 98530627489893313900199942) (lf 846753702403866636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 6493974572352735019030) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 116561923440716) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629901) (lf 1022421579353014298) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 7969876233336327274528) (lf 8389501005) (lf 8389501005))) (node (node (lf 18144022454295) (lf 13690830853) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825655833) (lf 8265096195010743402526) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419557713690646) (lf 140752723574840) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023639) (lf 1153040264479834172) (lf 2023639) (lf 2023639)))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 117656670355510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 9298167921729048674362) (lf 4228358193) (lf 4228358193)) (node (lf 17114521807) (lf 1153006176531857422) (lf 17114521807) (lf 17114521807))) (node (node (lf 43433863553039) (lf 3375425) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390243469) (lf 139649520484396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286981) (lf 1022418280012775438) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 1153024868766679062) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 47832447000599) (lf 3457393) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 117661971955796) (lf 3959840803) (lf 3959840803)) (node (lf 15101190349) (lf 1022425977802244128) (lf 15101190349) (lf 15101190349)) (node (lf 7449927759) (lf 7231952429390097743908) (lf 7449927759) (lf 7449927759))) (node (node (lf 105014166282395) (lf 15301640197) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 954857684640120876) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 1044959920871243838) (lf 1777753) (lf 1777753)) (lf 140753998905528))) (node (node (node (lf 598041) (lf 3244315) (lf 598041) (lf 598041)) (node (lf 3825541157) (lf 1026933971449659397) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 1035941171509903438) (lf 13356277955) (lf 13356277955)) (node (lf 17248821465) (lf 5903633724897170210836) (lf 17248821465) (lf 17248821465))) (node (node (lf 7600842271574514024582) (lf 3293511) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 112162266251316) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302214667) (lf 846758100450377748) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 7969849208440028119066) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214797335) (lf 3441021) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 138553498501216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 140752723410980) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 7969822198936891752496) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12819095695) (lf 17046683653) (lf 12819095695) (lf 12819095695)) (node (lf 33539064504365) (lf 1008900882047959084) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 140753059471464) (lf 14564384969) (lf 14564384969)) (lf 139104127525053)))) (node (node (node (node (lf 548899) (lf 17249050849) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1026915281966759980) (lf 11476983971) (lf 11476983971)) (node (lf 4228341807) (lf 9298122882434240004148) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057749) (lf 7305649320498383061004) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1812045835) (lf 3326247) (lf 1812045835) (lf 1812045835)) (node (lf 3959775243) (lf 94568603549726) (lf 3959775243) (lf 3959775243)) (node (lf 125908377247941) (lf 1144039658134306916) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 8117414150532183326740) (lf 1892579) (lf 1892579))) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 17046683702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980293) (lf 1022435872735952918) (lf 13758980293) (lf 13758980293)) (node (lf 1859787) (lf 7010609512704666730528) (lf 1859787) (lf 1859787))) (node (node (lf 1269787) (lf 11678031918) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 9371756724247253647390) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 1044959919931719728) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564565) (lf 1153025970560024632) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 98965106638900) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672799) (lf 1035953265466703926) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089185) (lf 1153049057351761932) (lf 2089185) (lf 2089185))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90671650296583557193433100) (lf 98967589650476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768159698950) (lf 1022425976460066828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044961022799544484) (lf 7305631311597431685142) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 83418980840614172431630340) (lf 3178857) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 126457528238156) (lf 97318524526737) (lf 97318524526737)) (node (lf 1504262753983479822) (lf 1022438072027676698) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 15906676941) (lf 1153030366995988512) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636831121431) (lf 13825515598) (lf 34636831121431) (lf 34636831121431)) (node (lf 12416622745) (lf 1008893185466564638) (lf 12416622745) (lf 12416622745)) (node (lf 14564384967) (lf 1022424880169648188) (lf 14564384967) (lf 14564384967)) (node (lf 17249001705) (lf 8117450202418946539582) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 139646432886789) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228259873) (lf 9372080998813587701818) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465017401502) (lf 7305631307199385174030) (lf 1144037465017401502) (lf 1144037465017401502))) (node (node (lf 81605370723237347941498886) (lf 3547567) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646791) (lf 1022425976594284558) (lf 1646791) (lf 1646791)) (node (lf 1908841) (lf 1153042460952985622) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3359091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 14227996756) (lf 12148170899) (lf 12148170899)) (node (lf 123159128408264) (lf 140752723378208) (lf 123159128408264) (lf 123159128408264)) (node (lf 7449731119) (lf 1153025969217847332) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 7896125292435443646508) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 1022438074846249028) (lf 53332287348809) (lf 53332287348809)) (lf 1040507))) (node (node (node (lf 1253511) (lf 3522847) (lf 1253511) (lf 1253511)) (node (lf 7046897705) (lf 116555749425157) (lf 7046897705) (lf 7046897705)) (node (lf 14161600707) (lf 1008922872280514644) (lf 14161600707) (lf 14161600707)) (node (lf 17248821409) (lf 6051252713483388846100) (lf 17248821409) (lf 17248821409))) (node (node (lf 3288473615) (lf 3490125) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 123157382692916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 1022425976996937748) (lf 13758980235) (lf 13758980235)) (node (lf 1007725) (lf 6789140497428692369440) (lf 1007725) (lf 1007725))) (node (node (lf 3825410069) (lf 3359103) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740181) (lf 138553766936676) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 1022420480646676518) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 1153024870511509552) (lf 958515) (lf 958515))) (node (node (lf 2214846481) (lf 86865042718725) (lf 2214846481) (lf 2214846481)) (node (lf 8389107765) (lf 7527082325669036064814) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493337) (lf 1152999579327774732) (lf 123709622493337) (lf 123709622493337)) (lf 139104060407996)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1135001673023848492) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 1026919678603984948) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 7305703363693911605260) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403029131) (lf 3457325) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 102265185058846) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 1022398488668962828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64328477483045) (lf 8117423157731438084116) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 117660227125306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849485) (lf 140752723296278) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 8117414157129253093408) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 12080685108) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 7822257243650597011486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573217428) (lf 846777891659677752) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523800679) (lf 8117423179721670639676) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 1026919680147488820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866527) (lf 7896161328929044070458) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114603727) (lf 6493929531958414721038) (lf 17114603727) (lf 17114603727))) (node (node (lf 112711552868493) (lf 3309881) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 113261241024556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486430125394151096454) (lf 140752723214348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 1153012774138593302) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457376912) (lf 116562057658446) (lf 97318457376912) (lf 97318457376912)) (node (lf 16040714439) (lf 1022408385615937568) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 1153042461624074272) (lf 15906480301) (lf 15906480301))) (node (node (lf 34636696870927) (lf 14228168788) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064422427) (lf 1134993975838375966) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441649815) (lf 1022435875286089788) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 1153042463637340222) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 139269) (lf 3211543) (lf 139269) (lf 139269)) (node (lf 1035923583082487942) (lf 1035930177802911802) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3825606689) (lf 8486511192379956658252) (lf 3825606689) (lf 3825606689)) (node (lf 1585320401323098144) (lf 1153018271159943182) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 113811198713999) (lf 3227973) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304812884109) (lf 123156980039726) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270277) (lf 140752723230734) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 6936696432321592819738) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 118208171548823) (lf 3539315) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (node (lf 123159128375440) (lf 846766896543399972) (lf 123159128375440) (lf 123159128375440)) (node (lf 17114718383) (lf 8560081975002093977638) (lf 17114718383) (lf 17114718383))) (node (node (lf 105014032031895) (lf 917509) (lf 105014032031895) (lf 105014032031895)) (node (lf 855787295844221082) (lf 7896134299634698403884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691792317210438565912) (lf 1022438074980466758) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 14020088513050675347548))) (node (node (node (lf 1253509) (lf 3277089) (lf 1253509) (lf 1253509)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 46734412161093) (lf 9371981933915436531796) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 7010483405318030360596) (lf 15101304993) (lf 15101304993))) (node (node (lf 9731956877) (lf 3457359) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155303) (lf 138550545711156) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663171) (lf 140752723279892) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 6789194540624220913696) (lf 909387) (lf 909387))) (node (node (lf 5973155865) (lf 3473791) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995624981) (lf 1022435873809694758) (lf 51132995624981) (lf 51132995624981)) (node (lf 679987) (lf 8117423173124600873008) (lf 679987) (lf 679987))) (node (node (lf 10625756950164884619280) (lf 783720902088310828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 1144009971319881774) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272217) (lf 6051207673089068548108) (lf 15101272217) (lf 15101272217)) (lf 1720444884832141374))))) (node (node (node (node (node (lf 286727) (lf 17249067247) (lf 286727) (lf 286727)) (node (lf 1008894837821472912) (lf 918828887084204037) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1135011022429913260) (lf 9371972905825460846638) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832787659) (lf 6936696424625011425292) (lf 14832787659) (lf 14832787659))) (node (node (lf 1646737) (lf 3309861) (lf 1646737) (lf 1646737)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115941660810297348) (lf 1035945569556414550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821409) (lf 7010555462912068419604) (lf 17248821409) (lf 17248821409))) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221903) (lf 14227767350) (lf 131403519221903) (lf 131403519221903)) (node (lf 59929625468941) (lf 1022413882503069718) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958125) (lf 7969786161343779700768) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 10604290078) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163571348) (lf 7822194193255813709854) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995510293) (lf 846773493613166640) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 1153040263674527792) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 918829990421299246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148527) (lf 1144016568389681206) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890928845) (lf 7305739392490930634764) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 13624270987) (lf 3457327) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 47834057990211) (lf 1022408384273760268) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598382910851810972958756) (lf 7010456384819777716246) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (node (lf 7583703087) (lf 138550948364346) (lf 7583703087) (lf 7583703087)) (node (lf 14832738445) (lf 1022418280818081818) (lf 14832738445) (lf 14832738445)) (node (lf 8389501029) (lf 8117423164328507850784) (lf 8389501029) (lf 8389501029))) (node (node (lf 12550627467) (lf 1105974) (lf 12550627467) (lf 12550627467)) (node (lf 3825655861) (lf 9371783745845017919518) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1022435875017654328) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1153029269363392572) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 1144013270325116980) (lf 30239724199971) (lf 30239724199971)) (node (lf 1144019321196232862) (lf 8412724206189379584058) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2089167) (lf 6493947546356924235790) (lf 2089167) (lf 2089167))) (node (node (lf 918828891648401540) (lf 3522875) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 1022407284896333838) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 1153022669743390742) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 954862087250813060) (lf 3375473) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959873587) (lf 13825343566) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 855771896774901792) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 8560081973902582349860) (lf 7584211023) (lf 7584211023))) (node (node (lf 10551816850382935736334) (lf 14362402902) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124557991190806554) (lf 8264952087519248678956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577650839) (lf 140752723607612) (lf 16577650839) (lf 16577650839)) (lf 15638143161))) (node (node (node (lf 335889) (lf 3522841) (lf 335889) (lf 335889)) (node (lf 3825541159) (lf 112159112429644) (lf 3825541159) (lf 3825541159)) (node (lf 1597507) (lf 8412724217184495861838) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 1153030365788028942) (lf 17248821469) (lf 17248821469))) (node (node (lf 7600770206283894702214) (lf 3211591) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709974640019669132) (lf 139649654702126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1022408384810631188) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1153018271965249562) (lf 15638257865) (lf 15638257865))) (node (node (lf 963857191810515078) (lf 3375485) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93089501971846011145191444) (lf 125359358771296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1022435873675477028) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992432) (lf 1153025969352065062) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 105014031999119) (lf 16912523388) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094124085) (lf 8265105209906579554348) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764553) (lf 140752723837016) (lf 119311441764553) (lf 119311441764553)) (lf 141304224653533)))) (node (node (node (node (lf 548875) (lf 1153061708850118846) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 954857687928700972) (lf 11208532131) (lf 11208532131)) (node (lf 138551150149804) (lf 9371783757939645825076) (lf 138551150149804) (lf 138551150149804)) (node (lf 120960373571738) (lf 7969714092754625363980) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 7379454317793767374980) (lf 3227943) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 138547391594608) (lf 3959791659) (lf 3959791659)) (node (lf 125908377182403) (lf 9372081019704308629600) (lf 125908377182403) (lf 125908377182403)) (node (lf 811075) (lf 7010609506107596963860) (lf 811075) (lf 811075))) (node (node (lf 1450129) (lf 3277145) (lf 1450129) (lf 1450129)) (node (lf 105015105872015) (lf 15435874358) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285601153036) (lf 1022421579084578838) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958115) (lf 7969822190140798730272) (lf 1958115) (lf 1958115))) (node (node (lf 12416458905) (lf 11543814188) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930791) (lf 9371729702649489375262) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530437) (lf 1022425978875985968) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566565) (lf 1153024871048380472) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1144009971790233646) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 117655261069366) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232471756) (lf 1153024868095590412) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 1022420478901846028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 6789122477532624715798) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703057) (lf 117661435084876) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 1022424877887946778) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 8560172043696106668064) (lf 8389500973) (lf 8389500973))) (node (node (lf 18144022454287) (lf 13691297868) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 954849989938020382) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419007622332438) (lf 855787289937690684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 1153042463503122492) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 125353251864630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358177) (lf 9371954898024021098554) (lf 4228358177) (lf 4228358177)) (node (lf 14430101663) (lf 6493974567954688507918) (lf 14430101663) (lf 14430101663))) (node (node (lf 43433863667727) (lf 3408193) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 846754801915494414) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 7969849206241004863510) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 30238650327059) (lf 3482023) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (node (lf 13893214353) (lf 1022435873407041568) (lf 13893214353) (lf 13893214353)) (node (lf 7449927727) (lf 8560118002699601379364) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648939) (lf 7896044227642150830124) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287348821) (lf 140752723623998) (lf 53332287348821) (lf 53332287348821)) (lf 135255501242552))) (node (node (node (lf 598057) (lf 3277083) (lf 598057) (lf 598057)) (node (lf 7046766629) (lf 1035941172919189582) (lf 7046766629) (lf 7046766629)) (node (lf 13624713411) (lf 9371981930616901648462) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 6789077440436839301140) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 113261777895476) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 1022420479438716948) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1153025968546758682) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3473789) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593222676) (lf 139653010145376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 1022413883576811558) (lf 1761491) (lf 1761491)) (node (lf 1657386792527921200) (lf 8560118009296671146032) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7010483411371519295630) (lf 17046741118) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 9298167914032467279916) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384921) (lf 5903597691702104670220) (lf 14564384921) (lf 14564384921)) (lf 140754468831452)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304291885280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1035922481221517356) (lf 12013854883) (lf 12013854883)) (node (lf 4228341791) (lf 8412724202890844700724) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057741) (lf 7969732107153134878732) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1812062219) (lf 3375405) (lf 1812062219) (lf 1812062219)) (node (lf 11745468587) (lf 95668115193886) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 1144040757645934694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 1153024868632461332) (lf 1859779) (lf 1859779))) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (node (lf 8781442908838841073806) (lf 112162668904506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738507) (lf 1022438071759241238) (lf 14832738507) (lf 14832738507)) (node (lf 1859755) (lf 7231970441589584003104) (lf 1859755) (lf 1859755))) (node (node (lf 10404224882845061103626) (lf 11677319175) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638307581975) (lf 837756396002263070) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 140749300326448) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564533) (lf 1153049060304551992) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 106501) (lf 3326217) (lf 106501) (lf 106501)) (node (lf 6641602578041397330052) (lf 918833288956182580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216607263) (lf 1144052852273938486) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843359) (lf 1153002877996924942) (lf 1843359) (lf 1843359))) (node (node (lf 9887797121270128132100) (lf 3473719) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90673421238059478307651620) (lf 11543167020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127007486173379) (lf 1022435872064864268) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062975421309026468) (lf 7969714098252183502870) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10182981059645083369476) (lf 3211625) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 797232803100295312) (lf 13691125836) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893198023) (lf 1044959918455324698) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 8117540257918819696672) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636831121423) (lf 13825064967) (lf 34636831121423) (lf 34636831121423)) (node (lf 101716906541208) (lf 9298167906335885885470) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577667287) (lf 891816086956720188) (lf 16577667287) (lf 16577667287)) (node (lf 17249001689) (lf 1153030369009254462) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1630343) (lf 3293461) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 918836587491065914) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4094107697) (lf 8265096220299510841420) (lf 4094107697) (lf 4094107697)) (node (lf 1843297) (lf 1153009475066789902) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723245044590043142) (lf 3424579) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 113261375242286) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 1022435872199081998) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 1153049058022850582) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517546404981246148614) (lf 3391859) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 138552693194836) (lf 12550824099) (lf 12550824099)) (node (lf 1008919579920498832) (lf 1022408385884373028) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718439) (lf 7969876235535350530084) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014166282383) (lf 15436128358) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 1044959921273897028) (lf 53332287332425) (lf 53332287332425)) (lf 1007675))) (node (node (node (lf 1384583) (lf 3178785) (lf 1384583) (lf 1384583)) (node (lf 11342766245) (lf 116557158940756) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 1026937270790029396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 6493974571253223391252) (lf 15101305049) (lf 15101305049))) (node (node (lf 2214731789) (lf 3359055) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 125356405981236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198019) (lf 1022435872601735188) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 6936714450018637217824) (lf 893003) (lf 893003))) (node (node (lf 5972893717) (lf 3383707) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995749) (lf 139653278580836) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 1022421580158320678) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 7231979457584931782704) (lf 974947) (lf 974947))) (node (node (lf 6509830175) (lf 1035914784640122910) (lf 6509830175) (lf 6509830175)) (node (lf 8389107757) (lf 7896017207143898185774) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 5903624713299868942348) (lf 14564368585) (lf 14564368585)) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1144008871808172037) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 9371972909123995729972) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 1153018271025725452) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3506477) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 112160789856286) (lf 11745452195) (lf 11745452195)) (node (lf 8412670172896167501956) (lf 1022399588180606988) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 5903651740395191353366) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 1022405086678351898) (lf 14832738501) (lf 14832738501)) (node (lf 7584194661) (lf 1153024869437767712) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776331) (lf 12080021511) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104703966975552176150) (lf 7896044219945569435678) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972894631594852500) (lf 1022420481854636088) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800663) (lf 8560145037491505184828) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3260685) (lf 1155205) (lf 1155205)) (node (lf 8412526040113757855876) (lf 1035926879402246196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551768223) (lf 954865383100809274) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101190303) (lf 6789077437138304417806) (lf 15101190303) (lf 15101190303))) (node (node (lf 774698310208405636) (lf 3359035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 1022398488803180558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 6789194535126662774806) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 810731505810817156) (lf 3391851) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318323159184) (lf 117661569302606) (lf 97318323159184) (lf 97318323159184)) (node (lf 13893165199) (lf 1022413883174158368) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413527748780) (lf 1153049058693939232) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 34636696838159) (lf 14228185172) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550665770) (lf 1144001175227334686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415255) (lf 990895278759051324) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 1153030369411907652) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 204805) (lf 3227927) (lf 204805) (lf 204805)) (node (lf 1035923583015338118) (lf 102263507779642) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441185969646010416) (lf 1008918474234003532) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 193520556802080) (lf 1153022669206519822) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 96217938911371) (lf 3260741) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 125356003328046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 1022399588717477908) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 7010483408616565243930) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 711652314142883974) (lf 3252619) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538930286629) (lf 126458199326806) (lf 33538930286629) (lf 33538930286629)) (node (lf 123158994157712) (lf 1022420480512458788) (lf 123158994157712) (lf 123158994157712)) (node (lf 16040714415) (lf 1153018272770555942) (lf 16040714415) (lf 16040714415))) (node (node (lf 10671579287) (lf 1089648) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 8265069181109560524844) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691760790363645214744) (lf 1044959921408114758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 14020088513050675347516))) (node (node (node (lf 1384581) (lf 3178789) (lf 1384581) (lf 1384581)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 55531042054213) (lf 1144030862041284692) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474209) (lf 7969714097152671875092) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10805715087) (lf 3490127) (lf 10805715087) (lf 10805715087)) (node (lf 97318524477583) (lf 139650057355316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 1022401787874983958) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 6936768493214165762080) (lf 909355) (lf 909355))) (node (node (lf 84628054252200188107210772) (lf 3506559) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 16912449648) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1022438072832983078) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 8560145030894435418160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521290481808) (lf 810742499852582956) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021045) (lf 9297996778346138517550) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265118743802991411352) (lf 1153003977374351372) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1720444884832075838))))))
set_option maxRecDepth 524288 in
private def p39664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac3e448fb9262258447d5157929e24a28aac5f30b3d454e3a586bc9063257c4188070a24f01c48938220a2a31e3c393868b07120e1c10e83e50d4a1f7c8a7c92712c225b28a6c185011d452e17e8258a293242442dc96310b544be0c7912e92af25ac4ab877ea26b07f489a885ea28f450c0999145921621464b28850a28713342f15141a26620ba89fc11302a9417e0c3815e9077417c41d513d873a25ec45ac961116925664b089590efd24364af890ca27721dc421c963108544e60fe9137921a44d64af887a984b106420f8c24a267259441d5131832244be085808ea25b13843e4512b821a023a894c0710446449e440882ea24b19f410451238bc620ce0388833121d4486028831c9107257c441511f8206023a88ecfcf08bd446e0c9808ea2330a3c1f883c2a22f05bc0be85aaa22b09ac1105113a1c6183c38d85770aea0a7414c8034a22311d4236859aa21f0434103808b0ab9443639783f70fc5442e1ac835709e942b63ae90aca2131ebc3ab880ea20f1f5c215891e87471e9c1d151058c461fba881c10b040d44060fb865ea1ff16bc483c961120d43f649088fea1f7043c04750f991aa231a499c94f126541de3eb842b20ed43de3eb834708520efa4bac975117e1fee3ea87fb0ef20efa87ad00512cd43ce3eb841320ed43c6087855f011a0cfa877c1cf040543b684d871aa1d71c9484550e992d6246247bc97711ed41e63469078a1a7109486950e78f3a1d2c3fc50e58202039a871c7150f0e183a1d1c1510745438625586bca1bf0d5c2cd848b0069437636b8766a1b71d4c3ff50d989be023a86bc4f30ad2188430750a5840a0f847e48357214921a64b18868927f20cc03842058e320a94153820491f324fc4b588f8917b245445e482b9056225a86ac7450ff125064a08704a1a71f4c3cf87fc904b20944b450d19056259c3ef50cf85421c6a27dc4fb120d433646684628fff1f543ff50cb854e069c1f050c988760ce2863c7510ffd43163e9872f07ee0c8c3f18463218725a44b588ce923f1e843fe4827904e247a860c12102cd42fe3a290bd8f421fe285dc5cf0b5542be39790af0ff10cee2b5856d00690ce619d8085067142e639690b4a16f1d4c3ea87a108661fea27dc96112f513de27d84f7006942d63ea87dd2167420c858c7d50f3a1d2c3fd46c18d1a1b02857d0830fc542b621d880ea15709f413b86b0a1531a5434c82589faf3f5c3fc50a586b213fc85250a781560694852c4fd006913d627a84f10069428e200873b05c142861958766a13f1b5c35f509da0fa25ea84dc6970d3200d284cc79f0ff123ce4a788f2a12f066c0cf8034a12b1d9c849c96912d62522848cfcd128d415639e9054a11f1d14846c7d50ff5422e195876aa1131a4c39986b0a10f0a8418c50858d261cdc82a5083a0da25d2835c7d5051a41aa840c457073541fe452907d92c224c283dc29105e93f567ea8704a0f312ac360506b88460c8c400906b05e941de1a383bea0eb158c2d4507383460f8a3fcc7d50ff141c631487eea0df0a4419382f4a0db25dc4b348a7929e229a835c8a7129e25f2834c2570eb6096a419c94510651b1623684bc86030154362830104b1419e0218277041e08ea832c10b0411418e02a827905fa095a05fc03f05a202fa830c85120bf259443c411f823e04743c6505d86a20f6a2dbc5b10b6e1e3282dc0410316023a82cc6c909b2411a799c20f04713cae34986970931151e13c827705c111ce2398f33098e3cba239c4cb099e3caa184c54708e612ea154c30907ae0854154505789aa14ec260505585361c6a829c75909de1c6a81fc297207d411e02a9046a0a3015413d808ea09f046c09f504d8c1a1c6a825c11b031604fa824c2970e7a13cc38d504784b600cc25f5045831e07fa821c4d5208314ec2ae503f8eb60c5a81ec05709b2023a81dc6e5047540e6168833ea06f00fc817503590123c22819c2d7204d40c61c583b6a05f046c1c0813ea05b409c060902b8e7a0b82814c3cd0351409e01f80be91032594440502180aa4082811c277204540960c78206a0470154107825aa043096c00e808e91cb258c472501f8aa2023a80ec29b05ce0b841f0809d020e030280dc7330fe140663ea87a1086a200280bc4e3011d40564b3882b117e25541df87010efd404e37986f90efe0efc808c95912c2230a807c1190289403604185fea017158c2e785a8a01306740d08034a00f13f425e500592ee22fa801c7d5068e1e841e38fe30ff5156e7f8865a8aab1554043855aa00313a42874fdb8d161e5c3958fda9fff0e9c2304ffd86a20e2a7fdc5cf0cb51abe34986ae9ff31c343fa4ff789e6183a7fac7390fe9234e4c08463105320a44694ff389ba1f227f8cfcd122d3fbe0a881c09fdb1f8c37c83be9fd708d47f4c693092a1ada7f3c7930e5e0fe43ef4fe58ad2183a7efc7d51fc923063ea8fdf1056259c7ec88c1104a25e47f2c7fd0ffe1dc437887de9fb30f043ba8fd89fc725e47f0c96b11813f7e3ea88bf12ea0f043bc87fc9fbb0d141df4fdb843e1aa27ecc3c30df21f7a7ebc70512f23f564b5893e9fa70d5c12d4fd186461d4c211845f0ff63f3e4668fcd92ee25d27e5c82712fd3f26307878b07c116263098588840b183c2ba85770069080e101808304093f1e27484ab0a653f160418089067d) (ReplayFast.packedGroup 6 0xf1a82bc10101d540ee1468914a07311b425f502f9032208a816c35921bd404e01b9164a00f1f4c8a850038fa642ba7f6c28120753f663e98fec814b01440524fd1866a401a7e3c69323313e7e01f902c8deb1bd480949778fa63f624b5c7d51fa125963d190e092c71d4c835496180ae415a4afc42b200525763a68fc691ff1a3447f495b8fae3e7a4aac04b227d253e3469152929b01548a54945850a44ba4a1c7d72231250601d9114927b1f4c886493b830a0eda48fc7d5123d24e60c5902e925f041c81c43c38fae0f0a351c68b0d4504c601c81308d7b1a3435e42278076089a111c03b0445089601d8224844300ec1104485807a1212241c03d0905121e01e8486816b00dc05a40b7806e02da058c037016102ce01b80b2817300dc05c41578096055a0aac04b02a90566025815882a7012c0a94135807204d2068c04901a1035602480d481a7012406940d98092036206bc04901ad0936026824c849f0134127424b809a092a09cc0390271122601e8488845300ec1144251809a094209bc039026d04ce01c8132895f013c25744b1809e12c2256c04f095912d602784b48967013c25947fd8faa1ff235fc68d0d7d22664b58898924b25ac492483592ee20d2493c977125d22c64bb88b090e325dc438481f928a207a46fc94511bd22464a28890910b2514442483f928a20fa490c945127521264a2884891d72514475481d92be2072474c95f127123764af88dc911f257c447485f92be217a429c95f10a523564af88e882ff23540bf48b991aa22e2457c8d5115d228646a88a090eb235443a49039242240a47ac92111e921ce4908872922b253c4a04913929e2532235c96108d522ae4b088aa9203258448048e392c2249a465c8cb11c523be465891291b7232c47748d7922a24f2454c9151151224e48a8892910f2454443481b92ca206a445c96511b521ae4b2886a9033258c40c486792c6222a3bfc95d0efd20de4ad877e906b25543bf470592861c12235c8d708d505fe433817e80e320dc038482f906a01c2416c82f00e1208e4168070802f208c00b481f903e005a410c821002d207640e80169037206c00b451189021ca43ca8511015e0b9c8d7c21d0d51231e46388d51302423284fc7430d1a427a863c7d5218d0efe3eb83be878f1f5c1e343c18fae0f021e2c7d707891f763e987dc8fcb1f4c3f247e38fa61f8a352c68b0d491a9e34586a68d531a2c354453780ae14da8d0c0512341417e029905ea1cb0144872430184f20c02834c05520d102fe08380bea1571a4c85546c580ae1b12851c29b2145430602990c0a1331d4484c430980ae0c22799c2771e650aa605482a8a0970104825505984fa4162827c041209d40de0c59036a0670274819425780aa095a12cc05504b1096e02a825a84bf015412f44bf80ae12fa261c057098512f602b84bc8977015c25d44c180ae130212ec05504b908e602182389fa701547e951a58c4a3fd2062c03f0189030601f80c084371a6410d44778d2e11da0a2c041028905060208140827f010409f40e980a203a2076c05101d91b4e34a86d2a01f0104807416180a605820b1c05302c5059e029816682cb014c0b240eb80a203aa072c05101c9039e02880e6818700fc06140c7807e031a0a1c0410285057e029815e828f01040a346b18d261ac235ac6930d691b4634a86d08d9f1a5436746cd8d2a1b3211bc043046d08fe021823e8477010c11d423d808608f224cc0450931125e0228496893b011424e449b808a126a24fc045093d3f9e3e98fe68d671a4c35946b78d261ada854c0512349009602180249e5701548544e19808a3caa47cc8f90e090ab615882ad1c313e5e0fb8f289033206400b40a79f2e0e4c76b40a581ca0294053871aa35b01c40988851105d46ae25f869708ea1e328d4c78d0256469a2b9c5710ae600d28d3c717234d451e0bb803d228d469e38a80ad21353f2e78f8f8f08ba3dd247fc74b0d7d20063ea87510a6a20047e588fea34b040c29c91a0a00f0a5c0818109062e408c17145378a6e401a8d1c7810f91468605380e6a33f014402a8316a33b1a4c35887cb0502463a8cdc72b043e0ada8ccc6990e2e08ec171519789d214d28cac7ad0bd21f328c9c191041146463c2918f8f921f2c0c983b6a31b15a43c6402580ee009411d50e9955e07dc5b650d18fa643424bac68d0e9e1e944ba4969a1d225a24bac2490d7d22fe3e98974905720ac45f518ba0fe0bd28c4c78f0e4e1f7e3e987dea30f107c20c8a48a30b1ea48565183884a42ca456c8ad113b253c44e5181883e280a8bfcf531d2e0d8c7c7517d916a25b28bdc04100863ff2836cfcf08c13f7614890f28fc31f4c3f04f9f85223f72160c2c10e3525d63ef906d12e93e667cc8f9e91fb253c47e4f998d3e3e62868d0d1117d45e64b9882908bd42ce3e990b30fbd451e2c29146a2ef090418a5173843e45ca8b7c21f22dd45d60e59044a2e71cac345879707e60d0c1d386a506d224a6494894f115945c614783e921e545be3cb868b0e560c8c14683f30d4a0adc49389611135456e191915aa2db0d0c1d3839aa2d7229c4625011a0221dfa8b4c2631b0145068a08070a2cf0bec18183e2a2cb01c48a080b8a2c7401446651618c263fea8afc041008a167c2d0915d8b9a184432d515b851a0bd28acc7ad1263)) (q (ReplayFast.packedGroup 6 0x4cce04e80c0a663219c43f532f910e215a996c393041a093a995c46d20721b9424d53298126034c0599327a2662112992c13125aa0552991c59502814c8608b819902aa217c436531f8b6a12ea98ec09501624c6e0cc886910714c6604d80fd01cd1fee7e690050ff54c5e46788cd1fc23f343fd53158fae1ddc48a88c512fa1fea3bbc7770ef64c4e84693119fc60efa987c27f0475425684a87dca61b13dc969530b850208e2984c343260f0e9c1b453058f2218543f05303836605b497d8117108e217c0aa50d9808a43625e8cbd107ee3132808d01112b54c068a786a2a5ff1de41df52fd822e054a97dc09701a54be64048448a5ef376c6be86bb1bc94bd62c18132a5e71cbc3c887de929f1e74858909d129d4bc614882f6a073134c81c52ef841a0882976c2cd04714bae67d83651ad54ba61f383f315714b9e1818101066d4ac63c790b4a5534b943ff43cba56218441e5866716d62e040fb92a925cb25fc413865ea5c70d44919c3e124660f72970c72f0fc5490e38b878c87970f2c30f8b6b07964ac497086110c4607dc5c08b6116aa109492152e18796190496fc61f0c4a155296ec18d028d49ce14d83de87974ac41e5861b0c3a18c45c08b7f0c2249ca944d0830fc549ce2128b610f3e2cdc9448b5487974b745bf8b6b0356080c3008603256218440fb92df25c219541f28d5503562c4421a92a31e5225e422483cb104a1d7c93987e2a5c3355458884351e520f243d6878ca5bf181495881f70356080c78f8b11086a3ca422482a107c20d441fa8afaa5bb4ac45c052db820a031a96cc18302c94b5e09892d590a22172969c7590e354b4607e80c6a5634ac430f8625259f191c2aa4e538372394a966c8ab06d54b2e1ff83510fe21c341f052b18c6a4ac295dc41d25754ac6321860103564a3c10192b1100620240d58b11083a35245b081511d66059c1ac878ca5632dfc0d58b11083a080c94786470c063ca4406843b256218842aa52b18356080c9478d550c2218bc82a92b0a59309bc49f52c78b9e1972949c72925254b1641f8854a5870d141f383c0a5830f9459292c10782100c1a28afaa5832c949238ac8a57f020c19e52bd85420f8a95cc93f25714aee0a887a7255d4ae648785dea56f1cec20087f0a56b1cb43f152b382420582958d28f15922b8c862c42121894abe1d3834307394ab61f58976a5571cec3f84c1d8f323072954d2a31621307660e8c12a54f1d643d984b90d994a9610f87970d4930763ca8c1ca54710d448f50db886e436a950c3ef12b54a7e3c887e0a53b0a5c172529b852e0c6294cc2970e354a5e10f8368a52b17cc3e4529389021aa2948c23507153ffe1fa8ffea51f07dc5b5528d87a21e32945cf291dc60f3478f52898f221cb43ee90830ff94a1e173852b0d6d4a163d9878c87f31e4c39783f8a507026c01a52818f561b4a93fc15124fb12ac2d7527b8302057a93cc2350d6149de12482f4a4eb42744ba43f987f21f9281dc755207549ce38e871a854f0a9c1ef52718daa1b3a937c2350d6d49b63c987e09d9f06b40d88ecea4d720c44235269819e1d548cb52678b9a12842d6526582a21e9c85dc5632175498e38c82e4a4c30d1c1e0525f830e059292ec8af0efd496e36a86b0a1db069c0d283d721d94966191845ea4af159c2ce52558916166a929c0830abd49461a8838685b30b6438d524f8306057a926c23524971cdc35b524987fe1fd2923c3e9051e0f0a922c75f0e35490e3cf85cf24831ff47f8865ca47f0f34222502d8ad2435c31081a7205948f614d83daa4770d443c652398f22173c91bc7e1246b25a432e523385421122918c979104a1f72917c7270f1e1f72916c29b20b948ae04f9026a1571eac85552298f221e7c2e789190cb9489e3729152a44b1094863522388e2125a910c72f07ee1f7a90fc431051e0f0c7f187fca43b13ec2d549199232245c4128fcd0fba1bc43fc521b84063ca290cc6d509421b32855c6e52155483e33591c2a1571b3436887070eb642ac9078256a42f15a42cd5215a1061f7a909c75b0d9948461098236a41f083c358520d88da12ea905c7df21ea0f02904c7af0dce481c3e4462b8c5646da903c7570f5e135c27286cca40b17ec37387c8a407159c2cd5201835a3b4206dc2a301b60c628ffc8e7111612128fec27d04ad47ee0c583b6a3f3085c12b51f7823e47d61ba813ea3e71e448cc51f18906232c03851ef8e661fba8f6c569092218842cd51eb83ee47a679c8f350b4e3aea8f3c7330d5d479605180e4a3c71f2c27287cca3c304848efc18502bd477614486eea3b73f148ecc285076d475e41788930495475618c831b053e096a8e9c269106147460c5813ea39f0a841ed51cd868a0f028e5c12723930d6c01581a881db028c07651c7823e04fa835c72920d5471611a8384a38715a431084950b35470624085898b9e158c3ca8588a37f206c42251bd8c4e12542b385e50b3546ee39991b98c3e1fba8dbc7390fdd46d605180e6a36717cc3e845a98f4625f44bd8933120e253c2d486d5236317343e851998c2e459639687dca2a71cd424a86aea2a31ce431287eea2970d144ac513f820603aa897c7390c5a1fba88cc10d04013fee30a8ffaa22b18b424d510d9cae06d472150e1850e1bba86fc12102bd42be36a86a2a0d7120435143c78522) (q (ReplayFast.packedGroup 6 0x166c35b85a30ada08bc9ec45a98b522b943edc73309522b748dc84a9102a2b722d4c69309522b743c88ad90be6186c2b486330b362b5c24984e915c61d1c3ed85a910262b9c9378ae127871eac37287cea4df2b5c48d863115b5246e255909912fa23f429945a989522b743c88ad90be61dcc3e891950f9a1b9456d87a915c212ac57385a921311f6e56b84a915ba1e4456c85f30b3616743c98acf06ea0dfc3c687ad0f721eac56d920d15c212ac7d487db1f8112a62548ae712362b943c8878f0f262b6456793e515c61c8456f86930f5246341a88ad115a60fac9e18ad50c2e1f8c4b7896711e640148b890f315661c0c39b926f08f214229f2c91b15ca1e4c567878f15be1e4456c84a915ce192c32b8a97040607dc9f28ab315c60ce41958f08a7cb195c7f592ce923712a4573865712361c1c39c873b15662b8c3d48811101e0ce419585550ca62a5c10181f72069246e2548ae71236192c54b491b89522b9c40887ef15a2190c308877115b605443118ad90b9e42ec483891b0cb5265e8b1845e93270cac22f44a9a7ca2b949f6877109522b7c57190d50e8a1e5c567879515b21ca44be897912263f843b5862327ce1cec1958ab289534fc4567879915b24f9457287330d364fb43ba8771132e26544c9899927de25f44bc8ae311e623f44898fe10e8a1c8c3b2876b0daa09cc195832f0d621abc5598479091e08b431187f507ca1004569841925860efc0ca80990e060a4c28680b1107a15a430788e909fe13e401a8ad7022214cc40e84cb09521b8a9f8d3e515ca1ccc9f693f112fa4fdc4898ab3046a1ac436a8ae327f31d143918764a7ef25f448993ed0e622b8c9fac32b0e8a1daa9f9c28f077d4f969f88979104a4f929f6d3ed12f24fc63b893efa1aa2b8a9f6cad51fc220949f68ad927ca2b9489793ef159e1e5c9e1cadf27861f048a953ef8e7218b49f353ed9fc22b543c8879915ca2b3c39c862527cf1fd49f383ff08062b4c9f5c28f15654fa636a831f0ecd4f9e3ba87f507ca0ffc5698419077d4f960538ae2a7c7188c3fa4feb8e7a3faa9f0c4fd09314f7e21a8feea13f0c7c84f53dd82a23aea9edc78507094f369e6897ca7af0d449eb53d9827a13d49d953d79ffa4f561c2818b02814f4e11a873705c14efe4928948a2bb064488c40a7814e466439086170fc61e4c9df915d159d029e39093af014e2b629d9c7350a5e1abc08486ed0dd6023a053d3b3014e2b5456993c307d646229e8c2e905ca08ac14e8034a7674ecc9b08acea79f1b5c35153cd92261d9a9d9d3b3014e45748c48ad52787470c56f53bb8f422b429dac7830f9d45761f283510fee0fdc559829b20ba0f845fac1a30891029e39093af15b2029c5fa841915a52fde3c983ef0fbd2fd605393b50b9a1c849b093bb17ea2b5430b915d0fc52fd63a28bf717ea1e7c9e18ff10ff14f2e0d190d6a777029c9b08721159e45743ef91890ee21c843a293cb235f42443fc515d86a210441f283dd03462a5c21a8ad0814f17343a287ff12fe209c9e18ad50e8a4ecc3ff897d12261c8405391892795029e1fa80a6a13f087417040a7a78a1f6c1f28745276a4ecc8ae87ff12fa244c4999157277617e439093cb0ad22b3c8bd8351235e04ec4cc8adb0f3e435c86581a3213605849aa878d27562b843df87b7213e1b5c0538ad0a35f16847fe8479235d4f2e56f93c9a2a64f1e36a8764a78b17343a2855b0ffd4f0e30b865aa2bb1c843a286110fba1dc4846897f104e45729e0c5cd0cb54eee39093bb277e1f8a9ddd3b30e421d1430b93bb277f0fac56953bb8fbe1dc43ba908d12f23f849dd8ad2a77b12542d053bb8782065486b8ad4a7730fac3f153b38e424eca9dbc56f0f194ed639093af276949e639b9278a76b17a456c53b3a75e2b629d8d0910ec94ebe30a87910fb947e637491f90da54eb63418200a6a34d4424b53ab8f761e329d4c2f304954e9e1b18220a74b06143df93a382c6049609281230f194e8604d80fd204e030498c80e5273f13bc3af9370909b12b446d884ca73b0a7c12a875b06294e6e2c29281822604d2296d2810ddd1476296851d0e354e661a983b6a72f0d5c15283e0a72b06240a0539386224dc29c8c6bb04994e3e39b86b0800b001405948958d76093425988db11291aae355852109314e3607b80370096044c9c5c82d2713214409953878702050a9c2c8db10c94e0e21184150836309a894c04d00760834894824d10ce21fc41186e104454d4e9a9887ea25b138c8965381821e157a9bfc5270abd4df6084855ca57f022495f537b82a600441255379867a0a1414387d0a6ef063c10453758f0616729b9c08704114dc639e9298a25300ec36e86d722514dbe04680850ab94db6090905ea6d7042c19e8089041142563909094a6d3132c4185367821e15749b2c08d06794d8e7ff90c326c31c843c983f50fbd4d7e48988d0a6bb1cec3fa535b8a3214a438d535984da00ec025816f127d4d5e0bb81130b4e055a9aac7ab0f19163e2c7878ca6a7219c12653518bfe153425d534f8d5a126a9a6c1270f194d2e0898132a693084c11d534786f604fa9a2c11f02814d0e13b825690af165c0a0484180da01a40378221110e215c42093418262002c058533f8b7a058a99ec49b092e4cee39a86b0a67316942ff53378236050299ac1150265) (ReplayFast.packedGroup 6 0x157a63cc6930d2a31e463f86d718f9305e4bc8fe107810dbe200840306de373c3f58c16989331248f14c17982e51528f1c7812866478aa2cc71705c63f1c0428089050608246a951e3a3c60824a2bd4350f9d5156349869516d22d9c58f8b6b0f3a1d2c20c871f27624232a1dcdab08ba3652a1ccd5b0d3e368aa16cd511b5211746c951e3a866464a623cb690dae2daa60bcc470832305a624d43b031e01ec1044c478d261a546248c470dae312a60bcc1723c62daa60bc7150f0e1a4c34a8c47182e322ca1690b0a3c71a5436b8b689b9f50e48f18dcea8a3064c047828528a151361248b0a9b9f10646e7543f8f0250ec8c987cca3c7100c3c087170d261a5434c873b23c65154a26943f04760b8c870918ea8ab478c39d87ef28a704249bf543f8e2e1ceca1f833328a30a04171544f8dde463aa26c7f70802110aa25c1090aad478e2018781011602341db91e2a8931e04896544790ce208aa21c1a128855116140823aa887067484d543f8f021f34a1f87caa883350469d836319c550fe0428287232650f66aa8dad08ba3662a1dd43326ed50e62008b1e86df1cec5b788110fde1e04408869316ce1a545b4869727fe190c323862316620dbc5ad84c316822d3c24084ab1ba150de08d809d213550d63498695011602243775433810a042c0828fc6a8630214104542f8b2a4b72619c413186550b64bc8fe1258650ae0ca860ea853138c9d2c10f0ab939a6209917122c6118a365c04b0d96390a419c8330bb5399e383870d063139662ef88eb121d1b2e66e804f009a399c72c8e690d921b2c3e487cb0b7a4e9299fd067283a411e39b86ae9cd3013472c804f1cce3374734825b005e085c2e1904702c546c60c3933e9cd3013c733808d011246c473485bd097e00c40b151b1809a396413d827d2361509e08c813e8b93237c48745c38b8617243c6542590f22144098504781160224823542384f6096aa10c1190302058aa0fc6c90d961f22a0ec20f046d506e0839026a8330d5c15283daa82f062409f54158da647f436654138d6e0a0c357540fa1ae1884a0754118e7a0b9a153c1a7054d503e00f83510f1640b424585a1281b0634827540b8f721e32a04c10b2325501e3d0908ca80b00bc11d540387ea4622a00c84910dd4ff61ff87f0a7f7159c3c653f7a42a1fe24b2c68d12c9029e0538ae291ef080c75d40a7814e2b9c47b856f0aee2b6c9fb843d15a2059c54b81510c6a20249ec8adca7ef23dc4ca899924cf1e2c300860b040a0f8a8fcc913115d44a64129360a15f488484988ae95af00bc12b4ad584de44a247bc0a715ce23dc3218ad10f4e2b6a47bc0a715ce23dc390872315ca4ffc56a48f7a15e4fdc9fd8add014e2b9c3238adb0aaa4ff44b8882711ee2b647fd940091ef029c57393f715ba4fec8578adb0c96191c56b874711ee1d9436a855527fa25b448387a9152e26544cc90d722a606940d38adf21361b5c3c68ae115a240b4366815124cd23de3d48949128e209447b93fd15aa13a44ae853315c2128434a86cd23f21e329fed3fd15b24ebca00cae527ff20448a853fd89e61ea44ca899921ae06940d3909b20aa4634559835107aa2b3c4078fe710222b929fdc0a715ce42bc9fb864b0c8e1d5c4038adb15ae2b842558a9715ba080c0fb8f3509aa13029fbc0a727e318d457353ed830a05929f2c96f2777244c3b250af814e4f92800c22b27ad3fce41287de847f182c85240a7814e2b7411f8ae50e421d1411793bb0ff225e441287dd0fbe25e41fa90af159d029e9dd87450ff225e441280a715ca25fc413897d122623cc9f693f115aa1c8c3b5831f06562acc39d829b05ca1fd405786112002197c7f98ad6a7e31d143fc897d122625e441280a715ca4fb48d253ef8c4a1fd29f6c40121d62aca9f3c7250ed518b631687f4a7cb190c57350538d2a414a9ecc20303ee3aea937c6d70e8622ba92ec1511d9142be1a88825215e26644ca8611214a068c3fb822f24422acc14d844907b542be11783fd24422aca850c23f15c93fce0fb8649152d3d6684686ff077d3d5e19582b6915f1c9485048378c3e1fca11fc61f047d20d6984834324b912a647a892a86df127c26f8ff2847f12a456c88150c562b5411787ef0fe61c1c38e873b0e660f945598adf15c6120411f83ff15a62b448b88347082623144619157116a1a8c36a86d715c21eac36787c90f9609042f583a515b61e9c1cd423f95b22b5456f84810d162acc1178acf043e1aa4491892d22ae22bc1b7823f0bd62b6c2b1863515ce1e7c3ea90af106d08fe3e4823f09be127a1b7c22f0f361ea43d68ae715b62b443ea8563068620d211fc7c90f9a0e94144836f047e3d642c18f568953205431586290be641c43f9871d0e761ccc1f28ab315be12a4567821f24de166c2d187830ada47443e6526f95be08bc23c926f0d521674496812d115e0db4857c34315a112a656f87f3045e0ffc2d48ad115a611e493791710b3a23141bf9157215e1f42117c77109522b741178adf0f1e1e543cb8ae515b22b3c2f988150c5218ac83887f315a21c2439d83ff15662b8c5699171082643e44c085a924de16741bc878d0f52423c573526f8f0615ac3e487db89be12622d4c59b0b461e0c1bf87cc845f12a456e8995133216a456a87350fb62b943c8879315b22b3c2f98627092a)))) (q (q (ReplayFast.packedGroup 6 0x52ce27190e0a963205434986970f8252cc2ca818d1aa6352ca558141099e09d4680811b0096347c04a94b1107a02dc28094a2a96300dc41894cb2961533e3c494cf070e35040b7817d1a02353ca68c5952955533e1c087c5299b338c0bb8d4ea99703bc078833d06063312a64c36102ea04c2a63c16b298b044c0a954a389c24e028b4d4a322d235aa67bc17b02e633daa61d49b0d2a1a646e18d891b3e34ac6778db504e603ec140944502e60454267835d0262215449f804d04b635d2a60c0fd01360392a5fc043007e0b9aa5ec459195552ee0a380290c5a0302a5cc0f7296f025405854b5a96a367c22d8d84a96b116422e8d88a61f1a4c34c930ea6e7022c9b954b389ba445688a8498a963112c6a454ab830204640a05065a956062483282e4a95f076418e54ada95a33bc1af8ce4a95b0d841b18d5ea95719fc0c48105041152a633d9452a94f35046a284571a7d529629380c0a94709bc1348d56a94300f401d8d62a24f0834893549fa93e20b29a0c8512681527e4288138a93b063c33f820902160414172452b8b3214ac24e549b807200f46795499804201cc06051ad807246b2a4bc381288951b602b87170d2a1a5c33d84d5097e514c17382e500860a04087945128da023aa4ac04d00923322a49c09b01d152462a3825aa91f523c6ca82651b01523e13982691add52366ca845b1b8550fe26b943ea917116c6745489822a451aa43c16d02e63454a138cf686cf0d9c40a873b23720d9aa42c1d303fd520e0c48146a29305548a485daa903046c0a254278302509a41dc83b03f94f36349869515f62be457b8aff08ba114c3a190b10e3e4f32a22c6930d325112a3fc029018151f66938d2106c63382a3dc53f097951e634f8d4aa8ef05b40aa5475888607baa39c04f0096344aa38c45d1b1951be22e8ce8a8db0614a35c7810f0e1a5434b85cb28d314ec25e546783ee2ab2a32c6930d320a0c11d54639bb216146f354619a9616146a74e198a864c62344c6930d2e126c8978e1886cf100c39d868906cd4dfe34986970b26126a344c07b010a04240878fc686cf1cec20183670fd61a249bf944928bf1a4c34a91dd21c250f29bfd4490f021f2c3e4918f0e2e01dc03f937f28a150fe34a86970b6a12fa344c689287d51664ce89a1011d51564ca8999011d50de28f93bb89b61262960c60f183b0104a1b4a619ad633ec1b18daa8d1301ec03e820886cf1cec3f7840108061c5c4088367008600fc171831f0d260f944f789a913be26741b7c41928a90d9e39d87ef06de100c624836714c230746f484e30d11307634986970daa516c60e87c51bc636a48f18cf90b0a375426d849aa3c7062c0a34da98d261a54a338b54983b1e043e7942d1b524b741658cf906c635a2530cd5103f207ec0fb86950d2e0aac53087c50f8217dc2f485f9285a36a46f484bf05a20b2c13a945b1bba32e46b483a706c6013c265803719f224fc09f8861022204640a98d1694c315e46a881f903f61e043c386950d2e166c2ce8de309b631f470c8cb90a0202e441e890d0d1237a43e784d123a2177c08c85a51a2e12fc2d38ddc8d131a4c34a87c321c250b21b3c73b080610043f7881118920f943c386930d2a4eec344836714c230742cd84db18fa478c6a990e128b1478e3c086d50f9e0e94a304c1d8af21a5434b87c50f8217dc2f48d411aa612fc6a6804f0996307469f832f04ea516c1d791e305ae31f40848d3b1a96157c01d869f0a02122603888cb0911478e1558ca31f8e404c04285010abd307638a82d128ca4e042cb852e94c31a545bc8c1d083210945d18a6128c53076858897f1302209c414846108c60e9418f8c1d0b9a198260ec7810f0e166c3e78c7d0daa51621b3c73b0fde100420183e50e2a1e1c34a81f703f619640fc836716f22c94873841912f23f84a1592c086cf30743c387170d261d148f1945b2296517c20c83450ffe51544bd8979063e1174139832711563f8496183bf052a51a42cd859d18fa04b4171821d06cd51a62bc86950d2e1f142fb85e9097e36846d281eb03da013c2658d09199a034408b884710a620c4099803b06cd517e349869528bd51563a287ff12fa25e44898fe10ed61be438f8b21068a0efa8f1c7451bca1f146d5845308ba1ffc848876c983b1e1c34986950f861f046d3859b08ba137ca344689a7761a4c34a868903ee196460e945523c61f0c3e08da708ba138ca34d0e11b21478e38a86930d2e37943e284e12876126c8f154558daa51548a5546796a61b5c5a85455a1c61a54a21864500f2015402b807513b617fc97b514b8d261a5455586d71551307655689e328c51a263ea86890d261a54a2a87c50f824b746a08d5319c6519469f845128ce2de43ce90b112f62d5460e857d28b6452c5925467a5ba338c349869709c2126c6a5858716a21a5436b8b52a8cb0b2ca20945aa8ab0f94a2a5463a886438aa2ec1951fc24b0aa2acd4f0f021a54a2a8d530f9e0e94a308b2516f210643a5945ca8c31a4c34a874528ba1064a2fcb230dae2c82a2ed06d0ffd516e349869515f62be436b8af6a8ab1a4c34a87c3286a138c0a386ef19c60a0c2c19433a8822bc29ddc6930d2a2ca45be8aff16ee2e044f987430e3e1b5c871819528862ac420b92c3277623128f1c2d10a5e4e026e7c11b0c1d31f626d81090a46) (q (ReplayFast.packedGroup 6 0x54ae23684d3092d54a62918556aa4f13742ff5525812a02caa91c16d035a44d40aa54c58512023a45ec8bd10c551b60b5946d2989548604980f101a5547e0928160aa3b064c82853a183c64e82a8dc09b01fa0302a8cc2832079545e899888b0a0a120c00780b29f3f02747cf551582364c8aa89c04f26d1544600d8023011d543e109835aaa1b0064010808eaa170dcc3c6536d83be4db29a0d1332681542628280b2aa0f13840868556a63f138429d931eaa0b013c23491f0aa07138c33d855eaa033f1414b92bea9ff0dcc11d54fd82860dd43c654fb8eb21b3a2ddc5bb0f5640e2a7cc37f23a14cd60b99334a9ef0dfc825409f813e028438d54f589c253ce0c385b90bfd53c63568498a69f137c9a7541d85e6034213bc277283953be0dc82ef01a153b6042808d018600b424b54eb83724bea9c5c039271553a60e893a0a9cf2c8457b83ef16e9539623486bb095d538e0f091e490af046c42b54e18c521fcaa6fc0fd204d151601f8105011d14e629c85450e35537627086810abd536e44588e6a9b30f9c20a895aa9af106414787faa9ab1e8420f83a7223a4232183c40326b90bee17d83070e35534e0ef92b2a987169c0aa54bd822a0d8c09840b5855e02d215ec033096e096215ac2b50df20af289bc1fd226e176aa5dc04d09961aec4178893049d468601d8171009613449645145826645142ed45498a924682991c18d264552ce2a584baa01b021c80654b18caa13e430754ad84c60834112548d8ace17a42cf546da5aa04ca830c1fd20c204ca80bc4d30a964832711c10f202d388617f8259005603a24a7c03d099a24fa295c4db0a3e166424b4367812e0342070c0e108b2114c71540e19c42113c71140df8e760aac3c4871706ce1fc4408852b01be00a4088946d291a038408d811907c252441c0894f295a52f4a5884591a4d52c607b931d035606b40d884451a1d52b66958caf1a1a06b407b931ca93b31242298db0929f038439d836701be00a4a36948d0e2e52441c0894f0a55524617082e7020e0302070c73b06ce037c014946d291a1fc43c480e10f8a0e1aa46c7170d261a64a4e80c1010a041c11d82e081c351b439d83670fe220543c4948d01c252741c383b50aaa1924320816481c3037ca46812128da00a4295873b06ce1fc43fa87810e2e1a4c34a86970182021c0428107222a1bbc17080e10f9d523606f873b06ce1fd43c387890c0a04aaa36c73b06ce4fba9eac5a71a314bae22a844f1b1136e607b80b8989311642278da0929f0b34a5a40df8e760d9c3fa862501bd038614086990d2a096c070944481bf1cec1b387f50d261a5c06f862309390dbe5ad8b69168212ac4a740df8a561cec1b387f1102220543fa87810c465244a46836f1892037ca2287cf287e52b46d28db906c233d206fc78129220dbc624878906ba0e1ca3680de86df1c5ca5f878905c2407418f836f27aa05121b7c7890d260e2ca5692eb1b5252c4a598b7316ee2c841f3836ea9671a7c2408d5f07ce2c5aa58cdb51ac60d9467954ad8d2652c2a48c7170f121a4c34a87c3286a05041c3946529660b82a46c4a10f021a4c34a86992922312406f835d288a4c3c11d87cf011a02242ff8645287652a48a5d46703ee452a624c14502820e040c687ce81bf1e2434a8699291a1814a2d8387076a08c412d87c501be03861668c4881bf1c5ca5f87810e2a1e1c17280df213601e49c040df815a037c080815f067a172c0708654a93f028c84d548d99f652343028d36a91b05cc15581150262215441f94b9291a0b3465d54918e2e52fc3c486950d320b84173901d2922041c060809b266652b41ae814520ca1f14142893b25d6155434a85310c92527c35d8b6903ee2aaa975d2eb1b8552b608380c101361c3c38b94ad050a0cf42aa831d0c921112a58d45b15da2bc457b84811bad52b63c48385279952a66238b66a93f348c6828cc91afa169c981c0f32605253e5b78b6716d2311c4a7549d8e2e52c29e6d45b279a36aa06fc0ad0202037c19e548ba91607dc5d3548b882607dc5cc51ad8832107c0fb8b96a0cb52b46ad8d9f06ca33aa624c78906ba0e1c1d287c30f8a530ca478cf720ca522c6248d8d1a5e35e407d8115009a46b2832c4c52951312667b949b291631246998d231a4a161402680fb293d312608a845b1ade3644026948903f646b2295c73b06ce1fc440a87f50e2e1e242958c49293a41941c34c498e2e52fc62454b185ce4c3c172452b8e760d9c38b87f50f121a4c34b8d4529620b841738d3b299e354ca5d8d4b0a56338c1c5836528b552eea588d3b05560d9c39d87f10e2e0b841738107299e354c13787f50d2a1a6434f94d3050a0cf417594bb06ba08a412d887f1a7a219c106939128da3532a5dcd4528b60d94671818b29764742a69cd531a761a7c6a287890d2635041c2835f15ed533e3498695296552c61b38d450e761fc4a5882cd1a7e533c6a987c329a9533ea678d4b29620b3469f83671a8a1cec3f894d329ab115c6a054d3a88a1f141c08d4f2996338aa67c73b06ce1fd4349869729a552c61b3873b0fe21fd438b86930d2e0b94987827f299e52c41c087c30f8a338c6a98d4f2996352ca69c4db2229532e3c384790b0a167c6d454b18e761c5c1b382e5194635143f887f50f021e24349869505560e1c6a094b10f9e) (ReplayFast.packedGroup 6 0x58ce0c59336ac630a6c1a883fd07c148b61fe922cac5f1d1c3b5562d887658ae15083de9d37161c74d52bd88764af2b14c61f060d589e04f80c09ed73e347b5845b1e195896a48809d05cd588e9df8766818f041c0634ff99ff20f82b10c7490ecd3b2e3d586ce9cc3398478e81b31d9511be2378496ac3f10e4afd561d95fe0fcc566561b8dca42ac35886b509a611b439a8496ac33021c04581feac2f06340a14f4387e63d0ab0ac1092ae9249e4938946ac270c54189875f236958467e28f6d821607fa787c287067d3c1e787845108a63c1a787cf6d08aa3c3ab07c10f067d58363c583d10c1d439618a90e506390ae639282b8ac17040419f56098d6e504c11b5607854210e41f15605813a0312b01c3512c06046c7fe930b070d580e1a893d7047202241408141070d58061488347049222de1cd82f5114e22daaffc75b062a4fa436755fd8daa1d9aafdc2a120b9462e3a78327231557e608c8160abef06bc73155f5a7da05940c08386a4171e847e69005211a1bfc8794779a312259c8028fcd0f1e1c9c90583c30ef21bfc84655f38e4e1e3c35255238e92548aaf8c73d0a5d57be2799054abdb0a841a882550456086a80fc553203d43de3ef90f521ed462e124918b27e557ae3a283f3065653528cdc3f306460a348cd55e987d60a448c490f521e5579e40995e58f52203aaf1c3eb0fbe259c80284190f4243cc37f9214abab259c37f95d4a1bb0c9c86e55d98fbe56de84192a2a5431d4c19388d30ffd485690a908c97ef2fdc87a92a0a7e71b5c4ba43ed868a0fb49f954cb8b9a532a986c695261948c63909230aa6f1c84aec52878e6a4a1a820c66b208154162669536921705dc48554fd898e541245ec16f117952ee13494baa917062ca7e53558d2a4d528d6d1ad291541860b99060a6a313549a852398c2a48e28d5c05723553fb60218fec918f1e8446345c989921722ac9c4d12b6d563e3909592aa471c84ac754d787d2535aa8bc1172a4553be07b9516a71b025ca77527b82da4e3248dc11924f51dde3a8891a847f180411f46fb8df61dda7e3c7091f8d501e3a29406ab6305d4ad8512b80a644aaa5ec1752979560e2939582816b03e405a54e5899e5392a61c1712985578633a90eeaaef13f4abb548782f6521a710c1011c4152761d2949cabbf05cc099532981e24ca29cdc17127354e461349390a74f09b49d3532b89be4caa902c7ab240911ae347846aa27f150c89f55b9850656e2355c4e30d5514f626c853cab0f0ffcac354ff850253faa7ac66b29e9215e0c68856a9e3137ca78553384fa54caa83c6832a0d4bbe13192eea70f062c9c349658e9a2592976c27f25d923fe3ce88fe92ab05ac4aa494d84f2253249cc041127124be142892e95a7029c56955dd902a18aaa6fc09b29bd576e0c493368d970124365549381fa524a9bfc4dd26fd18b639c862ca41b134c906453789aa14da362c4d30d893cce0218f32a0ef1d7c071831c918f10ac4639076abaf0f9c19395d6a2f30fd4193917926c148c69189406ab4b0d54ad255d9a42a501aac2d0f92b0945160bb9144abaf10544cb94d8abab40141df55d388061fc2ae8c625060d573e37886f92625446e142911aab9b09fc11b45c982e211a42d384870b92177aae5d39707c20a8412b45dd83164d122ecc5d900da1772ae4c109018d571e08b8156a27f07a489f55c5811a022c12b802f02c5570e0258171106157063578238ab7f09a434f820d044556f608185432b77078c8da55b98d5a08ea97ac11502ee4bd2adbc2752b6b05f44184009807a23744188009090556ce0839574ab630d8c09c55af821a0822ad6c1090a4e4ccaad5c1af06cd56a608691929c470a1c71140ab815602a438d55a7821a157a29ec6c30a7a12f2aa3c1092a8d56961a98034ab4711b498f55a1806608e29a1c20f2685567e236852aab3b150cacdc1030aad44ae0c1912aaa6f54dc24155998eba10fc407559786a60d5427b559589d21422ac9c32b24425646849876aab1f0c9c3b3558d8f061f32ac5c4d509790c6e0c481fe86270c6c389831285ef1d2417b55898e661fd2ac3cff920b956164c087fea7bf25e47f0926090eb4f7c43a89812031560e294809d21c6027aac0d1090ddd55fe34b869309354f3e38f93ceaafb43547f88660aaf703fc8da5579a5464f7c439897eaaef00b401885750352183aabac09d204d55ce3908bf6aae32d3c30c8b30aadf0a444af556d839e183a7a1c21f1e8555ae0cc8869109d51b6089946ca69705ac9a55569a2665492ab3c0e702ca18e4103489581ce039429882eb112922f61d888bd02a54d36094934caac7024cab155658d0e08227f4c7351fd150c60449430aac703c405942c7858e1c6aab0c0150445557e044808503fd5576106824aaab705b40d69320907703dc04a883b0165556626b808eaaaf1efc08f555583d23862aa9c54301cd554626a94b2aa631714a98554f927e553648785e0aa97236c03855498f561b32aa3c5230181551649f887d03f9529608494a4aa87040c07355418f6e0492a9dc1b903310ba642c88ef2a750b7e16f870d05d154fe3de878caa7b06442a2490b8bbe4e24485553b8b4e177aa9cc8ef0bbd54de2e485daaa6b12c4a6d8486aa671b2412d5425a84a07f2a98c4d50a7612eaa97c4df093554b611b90470475))) (q (ReplayFast.packedGroup 6 0x1f76390865b12d21f72bb0c3430f32255abafc29727a55d761d39178aeb71094594512784c6449a9bdc85f111e4deabacc09301a15d5e16895b2aeab1404a95575382ca057c3d68124aea3137402280510202446aba7cf871d1216147c1574d9e623ce42c28e80ae9710049ae5749883a2e52ba3c189209d5d1622a8f94ae8709245be5741903e21bc0cb524585424912b9fc623060d5cf68a094b8ae77075c18b573992262312001d149000620cab9bc3e915995cd62d1856b09315b3e089938aacc7598c8b8535384c64d4ab39c7892d9d58e62679672a81f0facb1c538d81ea4e32013c027281d5cce3cf96baa5271e5494946c18f3a1b028b2c79122c941ae3ca906aa54b1cac95254ff8d0a5022109c21329fd22561348894ae6305cc9c5572f8e5259aab6cc3472db23f72b96c4e10aad4fae14893eaad2b1ebcb4a572b8c262cbab94c6d52c915c76045971cae4f1cccb47572592de23ccaca572390560efab90c0830aad5c7e4899648ae3b020c2ac52698e861d9247cc68b05221d54394926909d223e2b83c0972e0d5c6e23c86d523cd5c6646b8820a64b044c992571785220efab8ac7232c5d5c4e1f58b82ae23453c3ee570f87ce0da2b86c29904ad5c2e1f38afcae1311b424c54af83b652bab83c1b926415c16391876aacd31d143b250498d2a1d6c824514982e245229f4c7652cd214329e9d27927d24f4ab7dc59b0b3a1244b7d55b9841e56e2b81c19521ad5c06388852eadff184c59b5645ac8a088ab7ec23505bd5bee09e808eadf311e42d055d38e76574ab79c75f2de5486e874921aadef134441856f58516231a9a9c20d26a60892b78d6f115e95bce0718316ade3100c56156ef83da0c5a167c28f059d5ade1a3842b2d6d0b3e3a288c6857f0afc167871aaadf1d4cab756edab9e4852b75c60d21d95ba63af9298a50b1a5494256e788f25652b72c12302cd54de3a29536adc71c843ee56e1850a416a9ebc3510716046c9eb56df8e460c943b54c698e8a1d4463456dd80a601440f752cda59a25b2942c56f25095b6e14788c6adb3092446188b5073548662748765243214cab6bc12502cd5b560c28162a7fb138c2ab505d852e4f4a494c3ff20ba1c349fe436d843e4a94494836ca62710bc3a9829126255b4e05581a897af1c943918bd68e331c6418c56d18e260b927accfcd200a3d62360c74b0d8152ee1a694ba922b1c7c48a4e2184f23882b67c6931e660e128b2c61922c95b36b648b1ead97106446056c987d62db2b63c71909fa13fca5f803481430314b0280a10c1d5b163d8878cad87190c5b756c1a9ae225ab5fcb3109022d9a98ac73126293e467838f909fab0ddc3c6477b9fc21dec7ea5277851a0c8c93b56af9f9a225aafcc04300820e2a98ac75109d24c52626d699163d302e0c095f88f67107c58544b989721ecc3ac9414980b3c0476181b31cb52fb6b5f8ac297872f0c5f6832318092fbe5f78c0b07ea31325e8d6af17a15a9eb538b6cad7f0fdc5b656bd8346581ab5dc75121195ae67f1964c8df71f5437d56b7ab9e578ab51c7d71fc25a8a151d0e30546183ab5ac7450e4248523bfcb6d245e2d9a380c3f312d51bee37d877f12b243e44bd8f588df71c0437d4c1ba48e2b0a5f7c3eb07ce306a5e3cbc718360fcc5f74bc787ea0fdc5e356b39f5a3e9c2c28e96ad631cbc1fb9214ad5f0fac1f48beead5b069c0d2909aa6cb021c9b256ab8eba4122b54c3e715e95a9e1fa8af4ad035a041f156a587a61c6ab51c77b12ad5a8620b83bead3f145c38d42a38aea15dc151871aad3b136c24f4bc386560c9c5e152d7822605ac96b569b880248f2b4cc3e915855a5e21d91cead2b1d5c36652998e76037c94c5621864e5882b49c4dd093d2476489891cad230c9c3a4876aad1f011402186b6ad1b07dc20e8464ad1707dc20e8460ad1313fc0625687852e4a6c8729319041e0b8a92cc41b24b15a161fa8afea02b015c2b985c3025515462a8852e8deb0fac3e98413068e1e9c37a90150fbd5a0e31a8b80ad030a6c207567fab4a1e3283fc7910fa641fab3ec46302f220ea83fc56320fd1dee380877b077d59ee40c8838acf30c7c17156758daa59d2b3bc41d16290f7e1f183df06a2103ab3ac3a50f9d59ce34f8484ace30a841f183df06ae0d64b06871109fe13f48728055006959be3a3958eacdb58bc5a5566b89025652b34c6d508f21abab33c3512c0d59963c287ceacc743d4910566186fa1022b2fc05500ae1b4ab2ec71905c5596e125889191222182b27c3270e92593c97881af08c5430e3188b60932748848618992a88f0e741d08349009a511c126513ba27607f2b2cc11502614b5e96b8152a84b04540b994248d671cd43595657a4f22c824c9c3f71325595636a87cea0ff1a3483f5653823e0512b28c89310410a8e151829f0069593e20a8291078559362099260ac97545c23056498e8e1d92b23c75f09f21c6aa48c6372aed2ffe11a8bff005a524283fc7a312b11afe17a907f0d7d49c6453891305ea1d9c1209270932f0a441938997077d59164438820ac871d5c3d786ceac831c2c38c82e6ac7f0cac231563d808600fc16f563b919e117ab1cc3e9159558de0168031035115462a8849a97ff493493c84df092d2e365ff8ba5082a2e325ffc41708422ffab1ac08901060cda061c1070185) (q (ReplayFast.packedGroup 6 0x1a4c8968acd15fe45cc5bb46898d4255fca3086930d2e126431691150d121e1c1bf87c50b3960bec178d4ca8c3425ca305831899613246f254378d261a5ca1b582f9a7a1aec6a9582d89b655fa6c1cd831bd960ae26784d11ba55f8e0c597e2b0531a545be58078d2a1a64a1156038d2a1a5ca34548996b22e0c30a8b6ea8f3169caa74ce58d3e359c2c28ce49bc332cc65b85851939360e6c186bb1bc131e6c1396068d431a6434986a1050208e406f909718f2518640b91559bda44b6c038b8098f31a84a2283810f0e455489686a1288a0e0463c86711bb2518c67e85870cc637aa896c6a1288a0e0484b87871bae33ec6f687c522aa37942c28b58a03b34dca448cfa9ad70a14b0746a19702601c3504bf1a8c2338a350cbf1212e375c8968d6b17021e1c3498b7716b21c7c350901d28f2037c3f5980b0b420dfc57f547987ca2c541d28787102e2e0c3e291550b3604b41bf861115fe0d0c3f2501d97e2425c6eb912d16b227bc3c387890e12370ca3c881717065ecc3e283f70b362b34313901ca8f31c249f1512da12e35ac38b87890d261a642bc912d1b8619c440b80df30165cdc57f8b292c060f82896c5791ada33ec2c287c51bc935b61bf91e2992737b46ec869f1ad92fc65f886950d320a1412d90970d2637b46ec8d6d1b061a7c8d18c930d7650fc6f04c95a8f2354a5f8d0970f021c3c38b86930e121a5434b8ded1bb235b46cc869f150e3254649832b064e468c5f88c07032644b47e890511b060c5c35d947b1bc1609e0cd819f21356016c028d90b04b0614a8891dea12f1f0c34a87810d2644b48ee4b8f97fa10745c74a318e2e1e2434c8697145e2ff451884131802425c1f1550daa1a409abfac6930d325fd2c11c8252311518ea318cfcb043328c69f82af1a75607e11c837d05c934966928d2708ba347ac0eccff198606cc68f425984fa0962c0dcd211a4a0abc650581984f23caac0bc07f00f60cdac0ac26d04e235626d0c4790b3d35866b08da106c633c2668ccc5199a116466858138a461262c08c6950d2e16f425f4d579aae1a7c6bc580f8c2e1f8ac06c5972ff551e6a3c8d3ab0172b3410f8b76b013139429658078d261a545be86d716ed5c46b8886a298df1d0c3a38c6eb00b33a42c28d8cb00735b46cc82af197960060e98206afff09f479557fd8d261a54043c087010a1bba5f9c6950e3e5ff45f9832b0edd5ff638f9268a12b1d0c3c79094aff71374abf543ba876354abfcc7cb0f9e17ac40b54b58232469aa53d4b5294d5fde349869905965fd613f823881ff03fc0ff573d9a9632cc69780f702e65cf2bf9c00b2bbd5fc63e684e521c15fbe29880eaa93f0484a4f57ed8f9a5fae27286eeafd313842ae568183ee2ac288fc4e1223d1b06873909d0d810f76b4083dcafcf1cdc37286b0a59b0c8c1958a2a8fcb4b343f257e58bd21f22bf1c37f076d25764ae88fb12c95f862748776ae3f1c9c87386d72e3e25f2befc6430bfd1ebe3ab87af2cbd54660219518afbb135c8d885bd006212ea705ce0d0d8a382abedc7a1083e45b285cca770f22299c85c8a88a37f46fc0695001a1361e342ba8569200200d2becc1712641556622d84551f4142061c9824ea0f7015caac4faba10241ea7d2c18529a53a567d28e950b0a3eaa1f6c41907d95ede0fb97b6afaf24342f157d58ea622fabe6c4192f995f4e26a84beafa31e7c84650798f4641e2b3fc71509fe59fabe7c5630f3e1beab6cc7a52db15f361f68fe32e650bd622b82f4922b1a2c48a5723882a3e02a81c7252e463d5a868d0d10789144e08495028a17144c37b850aaf9725cc4c08fdeaf931e3caf15311883222fe45f97c90eea4c42be4d08d0ee222fabe3c42b280d5f1639087deaf87106497f57c1a686095c13d8384af7f0a0c11c57bd86ae0a941f157bb9d9a06cc73150798e9a41e292dc7e924b61d9abdcc79f27ed5ede20e8ffeaf6b248c7e6908ea2f3106c8bc529187fa58c41a89291238a3facb1956ed813a00d2958c7272561575620c95cf2dda57543ef57b3ae262ca2bd8c04300820e22bd7c3850bba0e2abd6c7232d2143d61f291a49f4743d4b8b4e939d26161c7d1502b85360ff48154e5f9cbe3b1c0d98f12af570134893568b835a11824a1c3f1128643d48c4503b87d245c48b1968a8e531a2c81d44a98e5241ac30984a8af533e0c34f8f48aaf7072cabd57a787d6106490a57a5857603e415b57a384da57cabd0c9671f9a5e62bcfc613167140ee395903aaf3b109420f8a9aaf3710dc2198a9aa3f347e44be5799883e247abcac7532f295e5e7e69224acd7420c3ff44a9895259aabcac42f0ffd5e4e334860eaf23139c30743c3851e10c41e152ff8ffe1ff437f92feaf1f25f486d4f999f323d423bcc4190ef15c9638f861909025c948b2578d8e8a1ffabc5c6d712c93fee9d789691ff55e2636b9268af0f1c7c1f5976923115e164899690a18b07dc86257838f425adabc0c1a32c615dfe39093aea46f07dc1f59236aefb013c02686c0aef718747fb577988320fac846908326095dde91a9304ac6b58d4881577592de244ca9157738be61f32bb8c9231f9a5cca920c1f7084a4902bb7c4d7097d5c561939714aedb028c0d4576b8e8a4ec486a5769a1265a42bb3c78f2441531627194c4aecb0cacb8a57638f3e4352950c4232541) (ReplayFast.packedGroup 6 0x37606e84110e1e1c5c5dd8547171e0c745238a23162a1a243c4841d144227ec5ca83e3074e527c68483971ae1291e38787171463014402a831c8a8f037458a85471446228c3448413181e31541fa83a70812367a2a3cbbb01ba104451881ab1446228c58a86890e2e1e2434987090d2a0f6c2a38a8701020114021803f148e103c1d382e3287243846d54bbb962a106c06e4a23962a037420d8a2301ba10445188b8e94471a243c497b111460374208870f0e2e1a545119023062a0c740288d2d286a388a511cb1501ba1044511922d08262ca2511c6890f120e241c288a301ba10443878717144601543428319180e0f8c2054a238d121e241c4838511460374208870f0e2e0c5418e80511ac1288620e8413174d228e6d880df1b9a228c5f98b149147037c4518b1501ba106c5e248a39b622c5406e86890f12228c6918c0f0a8e5d22451c69901be1a4c11e8db117a61c5c3c480dd08220f8c58a8689083a2a1c4518a2317162884c134a878d262a1c2a38bba97a72c54344869318a2228c5e94dcd962a037420886890e2e1e24349869907b631445e9841b1802373411e88a3181d373638787170f1259cc1c297f5062936c606e8d7788262c526b0cc0722ce102a63cd46f19d5037606e8b14839b0e2420740dd81ba07343448bf98f021a4c34a97f10f952f2627186ee8d0b1a5434c827904b5151e63c80550e1e1c5c21c912118f107363388bc9102d03763878717039a35845fc80dd088a5bbc34487810d2a1a6412d869d010a02248aa943b04121a143e740dd8a8e07346b08bf9079a037434487150f0e438cbc986672879037606e81cd0e2e1c3c8cf87890d12348c63c8bc90406205ca1e4c798f1231e26b0cbc90daa34b661091549a4f60343e74d23af62291a611cd0103723312610c671102d037634a86990e2e1c3c0e68d23062e096c04480850a8e2f241ae8c23184203741a1982903fe1e941d387170e1e073418b82411792151c1f286890d2633346a0839b035e22cc5e098231775348e896835d1792151c0e68c23081e30843448d2304060e9c6a08d25ad022dba691c35d0d120e9c38b87091b5651941718cd1aa36153498c4c2381ba06541ae8bc90a8e1c5c3c483e3081103761ae87170e1e07348cf8bc90a8e1a2434a80dd18420c5418c8d2d2046301c6b04c218872102206ec35d0e2e1c3c0e6919f0d121a5434c80dd284e308418b825b0112413c1d38d269843301c696830f1a45301e02086990d2e028c08d803481bb0d740e68bc90a8e1a4c34c8c0701ba022411d8c20980f0d74344870f0e2e1a5418c83172046301a06ec7170e1e07348cf8bc90a8e1a2466880dd1845334634a815f19a2010c811909b0146348a668cd6128fa0f34bb64c23a6320d7438787170d261a5434c801b0052039c042825b04763f1c18a947d079a103206ec35d039a2f242a3870f0e2e1a5406e8c2120460c54344840903fe0f346924c2186ba2f242a386891ac2301ea3e83cd08112fe63878717062a1a746e64bc5978a1a4c60386890d3208f44518bf8839b07345734bc98a8e2f245f9c3ff01be1a4c566912d17022ca45bb8bf32e7245c25e4c69301be1a2434c823d1792356c57f80df0d26602a60fd7fd1e1d2f261d38afe8d3b1a5434c827d04b5151e0e6982928c236c42a3869d2c3a037c344870f0e2e1e24349844508862f241c296732fea5ceca534bc9981e2f2460f9171118a3084489926e8d3b0734a308db10a8e037c344869d2229151e3448d9f0a8e0e9c344869d0f121c5c1f08d9f22e61c3c38a8709148e43b234ec7890e2e0f846cf91730d2a5ec41c28387304e408c6bb4547ac3a151c68686891b3e45cc34986950d3211140d581dd03a6079c69594a71a8a334404b894d01e635d4068884711061a7460f8c23181e4c3c3c78d5f2cc64bba34ec7890d261a64bd88385070e4bb4a5a4547ac3a1a246cf87170f121a4c38486950d320e4c6ba825b204609f42a383851abe370c5e48c1f1846303c34e9662ac3b1a241d38d9ea2e7014c02a9172a8c35184b1180df2c39588eb428b82ac03341468c86bb1a25348e6918cff0726349aa30c9f30f1260a40e6871728c20f84b0087d92f6558063c48717039a60a4a3083e10d2a1a241c290230e1e588c6008c5501be5fd4a538317062a075c2225461a8c25804b11d73701be5c4ab00c6890f125ec438b960118020f6cc138448ac031a243c497b1070e046c84d80a30d2a0e14811870f0e2e0c5cbfa80df1705518634487892f620e1c08d909b01461a541c29023043a1c3c38b869315ce2ddc18b8727063e2e0489687432c4657ca6bbc91b22e5073634a869905d6097c0e684432e8635da0e6c6952e860732451c3a7043e356a0e6c6950d320bac12f86891ae20e9c3c48717039a0f841f2869316fa2ddc57f874f07fa0ffc5668b8322b6608c45141cd8d2a1a64175825f0d1251846b88d7708920f340e68d7508b234f2a30c6952e8545ce68683931ae91a863d2874f084e5802344d0970d421a24a309173305b17cc8d154618d4260b434486a10f0e1a4c34b94610f8a60cc24c86270b3a062cc1a463b8c76246ac1ac787209e5deac19c08b011a0edaa30c3b3076a518435086930d2e4eeaa30c6890d420114248855313e6023a8b9d7fb23451a2635084db28c2037c3449115962a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fce0268bf29893042400a885126ee1a0c33e8dd325ea37525ddcd2f022a00544288d4b02e604c41ae94451ac60d946da8bbb125e36325ddcd4b02e634bc01c80fb1062211c5dd8cd32b560bbc5f9d8071af12eee01f812d0f0e1e2434c869700a2026c01a955502552e3e3e28dd8950f32cc6698251063b024c05842518d261a6415582af2616358a065c115171d0056c03801505d635e41288d1102d6358401c804d148e20b4077811301962a1c65980f91b1a0a1419e40cb85d603bc42e88e709c213542718dd31ba2375ca6185a70d7606ac06584b32fde334a00acd7904a234440b58d6100720134523882d01de0c746598251148e34446bc888d11ce2a1c27084d509c6374c6e88dd70b4e4e4435d801509612a1e6bc82511a2205ac6b08039009a2174523882d02261e043c48695150e374ca3591ab1ba24d5ca6183970356372c62a8d8d01f63142543cd7904a234440b58d610072013442e8a47105a04b43c38193150e169433585ff28a61682543c193022605ac4aa815703560e5c6e58c551b1a03ec9d68d4a948f1a5434b84c5094a1f1c6eb84cb28d23742252c4c50f021e2434a8a471ba50c766bc82511a2205ac6b0804d00721e043c48695094a0c740458193031e374c6a580f7105a291e264946b150d129642280ef020604346698d4b03665d6218ecd7904a234440b58d610226013442e80390e1e1c5c18e8d8d148e334c2528dcb062a0e5ca6381ab0376479469744a5948e334c07c882d098a21743c087890d2a348c0aa85a5235637440f684a50946150c5d54a4781f221146919758863b09446888845063a334c0788c492eb10c765238dcb03da0c72523cd7904a2344442e8397298e06ec696431d850a0c0c1db92e70882538cb184251830a09446e58a471b1a043c5dd8cb3063a334c0f3830301ca00a40af4bbb948e36341428185025a1e24349869925da24bc818431d908a09446e5831d148e36345dd84c5030a35e4026803901e25d640d581650bda374c0bb8d9e9777043c142818500a6609404781ab03a6079c01f8d4b19a632cc5dd9758948f1c3c38b831f148e0c5c081818504a2372c38b870f063e291c18b81e702be00a46d88d7904ca013401c8dcd1a9605cc5f9882c9b9b06141288dcb0e2e1c3c18f8a47062e079c0af80292acd36c60779552948f09446e58a4701de03e407d80f51966352c669809b03a603925f9c6930d2a131445d91dd1bad291e6bc82511b96061401c8bf31bae22ec60f817302ee352c6e981d313f716e40b2431d84a2372c18e88091bb10c7617581eb089109466bc825113f60bb46698d8d02020a14175833c84a309446c68dd908aa352c0ea8bc484a310440c28d79009a00e43c0870f0e2e0a1412880dd101e1f0c5238dd70f8a09a4af38dd302ee20b4077833f067a0aac18e81e92b7a5554881973c84a309446ec4d9f9ac220b2128c285082206146bc804d111a00e434a87c3148e375c1db87c504d2374c0bb882d01de35ac19e8d9f245a374435d825108562c8a6cfc7170d2a1a5c26a9511097a41dc0af4d6184d20ec2691c1ab1ac2348c66981b31a9535860d58d231a9606b4696d5bd1a5d348e339820698ab06ac6248cd302020c0ca718d2f035a31468228d4a989306ac0d98d4b031e042c1038c238cea376260fc04d04d220b25f9c7c31bb10ec684b8dd6817f376405f83a50f0253fc3e7424b83221f3a05fc10b015a0bac143833c815b3764056817902fa352ca7f8dd2815b02fc0568c1f04ce0134349869907625fd497682ab196600dc41688232266219c125800d01610ec60268d63294208348eb40ad983e0ec40208267009a1c5438b86930d320e4c1c78d111b96014c08c891b21362fcc0d581e703ba02b46a58cd31a5e4bb40bc8bbb06ce52849354c1f8d261a542628dd921c2375cc1584cb021e1a048218dd0977703cc07b8cd31966079c181809b01de03921d8c3a510fe0ec41c98d1119e6358c1b1820d02ea526c133804d0f0202fc5238823224e219c155824d183e375c35d8dd11776135c3e74bbb8d2a1a5c2e284be948f1a4c34a84c5117643846eb48bb898a60ac26598111ba121fe3c497f7070e4c3a1d8ccf302ea099c6b1820d06c6092c43388bb076102fe13380ef1776358c1068bfb1b1a02fc43f8d4b10ce291c1258d11071e060ca428dca97f703ec07a84511a96334c5e9cdcb1bb2075c5e2c687040521fe43f88bb1776358c0328267017e352c5e28cd301e232cc5e9941b00522fcc1d8835d06c6505c6794bf387260e3c6888dcb0306074c0af4bd385560b44977835f1b692f1605f8d4b10fe2eec6b1820d01de1c5c3c48051178a0aac06f92ef274e0d741af8cf31b6a0624603840903fe075c1f14bc580a202fc6a588bb1776358c03282670e2e1e245e28dcb071e112c1d88db506ba0d8c6798c0707c610125e2c1d70606415c319963497772eec6c680f501f2115c6698cb31b6a0b5ca6f4bbb874a1e2434986992fee4bb49878db519660e1c22c844b01e2352c6ec8dcb19a6062434381d7220502fe22c80f301ee36d46698cb3013602fa5cad497288a33cc1ae8b8f82e604c2543d1ab1ba1291e13383930495288e20f8bfa93f71a5434c82eb05e6097c6bc48a381e603ec6654689989252746cf4547984606b40d78cc081bb228c06e869d1a59) (ReplayFast.packedGroup 6 0x530c6cf4da389be50dc0868d791b19358642986970d2654bc2bc84df0d2a1bbc8ee8261050632ac652803b2b62358464e8d9fb01a32da6c6c491040135e63c086930d2a1a1c34191dd0f99358e349869521c1358626495b49a971a4c34a869709b650dc62a957f0932328c2808037012603c40599329107a20e40d5884301aa0bac6a597ff1a7a0bbc8708d3e9a97214c46a85790092354c2658d4b1a9e6034671934b1a0235846a0817504ea20c26b0d8071aa6132c250982f096616949f64d4b899601243c385cd2b2616746a094971a7609bcae1891b1a0134be3c386930d2e127424c84dd0b3934b633a91a29a47041418d4d11832207fa679c7270f1e42ca669c0750411124602287870d261a5c045808900ea020c0c8957f09221262659c6732b5d1246b7d8787092216740c49511027d3156349869709b6604a628c6832b51308e3c787272e212f4e02981210159129633581cf22b904de0c481cf223102fe0e48200802b4c9c0584007800e19ac09b4007817e1e1c0038cf30e2a373c05f87870e2a183c6e980bf0f0e166c0038cf3295634440a0808b28d60ec46e885a70316368c00a93951a9612940b8804b026e195c4208cd3138203ccaa740bf817e04da5c7c7810f0e014c02b85ca944b0e5c51248bd80a24a0a09bc00719e61a5434b8c230c0a34bc09b8d4b031222f45c781ab0c9207640ea84c319a634446e88097022e0664436885f2986374c2ca8c48971f001c67981371a96062488c48bd800e33cc09b8d4b0312191488c4137800e33cc09b8d110302046445e800719e604dca108d10917b19140af4137826e374c0bd8c230c0a34bc5e988bd171e580c6e885a72642024404a94a5196522f62d288bd2642025c6694b8f97a6308c3028d2f022e04dc6e9800719e61e0426a84e31ba2375c3e785a72986525c5ad88611ac607ec8d0413798461814697800719e60634a6885951a2205b45e98c5119a622f409b85fe917b1694322864126424c6404a8cb2826f001c6798c2329a234445e9942f06ba4c8c088808d09ca375c09b8b8f1b4504de34a869904ea22f41c9813698a3001c6798c2329a234442ca818d0c0a34bc04b93210b4a312627085fe9847001c67987150f0e1a546ea860f17f6352c61186591ba63764a1f84e10f821f146e88dd71b46312460e805513b61aec6bc4c498e2a1c24297845d27023632611cbfb1a96001c67987870e2a183c4208cd30236010434c86971396402455381b31a2252ac82f859a980f0b8c2074bfb8e2a1e1c877860e97e7149c3174bd3800e33cc0d681b31a5e21046694bc98c96080a5ddc11921352e560ec8202950f1fac40b49418a4e572245dc1892b5d21060288c0687631a5434b97d2826f096c6bc40bf8cce3762056c6990d2e00fcb76401184f20bfc79540078022368c0ba812d00721e2400a80ad1a5e0454003835d071204c443f88551b1a02fc669804901ea24fc22e8d4b1bb2043434382090322060c25240bf802204b43c48007071221fc6c68da308ba11445e98d4a800f00446d180071a9651c40038d4b015a34bc08a80111b4605d409b813110aa2214096887f1ac60ec46698097017d0ec634a869908a6372c4a68303067235e415592ee817f001c6a580ad1a5e04540088da302ea04dc098884f108603ccad581af05d6509406986570a624d9a003c0111b46001c05f86851af1001e1d88d63015a34bc08a80111b4605d409b813110aa20fc6c6800719660abc1284007821a1c3c00395c90453560c81340079b1a0ec46b180ad1a5e04540088da302ea04dc0988855110a214400a8695055608a497793a71af2001c57c88410d3a375a420c0111b4605d401c86d917f620b21d8c0ad1a5e04540088da302ea04dc0988855107e04b4349869910fe08f46c682ab04a232cc16b84571b69094604a80f9016104de0568d2f0022368c00a8175025a00e43c087870f121a4c34a86990d2e0d8c1b08d631b6a010c43f823b28ca009411e906705ae36340468dd7055635e465980f9009a52dc41e88312a2622ec6e8947b235102b60568d4b0ce643ba056c0ad01e62fca056c0111b4605d401c86950d321164229845d1b6a372c6c697f72eae25346b18cb31af20d8c10680ad05d60ce415588412f550056349869504c209d45e48dd68023005489983b11b1a2eec6a580fb150e05cc09b888110a2115422d8dcb1b6a0f34128957520660aac06f8d6308120d744a080110261094609b83b11b1a2eec6a5845b1b6a11546e583cd01f605cc00a885122661c5c3848cb304a202c49a0800b06ba2e541718404950f04240818a86977704340c78c2304110ec609b801510a204b43c486930d320ec4659803f013a4bb4bab8d631b6a0e2c1b28bbb1a9605cc09881110226426c0298d108763043c09b83b101ee03c46a5917519a50ec609b801522660ec4058809317e756f46694a478606538a1d8c2ab1ad504de1d880151a5e04544288131026e05dc0b585791ba653d468843b1802a44cc69783b119662fcc5238d8c97e703e412894b6948f291c6a5835d1777063c8ec4a479a5e0ec46598015226652e415582511ad636321d8cd2f022a2fcc00a88511892352c0b9813106ba51146b18a47177609bc1d84a4798a21f1c6eb88bb148d3146084803f1ba660ac25284c91bae06146e882892079)) (q (ReplayFast.packedGroup 6 0x1a4c34b800709b6126428087872afe16742bc8d610d2a00dc07b89e128d640e46938b95105a404c89982ab0166558cbfa80950922210469a8d370cb220ca4f0c0b701ee00dc0bd8007008a04640c08bbb02be02440d580b3226621e40fe86591bd235fc2688c1e8aa71a4c34a810f0aa636546c986592951276634986950a9a52a24e8c6930d2a01244e889d919b61b5c4f04adf8e2e1c3c18f83170d261a5465d8c9b194e0bbc56f8ae10dae2b8a442c00709b622146b18cd71b21336614490d899af02dc22e8de70f86369a442c787000e136cabf859d0d261a5c24c85011ac232dc05b80f719ae44cc06b80371bca336469392f71afa221460f4cd78166558c04a8cd7108234ca442ccb70e2e1c2434a9487110a0dfca4b82e71b7a359c1598ac699b3358465b80d71a4e37946ed804f016e03dc01b86930d2e001c26d84990a021e1cabf859d008a01546bd8cd7020621040088d331b22025413980b319b220f4a138d792df535ee07b80370d2a1a64ab1883d04b635e6130827b110a544a06bc0d7000d358662a80069a432d345a984ab167933fe3198b4690671a546998d2119fe00ec137804b106616942d390391a612eee0298bba86db1e5c1b64d4b9b4a11746c74d2d9b2211746d34cb9993632dc65c8c9f196a210432c85a7194202fe0d680be9a2b03ec07b8ca899b3345466c882d226602cc65b86591971349ec188ddb09a2377a68ac17b02da345266cc93f105a21f489981fd0166327c0d68ca089231244a398cdb19ae33646638c9b19823354268817b0cb209bc07b8d118b4e20ca5cac04f009a35ea442c17b0cff05e46d34491807600dc65242b1835e44ecad540ff9bca4f546ef40b99a32132c68940b7800e02e405b943701fe0434ab28787011606442ce957e81ff1c543c380ff021a55b433a8d8c81ff19fc2cc8d10817f045c8a440b7817202fc00387870d261a5c66280b72a5e03fca1b8b950b3903fe34b8693016e60346a784df0932140434a8c5506361f0c6b18ca30dde35346a08d3f0922098402784c902fa221205bc05109b6040c05b80ff2dc20ac207fc0ff016e354c26d957f286e1e1c3c4859d2ea251041c4945a816f136cabf810318aa50dc07f8d3b0f0e608469380b70b39349ea1b87150f0e210430740ff81fe354a158c7811a4d03fe02880450f0e1a4c34b84db286e040cabf849901fe0a04a22808f03265bea07fc695063635342658c55194600dc26d957f0af21a4c34c8d4101fe0aacbfa823d1e6634fc1ae8d3d01f20ac46a2838319c605d409c8851183d03fe6a082750d2a0c6c6a684cb009e1a4c34b84db0932140462a8ca301fe6034671887f02ea34fc442c0f9202503fe349869709b61264abf94370f0e167442090d6817302fc07f8d54816f603467186930d2e1264280957f0af2328c0228d2d10aa20fc44280b9016e03e40068d3f274e5d446a04d2d99c6014438b87090d2a4d2cad88d011a8260440c3945120a260bc5634cdd8512416a5d5c38328c92e5662a84db1ac612446518d3f01f21a4c34b84990a0255fc2bc980d0f8e338c6a08175017220f4429813906ba5194a2044918d261a6415597bf304103fe07f8b9519b903fe003866901fe076466e40ff99ba124407f431b8a7e1b1205fc0070d261a5c05f831b175654bcbfd8d2d000e2eac688d3732afd2eae00386870f0e50dc2ce810d0d062eaa659c16b26492eae3c391930b391a1e0c48cb2826f19cc09b431b8d2a14c436280450d261a5c6a684db286e3154abf8499194615e42809563107a214c486831b301a353c26486871a02169c0b885de8d0f03240298119234e077c48d431b8af21c543c38ce30b3a4d2c680936d0c1d02fe00380bf0636035c6a6431b800e1a4c34b84db286e043462a957f0932140406b8cb5265206ac6c686871af260b206bc6950a761b1205fc0071a96035c05f40d98f021f3a05fc7870d261a5c26d9437021a55fc24c8501017e4ca40d580d91a22167206cc189017e1a4c34b84db0932140499481ab01ab04340ff40bf98aa04340248cbb0996036465480f504e6035418d81830ce602fa18dc4db2afe15e462a8c9f063632744fcc16b2d9d0c6e62a8c9f0d261a5c26d8499301a32dca3585a7167e153409b40d581ea136cabf857918aa011465080d5193e06e4a75884710a6217c6cf40d59942025c13980f50996043402480c900a644ac0c191a70222046464e938b02ea32ac8288281194e3294177820d01aa4e44449884a81b3315465d84db2afe15e406480450636328404b8d6101b20194069884710a6217c6cf8c9f00a6469c4a28119195605d464e40d998aa32846b084db0d261a5c24c810d008a1a5406c82eb3032329c35d82f3196227e40c181d3040e15345d549f99942358406487810f0e1e2434a867303b627e4881818923510c6e0e7831a81b3136cabf857918aa03240228ca11ac2025c06c884710a6217c6cf8c9f00a6469c0888119026632726b0c10d037a06e46588c9f0ce6060cc00431b8ce650dc26d957f021a0c6a06bc4df01ae03c407a8c551ac632a206bc6930d2e137c24c85011ac220f44239563286e043462a8d631af232a46d180d70356363218dc787040e0c6c0c8859c9b470bac17797ff194d3586349869709be126428080491b4606ac9948c551ac1367e9a58117193a) (q (ReplayFast.packedGroup 6 0x183a09cc6950d2e562a05cc0b902a904ae23484ac81af596c0a940b990c223ac25640b781f6228c68a809b016e52946c940b781f6001c05b858719d234544518051183a184487140b79a2a228c0288611000e11e438a8787016e4b042d040b781f6228c68a80b703f607d405c8cd1175902e63088051007e026c84d87150f0e02e46c581e10c1d02e622992eb1b0a02e46b68ce8817305243c38789025a51b4095841303362c6a05bd5551a0d001e00380b701ae02e462a8d14817302dc0038491301a4dfc6b08d2f063605cc06b85012ff615e4349869913a202e413089d9183e2e3c523883d10a604e49a5835d183208ec3e09169300e29825c7c26104e609d41378b8f1b09276624880d7195209cc4ec49d19ac20c6c003849126fe603469785012ff615e405b89d1183e50fc65a49d1816e001c248980d26fe35844e8885d1a5e0c6c28097fb0af21a546828c9d02264d2c0d9885528ee20fc2d29563207232d264ec491287e344c9b68d30817302dc0038491301a4dfc6b089d11a5e0c6c0b980390a025fec2bc804f094220b426589d9183e291c41e8853269630643e08d3726da02e260ccd1d26da34e2523c0b7000e1244bfd857926fe603469785010636276460f80d70d261a64ab18db90556330c3e097bf3005276665e87c11975274600384912ff615e418d80b710a24cd49bf980d1a5e14044e8934b18aa1244650936d193d1a7634e8ca893a344cc42897f301650c6e0038491301a02dc06b8ce908ba33ac3e28cfc81af001c248980d09ba01140878d63063633ec06b8cf513a209d41348ceb2a3a339a4e8c0b70636001c248980d13a233ac0bc8d61193a03dc01b84dd26fe34bc6b18cfb021e1404a89883d08a6558ca928cf1197e291c67049d1816e35840038491301a0c6c64e80f7006e13749bf8d2f1ac633ec0878501008a5d4488d8cbf00a6011c02b956319be33d441e816d26d10c6e4e8800709221374c068d611ac65fec05b87890d2a276407b80f31976326c18d80112ea232d4653887f071232ac35d8ca506c617cc60c49d9816e05cc003849109ba60346b1810f2ff615e40228cb9107a214c09c934b06ba4c3c4ec8a611a32014c88d49d993b2001c248810f2ff613742f9855c93b3001c24889d126fe60344ec8d2e99732744003849126fe60346978d610d2a335c65c8d0f196a27643624d0f99ae32e405b800709224dfcc068d2f0a025fec2bc8c1f2ac6341624880070d2a341418d95bd1a613416a1f8cd499af001c24884dd26fe60346978d611ac61404bfd8579016e32ec60f9563198734dcade8cda9973013c05b81730072001c248937f301a34bc6b0810f0a025fec2bc84dd008a132c65c89f9105a4e2c428800b027202cc1ae8c9f261e014c652911b2b6232aa65cc0070922358408784dd008a09d41378269197232aca8e8ca69973001c24884dd26fe60346978d630a0202dcab18db905565fd48b48011198d2746003849109ba274432b810f1777150c2ae49d1816e2eec6b0800709224dfcc068d2f0a025fec2bc943f1972274464d8cc3183f03dc99a92c52a492746003849126fe60346978d6109ba358c05b89d1177605cc08785012ff615e402280f3183e014c0c391a7011e044413081332716215441f95631976132c65a4cb99776001c24884dd1ac2358c08797fb0af202dc022943f26da307c64d8cdb19aa3304265927b04ea09a4666951d1991307e5dd8657000e124426e937f301a34bc6b08d63021e1404bfd8579016e03cc60f8cb9265214c42ae4cb9a8e632ec65a8c9f099627e41348685194d307e05b80f302e600e4003849109ba4dfcc068d2f1ac2358c28086950d3206cc0db8c9f017234646879563129a44cc60f8d049777195c003849126fe60346978d61021e140426e80b7193a15742988543197e4ca40d981af19be4db467049fb830e06ac4fd4b95899624fa5c7c7170d261c2434c8d59303e5112570c101148d2b7ec03948e8923001ca1b849093c306ac8ef4885aad220b2420c1ab27d920cec038b948aa71a4c34a86ee8923001c26d86931ac21a5424885530dde001c26d80b71ac632a4144869d88ba32aa2a9c0b71ac2001c26d84911ac6345434e888502f61a4c34b84990a021a5437791dd04c20a0c2a986570cb24dbc6c98d7f1ad20134157853b202613246ee4553806e02dc68a817b0d261a5c00384db093255fc2bc8695106601342a9912316d213242a686c51a9520ce6b7845d1ae1154e01b80b71a2a05ec3498697000e136c24c957f0af21a5402691230992352c36285530a9a51322a9c6930d2e136c24c870f0e2e1a54362831b0a9a0c5c56e4491910a1a4c34b800709b612646b080b70d2a1a644198085021e040c2a9825b09222b7a419c7811066601c3e74833906622143c3800709b655fc2ce85791ac202dc3c08695092232ec6548adf09a20144064831b0f9e32e482d83b3284d1246a4780b71ac23454442817b0d261a5c00384db093214043c3957f0b3a15e402286950d3200dc4f0946b2072349c5ca882d202644cc15580b32ac6024404a8491213604ec08d823d30351246349869900ee014411c8490906722146b086930d2a1a14420805300ae2e3c4ed89d3138e580407f85a70db620cc65a48418f0e001c26d957f0b3a1e04b7087ce90671a1405b888502f6) (ReplayFast.packedGroup 6 0x306452d8a6f277128460b090bf0e4a05843a2897d1226422a4fbc04500861ad435b86e50e6e15a465089f7142225fc413915e9497010c0228a830d6e1cdc50d49f9809627e2507ca3902c2010c0228a4b14e629dc35a86b70daa1cdc5078745115e424485f4a3994ba28e46658041008a48bc537c611195529663c791989473292c5378a4b14ba25ec4bc88ab1fc229e45078a3919c2296253ccc592ece29e262cd17119a2087c1a1879707e64c1a51ccc59183229e4a018a3899c3058401f804322e2283c14b8a770e8a1c7cbe48a7914fe1cec20183e505c628e418f94d494df5e640b04a5d99be26924fbc07d00f601fc040902102c21e843fc90e713ee1d4453749f782c21e8488392a30ffa439c4fb841114ba0a8483b4cdfaf420582668ca3914b233448bd4cdb92ce3f3485f8a4e999b1ce401f80451999335e1ff89a899a328e41ff8a58999b13cc312852e9997330c4f34cc9863241a41894cc78ad2186c3074ca18c3601040228caa840332842974161840205844f74cc3808201142b486230b41330638e87270e425a3c541416182c2192c4c34cbfa46a1f8a65ec7210fc532ee20b940f1e2932e677a83651e1532de02080452f6232c63c585a0995715a42d04ca787d65c2a61ac78b0b3d081e20e936282c318d40b08045008252343d485690b3e1f0410349c99dbe394c759420783561d7403d8019003a007c03f8081101230d432384bb0d9a096c8ea90e5052e0cfa0b0c07d00f606ac1038045008252344e489a503ee006c03e81ab02c24f744e149bd83ee2722100c9ef040226f2254c7211ff5080603e80810c6a5f7c31a89c90f520804408972727fe191c4e787c9135e26d436a84a884032724325898703ee01f403d82010082011432189e713861e4430a85cf2e9a48dc91c8f37101226a41f286052c55329639e82e2994313bc2ae4c9f87fe45ea64ec64b0351326e255907494c7296cb938a629907293cb938a5298b3100453f4c558e4e1cbc50a4c3580f6006460ec6470c96039a60cc3fd22f5005604980f1002a5d625fdc7352d1d2eee40a87ee975b1c8485a4931902a24c253fc2970e7652fa53ec46900e253f446d8579267212b2530c69f2ac258e245ec1031179134e2699708917b135429f85588d0b4cbca5e449181120214ab2424b837a0d9a0f0c425082e30020cdc5910f1902b6161922a80cb07dc91c40598c2a1f7200bc6331631004602c80b7002e340400880ef000e11e43c3819b0a4e4b6c06f862f015a01920cdc01700b202dc5fd8d0080b302dc5308017802e19cc00b80ef232603bc02c80170412022c044855301b10336011813e815b0644a8386490401019645d859e80b3005c33980ef26ed005e05b80ad1a3e045c00887150f0e066c05b8d1f00221a4c34c8065198a03d404b8d3f25da533c69d86850922001c05b8d4d08d2354c02c8067007a34f4c17820d002e206c46d888d29ca033412640ad802202dc00384790d261a5434c81e1015a019402a8057198a03d469f92ed299e3254c178a7e83c302dc00886930d32046cade8cc501ea34fc97680072b5a3544671858708f21e1c2d08693299e32545a8419b8052066a032c03f0d321a5c45e4011849603e4008806513b20ec453e8d8f1a0e03e46c885a701e2332c05b8d3f01de2eb40c481e0975b03e400384790f0e167cc028b4c94fb01944ec83b1002202dc0778695299e29f43428bad1a02353cc178d4d0b4e2d7a5dcc58528d92eb681282850e1e1c5ca57833c94fb533c03280d893b31e043c389d90b950196077801123260192523c00708f21a7c6ab94390726340a09cc54326dd01962708011049603c405b80ef17763312008c66b0f021e1c00885cb0c7204e2008c24b016e0ec40328a47002229863398d00948f19cc6a74065800e11e438a87090a5e19f433d8d548023195c07c80f1016e019403480070d261a543398cc51a7e3534a67801108d2169cc1784b118b2320c47284811212176a4ecc4d528d50eee0c48200849702dc651824b19360c6e0ec86730405092e05b8ca301de03d465486730412533c3c0818f049507860ec8206816f01a4077800701ee03cc05b81e11936533c0088cbb194e0c6c65a84690d760eec64f95bd1942045c0d689d909624e14a3b49d9863632d42d38cb70a8619acbf443bb81ee078405b94cf197603cc64d8011194e0c6c65a86bb13b20144a4f83ba93b3001c34986950086298453e43bb83c203dc05b80f31936004465394cf19760c6c65a86bb0e2e1e2434a8ca1148e32bc1f08b2307762762530c69f1949291e0f080f7016e03cc64d8011194e533c65d831b196a1aec00386930d2a5fdc652869f148e079c0fa8bb8948f32843498695196206c40f48bb893b332c4181913e83c302dc34280f303c227642488cd5000e02dca678cdb0d321a4c9768cc70d3e01a40338cc90d7603643718937110235ac15595be93b303cc0f0849119aa001c05b94cf19b61a6434992ed198e1a7c01f80ef0d2a13844ec8cc10d0a332435d8a7f223633341c98c3493b3138400380f303c2124466a8469016e533c66d86990d264bb4663869f007e01a40778053030e023c13c8cc90d76228c470848713a315e4a7a48a380d2019c46b86e28173019403480b8892314ec09c431b8a7e04e20f0d5bd01361c543c3819ba94a)))) (q (q (ReplayFast.packedGroup 6 0x2044d28987137a515420d89e6803b007c097801d00fe267452588350daa23e45478a690d662a1436b89cf151523e652588f914ce04bc51d8a2691f320d436a812f142e1acc47c8c55143a286c4fe976926c1287650b8793025e28bc50e8a2b2cde28a250eca17143a1d243c9958e943b23e441a86d50d6604bc03d807f067a285c00f804315064b342078f42906b292c50b8a2d143a299c47c8a1b22de20d250eca2d1496285c00f8a4d14d223e450e916f17f62a1247cc12f00f601fc19e801f148623e2526d77526c128b60978a4b145e285c00f8a2d145628a451387930e8e42bc4fe8a4308122932525c07b010228bc280855894931e4cb714a2f8c8e1fec548801f152604bc5178a3b942e4d844b789130e425a42502c1b7037e3ab24f3d0351e0123e6204963c807f279c00fc12f00f601fc19e812f140a4b3447c801f007e010c50acf751c3e0acc7a44a05803e00fc02182df131d23e6408899c803f23e466b801e93bf104cb6c49cf84ae590a47cc8f90c96267247ccccd133a191c47c8986935f1fbc39d8404803f267403e807f10221ea44ef89af22120f241db87cd0c8e007a4d7c07f133a1ea440897270102513a47cc7d72e4e04bc4ca89cf136a23e44d74a038f2e4a5a4efc99d0f522044b93812f00fe02048c789df088256024efc99d10221ea403f807d076e1f348c7801d00360d6cb9380810ca61bbc00fc99d0f5204bc00e801f01021a543ab94150b6e12ea4cec9ef0ff7295cb9389cf1476267414884230ea604bc03d807f067a280cb1e83e50ff6251c4ef871f2d21280e4ce83b91476277c1938423025e01ec03f833d14ae5c9c3a98a4b0fee010c02284431e8a3ddc5018947140a28545378c82940b1c7c34f96209407267451d87531f9a535c501499d9476277c1938423025e01ec03f833d14ae1d4c52587f7008601144ce8c9f149e298c502844314923d147bb90b70d3e47e24ceca3b13be0c9c097807b00fe0cf452b8753008629fcb1e90a307ca294c4ce4a7f931e295cb93899d139e277c51d84232336225c53ccfcd2f1929be1f496da94bf1c7c211875321ba42448584a5d80860114b4786b50e3a57f252dc3452625295e52589e694a753545244a4f825e01ec03f8403067a58f2359c043008a1aca526c73d0e4200fc021804505be590418f852f0c225644b714a4b825e26544d289df064e277c3908745216e29164be89130ed5280e0978a0313f9290e097807b007e010c03f873d05360cf41714a37885e28da51dc12f1329280e85b8a02946f0a44bea4a3387e222fa4ffc2492fb527de86a89d7a1065b8a4e1c745086a48c241aca8317f6299a35bd0051f9a10c497f416192fa244cb34412f9386279c09786b7183227dc0b08791198220d452f95e314a120d635b812f02c2306414b89f713ae259c7e6883493af1e4401f80432f8a45941f283eb2822295a4e1c6b7025e100c53f46b7931e04bc4fb81610d6e1e543c88c831386275c5318c9f06a22a3cbd883a51465275e09789c302c2320c20f96db24161d144a38a4d1505270e1f283e922f6298a35bc98f025e058435b8351230e270c1f489a89387263c35b812f06a205844e189a52db626a24e1c12f02c21d144eb89c314a1275e1a88a5e938727fc0b046b782c2263c35b812f2bf2269420f83e513ee279c64f89a92db60d1c3a597cf13ae4a144e14a33883e0cac88e90be9423107c4ffd17121f2260448f46b7934a337c910421f8f420facb5b412f843e04bc4c7457fa23a1ffa097c21f0d6e01f403f83b713be27fc4be897b12f2455c48988ab116a269403e807b00fe0204a2c81610f421c7c3a289f70f2a1a2c3ea82eb007e010c0228343074e5f6cbb08a110afe04bc7a686a31c4a2b541b280f929a9284638f8041008601147418e8d06d61a7c1f28767063e58f24ffc161106b42fc4d247678e8a1d9a39fc4f30a5d087e35b873f07e6087c4fb87950d1601f403f83b7134a27dc0b087d50082010c02287a1074e20d4741857f1e991cfe15586b700f601fc39f8a45067e290c1958a1113fd285e03e807b00fe0204a2c4a1193ee01ec02280810a0212047c18a09902a157a4ffcccd146d1cfe35b89f70f2a058491089671f9a5e6451946b793ee058402180450d6e28ecb9386b51422291452186d513fe1e443a290ae8d6f058401f80430e7e1adc50a8a83052e1d145048a8514fe1cec1f282e3063e53545274a0982c2336c9b046b793ee1e640b08043008a5c9c35a86b70e6a1b945088a4b1412285c50e861923022eb239fc1610e7e273cb938a8f2bd6294a526c16100860114b9386b5151e1b5451c473f808601147f3896f1266244c52686b70e6a1cfa526c161150657ac527473f8fb20aac4fb81610086011439f8a4d0d6a186436a8a3914cd293638687070fb20aac4fb857902c201ec021804500fe0cfc39f86b50dca1b5451c90b9151210448bb88fe94731d144574a11808601149254a0f87f2453c7ed49f79472283c5088cc313ed28460228041291a05840218a4f1906293435a86d514a233043a293b12ec527de5078a3913ee292c54789cf02c21e84022804100861a4c35a86e51512107c1fb874b2d625b6c3c98a5f14860d442b493ab0b3d27de0218045142227dc542924b143927de0b08041008a1c844fb8a15217e25e441293611476) (q (ReplayFast.packedGroup 6 0xe041c18f6d0cea38a471784571c3d240e30d94910be615a42ce86311816485c4818d23113653c41c086750fa1240e30d85f30ad216743188c0b0276485c44f88fb198e13fcaa348fb813a06a244fc03711360e041c1844501c238346fd85a71c1d226e01b803b1c2a385c2d38dfc906f136c2ac46a78c6a18dc4cd83f50d4d1b0614083b68d4f1c8401d879326c225b4455930914aa460c4fa463d87d6106484689791fc220943f087751fb10e5615a89d50c7a26ec31889c10f4612ac35390990d8225ec1ca89a28d4f18d44f6463d8c6626ca314c415132d0ad64ea82b513c90aeea6b889718a90ad615a82bb2bba00ec2c5873b0e66281c5099293124618d47e690e7143d162e40a91b885770ad440a82bb141a1cec8dc42bb902a5774314907123de1cec47d8a13140e36d4491892b1f9a23d46e58a0b0c7a287c85f8a00856b20dc40a82b507ca53844dd42b5906e240c398858b102a00dc01d8dd3056a29d4540862929c21a9c495892d11420aec38188f50e6200f401b850c8d4f00ec01e8fdb0d4e290436a87c90fa20dfc9ba42b5806e00ec19582b51136227c47188f51b6a372c3198a6c906f20dc481d5dd135920de40a8837006e00ec1f28dd5252624b445082b5065627722c5c5f30b1629d440a8dd1237629c22c5c5eb0b9a577401d803d007237543ca872b0d5224ac47a89030b16158c532863314f6372c5354dd5939a374e40a91ba9ba336d49df926e9b6b1c7c6da4dcf883e5cca6e6c7a92b31372e01b803d09d21c8c2864db992ca427484c4d0382a2487480c4395920e158c1ca907e8b5f0e943e84395872a16ba219c4331a0536d601d803d0dae1a9a6d3c73705360ff4b188235252258926d2c78f0d51368e08b81bb032d367e1788cca9b2703e4132914104a1097e12e825f011a00cc25e40198032447a6c7c019293d363600c90009b170064b3f4d7f803241ea6bec0192dd535ee00c9008854700641514d79803240526b7c0192ce1359e00c901e9ac700648954d618032565a6abc0192b49352e00c911a9a7f00647114d398032510a69bc01924cd34d600c93d09a6700649d9423f803208fa698c019261915ce00c85729a5f00648164d278032469a4a2c0191289081600c82049a3f00648894d198032429227bc01909ed345600c90a689eb006427a433b80320cea689c01920a100d600c8034811f00640474d1182e23442687c6350405340e1248d029a0f38bc1578f529a0b1e1cb7c80069a0741e484e973299eb1e1c3c196d699e359acbe24ceb8ea21e7c3fc8ff122c133a600c84e121f5339e88681bf036e3aea672c16f02a53386046852329da08cc24f40b584d602d2530c26f14c1337e0c6934499b73394003436d8e560db2650c71f1941327e64f8006945b013c5164571b01a15c22a9c4e30aa5335e39397c89443107c5104cd18c2a5e7a098c16b0261333608a94c881cf040c073412b898e04aa41ac3511069007e26b801e999703ccad54cc381e25d62660c18b031a1f4265bc42d2c9d32ae0159686912b132c44a4bff8e6e2ffa650c74321b9327e09694ca99070d14b874c598e165b1a62ac7251ead306620d918a97f7107c9054bad89c64102549c03d29f92a461f48e68951f11b49a84a8d8c2a48a2545c7232b292a2600c84e5050e44c2098c11302612a1636491aa95070b34ad94a7f9e3e114c7c74a778f5a4fea539c4012b1129be00c84950ada0cec27a80bb0a5d29a63cf95d494cf1ce48294a6380325ab48714a5d9daa39ac0d98f3c94af159c2f4859c94a715bc02b80530bd21eb42e54a51aefe420cbb14a4f8f5a17fa525c40b081e0f441c44a438b72497a51dd1390bc1254687e8950945f0064a6240b5855e02d40068222945b132c03e419b831a066c9a24a2b809a59441264885806e2212514c1ad02a90ac607982b0944f0fd41fb8ab4895b212447580d3001e12b250ec1132985286e13d893a85db09ac176955c943311a42638486942f062c8fa49fd85020e04a02938693df00dc078882281cf14fc07345718b2e063426e85ff0f7e1f1caab948b270e15c499e49e78a964c624e7d5c901820b5404f48fb951a1cec50c46bd8d7a23ec29949bd83ee4b94bc649b581ee54924d4c039006e37da4d2c747122623f490c499d89d21d1c29949959706185c5b7498f8f5a5f924c3c0192216433a47cc28f07d25a8241ac3fd07091fee3598f2908a23c4a359c45d2e8912fe266848283bb1cf414e80bb05c504be05181e3035102060c2975280ff07748f0407d80764b2203dc17102a9011616f82e5042208ea020c0190081010e00c810f0083388c88d87ca807f0064029914c803f16f48d88031097d00761c894c680371c1c38982e6803304bc4ca803f003a011400c801f064e006c528924d2bd22a0a00fc415007e0fac148801d1982007c3f191890fbe18443ba87912e2e23148028913119a117c1d28cb714ee29cc3a48a5c803300644d4401f803a259c4b9900510520efc22f8341074a5ec200cc7fb13de006400e804100863ff41fe801b825e01f403d807f01025154191898e8033192c00f863d00fa006c0af801d00f601040218ffd03fe006409780e507fa605c03f808128aa26944c389b50836033c72d8e4f1c7a0f340d68e46803f01f4325801d00f601040218ffd03fe04bc1fe981700fe) (ReplayFast.packedGroup 6 0x20445948b250f42247c4be897b122622d47cb8d1b0daa1f3c1d2950b073642241208b210e3e1b5c59186cf0eb65a445694d1b86a210b4580891f12fa244c3a293f91a353e5e1a8842d16022c7c3ed8b270fc62044594891f12fe209c4be8913164a1d142e68f97163642d468dcd1b162d42d6309865a9a370d443ed8b270c4a0c1c68d4f978fc60d442168b010fb62c9c4088b29123e25f44898b250e8a5cfc68dd0eb15711f8e1a887db164e574c55c8b01085a0d548a88b170fc62ca448f897d1226346c3248b192eca2c9268dcb1f153a080c2228f968fc72c04321864b163a2a740b3815121711f6e1a88b01216a2ca421687db21ca259a3edc35121762c7c58090b516521e843e9842d06aa0d043ed8b1b0f2218dc3188a9d02ce2c743fe81510ac625ec4ac86711a351f6e3f187daa1cb3f3448f47e386a242ec58f8627160242d459487a1085a1e2c3c285f30b3a02a41ba8479092a1f3c59086d50e4e1e3c59297b50d451f6e1a88b01216a2ca43d089ab085a2c5c396916516361f6c49e922f0fc62ae459083e5249a123c6ab8b25053a423c3a2909127a51f6e1a890bb163e17cc85a8b290f161e14308859d01520dd431994910f9e2c6431886d50fb61b9458e8db9164543862458034a1770d442168b01216a2ca448f8979104a25f448990bb0c2a185c58d8b1721c2454c59087270f1e488455c90e521da2b4a17ac97b116a25f445382f5073543b6b488b24a1cb1e249cf9049164a2c64b8f8b22a1c32ca436a8b2521bb1c84b3450bb927a48bc55c8b2124f21b5459287452a4642ec56950cf83ca435a85dc721127a48bc3f18ab916420f94baf50b5a16a20241a890bb0c862c7285dc351216a2c041aa85a5219e42ec0a8864b1539433e0f58166a1770d4431a864b21732c7c9ec8a9ca16b0d44580842d06aa192c54e86350c86059c58e8151163e2a7410181f71d6510b61a8842d160242d420f864b165110b685a864b082610b285bc4db0abd10b620c8b1488531e7c5844427884e10b42148ad0884f2a5c2138a9aa16b42d420b8413153542d61a88a9d083a2c02859c37520951426391891311e61424b8d8764a153079422050a789ea4152852c18f021a28ba84ec29721371a4c39b871a930f1e244c34a33851e28ca84bc75b25310fc614783f1118d3df693a90b68033014400c449b89ba1efc109878d0b1e126a7bcc4dd0f7e064c2db858f0bfd3dde26d938081531e2c2cd40a3814602a418c4e879d0e132c2678f792b463dda743c16d009603dc01b857924f620b474395150b2e3df4a778f76a1171ab4ad094f0a0ff148c08484db0312551cae49499011e00b411993baa0f7042426d9528a0ef05ec89b5071821e138c2ac506d841e0c0402a84df0d5a3ccc15f84f527c1415e2d390518226242a820c1910bfd29a61a283e70f2629a24cbc41507ce265a81ed11708c205b40bd85aaa067391c76c81b31d4140b613e821aa043173c2ad976292af158c3d3927e81c71d7c07149058d1a1e8c2e785630956255c4829074a03f085c12d4c09868a0d1c60450158ad2485c2d085f9238d39a63118e6922094026ac6859e985b1e843ce879f1859400e080808e8cbb1adc48b865ca0031b5c62e4ffb9fc65e327fcc05504fa023a071c0e323a93fc6b4e8fa69fb3033c4004fc78f2a1a927c6c78506a65efc3e54f6d8f561bba159c2b31eaf1a7c5624a318e1a1c1c5184f4d8f420e6a2d7c6d50b5d3c362c996929cfb3c3477c83631cf93d1604680890bfd303e6138343181d0c3618690a90e350db636a836c9e870d441ff8ff89e571e4c1f797829d1f3d447c683631d1d3c3e27e84ff00693bd61a982389d1b15bcb624e83ad7242fa735c7f51cd31c2c7f24e53868a0f9c1df4d8b89fa362a706c6171c1938ce32f89690fc538b63c6859b08f2001a714d3df2f8d389ebd7808905024d141c34e2581060eda711c25704f609f43e54e178e8a385619594d7128e1daa706c41f0f420fac1a38bfb2b9e259c9dc4e0b8f320d14be74dfd87ee0a3c9884dfb8f524424bf687ca9bef022c9294dd985060a241c44dd78e4649a2398c7312115275e4eb97629bab1d2c8014dd1a10624f26e5c419211a3f8c9614db586fa08da24dc4710935369604a81969a470a5cb864a81850a0a0416f4a7b870a0d4c12b4a7582265322538c523092d29be01b80f9127d29b620f906d2f3124763a3891c94d7045ca9d4a65902a47ba52ac6930f19290613a97a281af00e40b980fb10450036132937b108e0344005800d01ad287e0c685972a4d284e2dc81d5181528360ed9102941703c489d8cc28f77454c3dd91c2940f054485d4a01aec225e24fac7ab0dca1f2a4eec4d50a7e566a4ddc4e10326010a4d6c28f0e8a0cacb6082b893471dd4be2499788c6458c4ad492d89c6157a363c6c72045247632d891d0ec9248e39097690fc513c6278847692071edc66f489f8e424a24bb1489b807600f43938da48d4f08b4537859a872b1ea43e642b5872a0ad44ee86311382275435386370c6a186c2f985690b3a485c31986c50c62302c44f889b1206435c66396312d11240e0d39546913718cc36289d5006e00f444d83810706240c33a89b30956382c71384591c59240e6ff8e330b4e38c244fc61b0be615a42ce8631181604ec09e80371206435c47d889b113e))) (q (ReplayFast.packedGroup 6 0x3c8440885f90f6e17dc2f9848b0b2e3272245c5f30aaa1cf42fb855d00e634141088cb10a2a163c245905517321c6a658cd05196132762aa937d0e7a327429787151c75327616f8e9f1cd908469b7855d0aaa4df4039873d05be3274172852f0422163c245823b06aa34d2790c5f70be64e92658ccb123193c46384871705cd38ee71d91c69df3590c25d803304ad3a7e384871705c939b60c6811f268e066a64ec70b24c5130638396d08013002473640aba69a02ac64e42d989ae1302162c2c505b1126626e84989cf306348e34c6f9d3e3dfa5ccc29d1aae10225cbca21172e10645cc42db8e8a31ba163c2db058d39d6385965c932f0c9c4cb4477806a0cec23b4cb9997239d473c835f1cf53b760c394d29d8710840fb8f009d7f05d49c54eb98e424f94708c7932f890b2e987827f059648443c64e09aa5a4d2480044739e2a3be470482b31e4100167978f3b1c223ae4788847302de0012736d1171cda05bc73c4ea19d4206c40d68ec29d433b940da8ea09d3f115422e8f929b2b4dbcb07469f9e9e1a7a6acc3d50f1932a664a98211589284600382df195236246ca82b31ab11b4e2da86d2923f284448f4e4583763b724e4c277208e419a48fc9c9123e39140df8e9e9cdf3afc22e84551ed500260b98e6e800b0024002800e9e9f09cc13582711e8e3d3a007c03d106220f42829509001e47c2002c83d0009446e077855e8d3f3d1c34f50018d321e327a3c261267e34c234fc26d04ea3d1a244c03b0d3e133c2444c5ba002316a77bc05504f2023a65cccb906c20d8c77b51199e1239740d98ec49ddb3c240d68ec499cf339c7328f2903663b42754cea9036a3bb288bc17502e605ac757500380a2400a71cc055011d284648f8a11036e06d471c5115872e51b26f8cdf11c9e03c470251139dc6395c0dc8eba9eff3dbc2298f7e9d7f3afc2298ec2941705b45054e6f82f205b4737510d84fe0a141c44df181ee03cc6f8476f87224b5a3b6c76f0de21db225ec4df08da134c37284bc840308042af510ba3121e3c98050fb863e43947e550ed8eb6597a872c45b08ae3c4a85dc52329e142e60d79520a16b0abc5624f57855e3d5a6f7c0f501f237ba7cbc11302ad3e3690684bb08ea1682688c04b1a213d8634c87090f1257041c44f5daa82058a5cac04f17293d6e1879342941706cc5054f4b8212157a76fc5c502cd3a9e025803913f2208c2bc885b0bfe16944aa4e4b92aa4b549a54e41807a47c271dc379033535860e9891a81870b340614d319a62358413982651ec135866988f5b04d23dba698c26704ea09c47ae4d1b841e418a683c36106ca3d2a681c0c7204e1cd404f44b38b4e530c9c284b2817311a405c4bc98f3e340a285c0af0a152a2e3ac83db1a621e14b2f4a15a5d22bac1f48ab494233a9c76f81b31c95247e48f81bd036206ec71d491f939206bc0d68e4091eb2a640fb8af4801b0bc41cb800c9057161c2828b2c8fc706e4a3644f78c6a2f22156ca15055a341a17ac7e305ea5cfc5aa42f5802e1f8cae9881516d62c44183861110222e04883897f104e0bd45a38625166e44046758aad097319145b042f5885a005c3f195d3102a2dac58888111702441c4bd89070f42278c1a983550f0a0d0427b96e915c60a443a9931305ea09245bc84b90eb250545b084a120151f8e58887e3002e2b248b890f913025a0c21687a10c665aec5a347e3802e10b43f18b1115922ab48b890f913021924322864b168e2d84b998b808fc71f8c00b8b11159245c487c898125462e048a892ce8fc7005c4088b11159228445c042bb802e20ac47a82bb16220dde5088ac8857723d4415821d002e0aec48f897d122620ac47a87850f121e2ca85821d002e0d4c1bb8f8d2f7e3ccc11c88150fc62b1438f8a8b157a53ec4928ac6951714c49b749258dae59a21bbc42d123e20ac4be88f506ee005c80d9589102a18443128745124a2aec56189bd0a122a5427486491579249610e87e2923f23d4415821d002e5f1c15dc745156e0a3c1f482ba91eb20ac216891f162223d44bc978c91eb247c5888235161a1c7cae9842d043a20ac40a8b0b060e18443c287890f16542c49288f50ee21a9436a93c50f9d23d64928235123e2c34588882b085a423c4be897f1226209c47a491f802e08741bb882b046a0c1c39d891f16e6441c4bc8a8b0c4a2cda545c92525264f8c5aa491f9056574c00b8235102a0c1c30887850f121e2ca8597c712fa25fc8ab8913104e23d45b3862516662a2c9fc48f5860e1894ae9821d102a0c1c30887850f121e2ca8588f51662247c545c6d527821f3a48fc9b10e3e1a94b109649045e247c59548f5905608741bb873b06a60d5494993e30e3e26fc9fc8c590dae5a445a9909715b120ae4158b1511ea24ae40895d2923f3584b7448f590562c4410e8017085a0d0455b828f07d2540a415c7850f121e2ca858377043a005c41588f51022406c7c648f597021f8c566482b86ee08741a98355060e574c11a861110222e044f98b770e3e574459d862318b22d6494984811256238c47a894b15165a445a596e915cd1f8e14783e922e220ac62a47db953618ae3248b04802f0d443ed8b27160210b43f188150c6a574c5948ab90f422c9440a862b162e423c4be89132eca005a3f1c3510fb62c9c580842d0f161e243c283410fc6) (q (ReplayFast.packedGroup 6 0x1d146784c0f8e4e442a604cc09181d385e3918e16942f047450b4a2982da28a27eac7212c9127be02489ee84c7098c996477987d61de25fcc16b250104160828bf89f2f05ac7cb4e3d8506422a538c4db14e136d61408db492631a04a5146ed8f5a24c2119c6ed0465363e0288d8e9af31c8c9f44c058e9249c2001c17100051d360178d788087138402146fd8dfa5b7a35ec74d0d79221607b88848fcb1e4c3f24a05980a281471e81b51c9d3f2e2188ffa9ef32c6c58f8615164d0b165578aa70c2a2a8a0eec5ed1faa19042aa85e91ef243bc7e586450f5a17b42ae807303ba4edc279960c83bb102c406856f09e655dc16281dca1df3f2c8db900283c310840f04fcb8bda3f2c7eac64126f93f2e2f48fcb2ff6292c8014fcb9f9643bc2f487c10f5a17b4322909120061fa41ff96370ade13cc7ea933d0a5d44162f79752a1df400c7e586450f5a17a47bc934d0b6216dc94691c8a1c3105cbad4ffb9ff60f02848c643102d3f2e7e590038c8215527e5c5b11fed28e6a548a389ef35fec5254f6f82d63a9a7a3c10d0ab93c863d08ae89e1f3e0476283911ee13afe3fd90ef1f01097e364825e9cdb040cbf446799e8e19e2535c09714d537ee32a84f91fc91c6638c82a29be74c64a60951b29be13bcb744df1a11e42443b34333866a0ccc04742bb871a0aec1c345ad81e603dc6f944fb8f3e1fe427d85ac86b701cca6e4219aa1e0d6c10c82e0813f14a404f4def9e1e3f92698d0d70aa908ce119938e985b1d146168c6fa35e1daa1edc3db1589312679e8e130a0a3cc25fcd47f27292a0608686832fd10c3607b80b2814b0c3405249af93f23afc763480d935e102234fc7210e462ce22c6c7212b225f12260cdef1be1126e0b9816d1ce1067e8b592f0800b43840cf818d000a4cdc2f985f71e4100160cf818d000a18d462440058c8e43840cf95151a62165c2f985f7274a1ea40029003101e0794279852f0e7a292c65881372b7a06349b68f6f1cda0ab47e58a94880f298c6ac437baf763c7a154c37b05064d22108c80b1ab1067e31a84e11e421a7c0cf821109c21ea48708005080e203424d860b0c8e18142d0855526de34147c6852130120aa4826449ba1c2182c3238605277a1552203d109101e191c30285550aba400c24a808684273e047628f5f222a3a220cfc7a921c213840cf92cf0c8e20342ae860b0c0a01cc2d085211afa13020cfc19f000a1ea43e582111ad64384ade936d101e182c32386050e0e1c3c3c68555221e400c882840722a6126c6739054833f00143d487cb042235ac2fc90e109c2194c0f295990aaa15749b79109101e44bc8a9807312c21c3c9a6858d2732101c1098477033e0ab45628ab915965e1c559440787a2101a2c6c70f1ef21e342c690028983181430586471a0a16842aa85210155084654087c709c200141089381021e0a1c5fc833c8423001487084e115021f1c26087a90c16191c30285a10aaa4dbc68284952d5637ec637821089831ea432981e50aaa1574a14936f2212203c6fd912f00e65ff426089611fd23fac116934d08ee067c2044a8189c22a0432393a49503438488f800521c21ea43e5912105be2a0430587cb2a16463a890c00521c21ea4305864726de39e288fc6051a0943962298f809f973f2c8729118a23b0d5c01a440786e2101a88bc085076d438631a90e0a1f7503c55c83f7164d4386870869e97f32fe4b55833ea02b40547c5409f813e409a877cf0908a63dc2870d0d71a61419e72f845d2225151e2a3981c9bdf03ec6f75055855a2a52819c73d05c940567af86bb1f09400e3839700a00304242974f95872e0e4c7ca4f939da23af41c78ec686cb0d947a44d318c6a34c48068e869eff43ec7e58f0908b23dc27b7d1c706ea066a7aecf5d1dde06d47554f5d836248027a7c1af1cc93d061bf87ca9cdf444c7378e4d03663aaa776d7a91f153a1e270855e9cf31e343e58371231d0bde19382f69cdf06bc0d68e429c7740cc71d81af035a38f271dce4f03723ab2020c1010081355e7768ee69a63191c7a04c6f8f5246341e4844089170f7c20544739e0206ec76c40058c8e00121edc6d7158d0016002866d201a5fa2070c7430e8e2d12002c5f30bee4df42458f4107b617cc2cb859526de17e400c97e900e6435c52587b71cf23d7408f819b06a613d42978e3b1cda03bc45d8d950f82454c28087c51012399c53d8d5705b234c42bc8005085a03846378e6f1ed6117474340059a6210b423980049deb114477f4a4b8e121c5429743db89161f043e287b710223d0440488071e9e292c2f9915307b60e1c9b78ef487b717cc6ca85f30bee292c87783db1ede1494a5380aa9edf3414055852120290f6ea0c83db1a0a3e349a697e900e60a9c23bc4f521c211da1edc58d1ede490c1ed4f6f8f120f64292969e9497454c525840b07a217cc9b782390d3246327a7d0d71e813bd677a838c9e8317cc2aa4f3b80f201d42ff4f2f845600d2790c64726f9122e336848a9df3063499b425b8066096a6abd2071df25a5269ac4a9155d122e245869fa01a191cbf442c185a60b0233cc69f1e9e3d041378f6e8917122c3108679259d0b1638387130e1e3f5417141dd8f1a0b140ee8d569963066c1bc8e78993b0a1c801448b8c8e122a5ccc4ef2be1122e2f987c10916454c2aa448b900e) (ReplayFast.packedGroup 6 0x48544be878f0f26244c5b393d311e92ed69478bb4976f5a9c5f683511b4e2dbc5ad8b6b154e36345b390d30e4225f448987ab1616311cabc845b0ecd2e966408c8f21d22edcabc8c3094bb115c40b8a5d16da5b347d78ba5189e2654a448c61219e30cc7d04ba5963e10647d08b8d219e2e944bc8b5b0f3e1924634908c974b20945b58b4f17471e44be24b8d8c92155252ec457102e5b3478f8aa71a4a10942228fa088ef1c843a28dfc88af205c5d184571a32068c32a853b0a822974af78b8d07ee2b045668a9503ee11dc5468abe971b34640d190e91e722d8c2e7847716ad2976ade8df729a62e347e18fc114ba3b542d38aa4971b2e3430b8b2f23d62a7a5c6d0e923d22d8a23bcd19034a069c23b9217283214846be4457902e2e8c87d881717462e34324855509e61cf4bd98ba5177a115c1f58f79163a485c86b920d03be47a25d2cf3d19fa116c5d28f8888af19242aa873d09e62ef479c8c1508ae173c5b14c15a1ae07946128c8c977b317c22d8bbd174b0be49b34b8d902e2e8c32a853b2f662e341f58b1d164a2a740fb89bd23d23de46058b938ad216725c6c8170caa43a479e8b8d2aee195429d8ba31bee334422b85691bf6166ca698c7d27763ddcb7e8b92971b4e7c2238b8d19192e4e5c981f718292e4e5d283e7172530568f48c4307ce30525d1cba31f5d35be3978dfc8ff70ed43fd4d6581165c8267ecf3d089e3ef264cc659235a3e6a646cfbb0cb23ca263ac11b2da5115e7bc83eb16ad113622b844d08963bf222bcf6b08ae3c0262fc659089e3eea629c22b2f5d312e95f91d8987f1e3c9fb4bbd9e1219647c34ba39f5a196478f4b9587d62c7a534cb5b15ea2c7c5348b6e8913001c2448a931ac91ece3d98b6e9723040c2ae465d9da63b5c35d8ebc8bdf3a8c72481b31db517b614790d08597001c26784c71bbd010602085ed0596190488542cb808233f432285e900b21fac31280070d260b2c63a8c8d0902317a1adc7c728790b2e10194671aa90106020805916d5010632e835b0bde17a43d685ed00b233f466f83ff08020ce4a048a290ade4edc165928d23b20f241ac86410c8a417ca338b111ade1fac020891f177e2e4420f8e7c945320448c2465d8c860d6c18f85e900b20f943228ba306b6191451487ad00b217349db8b8128ce19746f6910506e23aec2228b111e260e446fc465d80b21eb45ca8645276e2e042e683e50fd619725cac35b063e17a402c83e50c8a2e545d1cc7f187e2ebc2128e02972b0f9402c835b063e19145ca85e90b9a18543c88c4b17465e0c5884b959932314c5de8b951c0707dc35b90cc86b7190c1ad4e01904e19826ffc4152e2d1fee1d9808e86b71eb43fd88170fd637fc2b793b7251a58341ab8359211613fc27e835b006937fe2f487fb102e1eb43f5805907ca173432293b717022d545b5865da8ce19045928419155a0bd45a3865d15f64894b7f897928ba422a3fdc7ad00b2312c9db87fb079219141018b11083e2dac6fcd4671e511fee3d693b7189601642e6864504062daca338f091bda0dc422287fa9bdb519c1f2880d0c221976556865d164929b61d38a6c99fb17a402c83e50b9a19145aa8b6b28ce2dfc30a9776989701645c04ba3989633f40fb8ba29a3b1c9c5624cfd987e5ddc6254b9598a610c45de4b8faac64c9c661404180a20102514c19122050be617c83050e3513967e296e9257d016602c84e10c824e920eec7212b2232f202cc1dd2122077402c878109ca13845149453000e00f434986950b4a31442dc80111bda347467e8d55171e133c025816d104652a442d81f712a9139602c84e5286a5ff4104945e80b301643228202935326a45ca81bb037a390a5cace4d037e3aaa4d4ce651da206e477748eb82063a1a359c469098e12c2256c6b30959130610b8e2280b3191402c44ada1ca3dc202cd00303ba1814882805881732394258405981721f1c2f784c100321f0425681dd0bd217343128058898319049b744ada0ce355a05cc0b90f5a443c2f7856f0412021473c449b92aa12b443040b98b7202e430281dc817307743d6910f145217bc2f485ed0b4a02e475d849b21de444a24dd4530936381476c8e7712aa21744309133109223ac4d480ef0982446cbf4851f0a6214fc781812b1e0926a6a9285011d0e1554081853129d6393a24dcee31c2603e44d48e131d023cfc4aa816b04e621744308ea7172a44cc2678f352a4a5d5479840b9a21e02e424d81ad036643bc726449b9d5606bc8778e42817317b40ee94530b4a126c07780f701f61304bf4855f1bfe3804298853f0a3e045c70e80b91c35126e0ee87ad145217b4a29849a94533d04a17449b8bde17b42d28a292006140424d8df91dce17bc2f68e729bf34484778449b9d56126c88f4a299bfe387c701816d022e28a44308849065a0c9c6fc8e351d4e332c2658df51cda38c2778c1171452217489989b50a023a1c2aa81030a623fea739c16d065a0c9c1958ef31ce63a9c00a84cb1c9a39b47785121822e28a442e9133065652e288fc9b51072210c41e80371dae3b141399513064e3b4c6618e431cdb14fc7365115822e28a21e0c341002e10b41e0510f83ba42463f5909080b32a8c5578aa70f220162885c00708f24df45258554a1df150c736508b8ade3fda7fdd3031cb926f621289bc99e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0c5b5832b16de1d145ad879f0ff225f448993e68b132d6c2c48b6f0f3e164c60d82ab17122c7c52ed74b18be104452e4b8996de2d6c3cf8b6b0e8a1fe44bc8b4f0ac610645c4830715ea31863cc8a0697132dbc20c82ab16b61e7c52ec61116d61d143fc897d122623cc0d586490c4a2d0459884e90e465a4440080150a1d16262c98b6f1836188c6308ac30b1229745c44589a1ae1622630cb6f16b6164c5b587450c461e7c3fc89791fc217dc39d80df2e964d7418387ef163e0f9457a87c10f6e10644ad8e5319622b743818b5b0c922d047c692130eee2da22c9c59316da2d3c3c88b6f16b61e7c4e58b6b0e8a1c84bb193f712f20f9441296e30c22115cb6645939836164c6408ac316da2dbc5ad8b6b2ec625e44128fe718c132065ad85930c222dac5618b6d16de3744bb145939836164c5b68b5b16de2dacbb18979104a3204bc0936115e932065b78b5b16da2dacbb18979104a2c7cab98c6195ea29264e586490ad23f945a084e71b161ddc3d58b688b272d6c308859316d62db45b7976312f22094524922f15ea49345b34c5f880249ca60dcb6b03462dbc5ad879f19022c7c5b7841916b61e7c0ca86491682317c6309099281a25e4b9f8fe11835305e20c8c170ffd323624a8d32878f3f8c1e34c81969e1d140ca81a31df22c7c6308b6d0e421e44bd34c6994fe3e82630c7450832372c8478af512f23f849238ac32ba6100c3e282ba98bf2db45b7819503462c7cb6696ca854b1f2c1d98e7884370a941ab821a989f1e143e54c3198623dca623c6231cd530e661c8554988b1e1c6d08006988734dc3074c41ae6a167261ec7890f0e38b261dd8331bee445c2af4237850208da61ccd952d564d9a619c08b010615725dad60f1ad60a1c3e741bb976a3b8479281bb1d6d30c67cc8f51216a38aa612c3e9296d305604a80971be9137e26f8ff897d73e447838f2508ba3dea5f2c0e7005a55425edc1152ad659625eac0c3059a00acae64bcd9dc6395c0de8f28889b113478a8ef51e152f2eaac8f75089e3e025deca6b280253aa5dbc39119c92ed67678ea897670cec92a803497533a5474985810b063a425d3c793068a43425d2ce9b1f65027e084809f2b912e863c1859a878f10bc1e34b9f886205825cec13b1bdd2e6e6468fbc971b1e7c3d08b089287250c5bf4b858ebe4272583c7b50f1905860b0978c9473042499946cf8e5e347212ac255062d031636780c50e121fd453188172d9a371a367c0c50e121fd440b84079bd6379c32c8d54818b03142038b851a32115c0d28a3926ba56243fa87070e3a1ce45838b6f16b62dac5b38b4f16622b0c55387d50ac61e7c3a2832b0d161e5424084250ff237c44be897b0daa52a48ab89590f561b3c7ed83410f9e3ccc57a83b5076640c2583c7f50e722c1a51cd5890ad24d745c683512b0e48ec9aa84110f362dbc56187fd12fa244c51c8b6a971b2dbc5c5cac317132dac57a95eb16152e1620380c526ba1fd439c8589963e2dbc5b58b311c2e2b0a062c4071fea2e140628d1908ae101c2c487f3034a2c1c92887b90c1648ea583cdf7028116263fa873b0b122c1cb408b8b16b12c1e5c48b071717173c5c58af315820fcc78e4b07957e2c1c57895eb16a92e2e2e7972a971307dc32c9467154620ae8108aa48b131fd439d9605290220acb408aff16ca16241f98f1a90571fd439d95891712383c73f8f3710565a747964b8983ee519c47a8a95170f57ac54d4b85818a115c20387f50fe615a4316935d242e167432a95890e1a1c1c22b8b852b0e48ec22487b927b63ccc2a18f77062d2e1668c8df7209d29767a181e52b0d115e0d18d18818b101c22b80c4940f0d141f396a288af46945c642398c264082062c4070fea1cec0628239188a2ecc5c28bea84731fd439c873b08ae281c0fb84250472111452e8f2707d230f43098c38940f2e7c5d88ba91c2e2e22496c087125908e65f48be117aa1d1430992a8818b1fd439c873b08ae031411c8ba717162e5c503423983ee162411c8b85882e281e1f48a5c8473310411c8c3a8b132f945ed82398b9e184c79b40c58f3e115c3fa87390e761c2cac48b87018a2e5c3fe858912fa25ec0ca889d1202183c5c2878b0f065ebc10e8a9d07d20a3c62a8aac818b56243fa870b0e761ce422b879f170e55dc24e871d084a2e943fe819512fa25ec4c0860f22ae227448388290ac21e2c3c197af1c4e08747998239005603145cd8b1b140e2c025cdc1f717360fa41478f17207a11842318f1d1e363bec70397a504e217542e7804d001d2e6e55f8ac525262aea5c3d577093a2e1c5568a9f153a385c54a4b8783ee10943fe897f10e62e1c30787832ca6285478b8f1d1cf620acae48e06970f0654b029481038607040648149142a3c5c7038e61105639ea52ec4451e2a32647ce45898f3e1ff44bd897912023f845c29247173a2e845cd8a5d0b112e165c38ac523822e125d2c79f084a1ff44be891303ee55e458893f5088a2f2c5e686131e4d29765ce8ba109022e6a22bc7f50e72562490b95772775101e40b845714ba34640ca81a3034e06945d28bb71e3e34945da8b5b0e8a1c8468c81a30f3e2ef455384251f4248543c8878f047e101c5a787bb16cd2ef63a28aa7166210948698fa112fa0f5c4898bbd0e622b0a5dec79f0e8a1c84553842521a6) (ReplayFast.packedGroup 6 0x1c3498caf1abe3d5c6e1448b8c0a038687187810e2e1e2438480e101be122c1f087f10f862ed46868e7b1ced122e06f8c451cd638fc3c086990fd636d43e494cf1ca103866228e6b0c5e140471f86111b0a1c5c3c4848b07c22a1c87d8e9f063e533c8d188170c96191c0708d4f19c6327c6a940e18d261a5487494670e4203843b58949104a48bcbbf8b50950f001c6a28dbd19de34ac6578585183d122e6228e6b0c5e140471f86111b0a33dc34a83e51c921f0c245831f021e0a14bfb8817300e410c325864722d239e419f88331bb60aac54380112026328a543d0e928ce03840ee448b8916202454346e98e2e1c24a228c0689171c5c3c4870907c61ba42454e7f800e00f44198ddb25ee16048914e718b8a05926c2ce710f86361273ec0070d265afc5a74e7b800e11e438486990502570273cc1850fd6205c321864b02c939de38b87890e120e2c1708a149b0b39ac00386930d2a52a46c24e7383d64fb2738cc451cd639b6003847928c62d3a735ce6b0f0219c43e64e6b8ce239263c086930d2a1f24a2491dc9c5704240c58e49145e30f47154e6593a626fc24089b09bb7376c003463b8c765082730c3e121f538de6a2817b1b7934366de8dc3193e33ba5d4c011000e11e46e18cef1abe34345d4826f13f1361680e8de49ab73614c0a826b1ab519fe71b867f1a9d3356027804919a9395e2c0914299ef33dca664bf1800e11e45f84e51800e11e4a319803157d34ee1e58aac856734ec6a28ca30566354a09cc0d90272154a289c5270a25393632285889c93149c0849499145d39163c087c905125f8a09ac5850269390e32388169c7f2fcc06f89409c6f05f40bd8d409b0b60546c24a619102222c5304e3585ae36d20e6c7890d261a64bdf81cc9c6301e4039855e9c5b524ca3a4e2b804601d40a04e2590161122711d75721c5387661e93369a1334246a0816f1a0134260b681791a11386e2a185549ba33e4c1c88dd09c2716145494c758b8e5082389c7130e1a31d25e6cbcd036e06c47264e0f9ce206cc71b44739d4211cc75645ef8bde383c72881b91d5d383e0d781ad1c7d380e08690429bfb37f47018e451d6137d626a8df49c0b3d9c7ca8ed09c0706d40d88ea49bfb3c5476481ad1dd137e626d85569bef149c2aa4df58a4e512a6edc4c7099a376a6f6c5411e8d379e34a84f925a5016602c80048217042c1dd400d81ea00326e8c3971ec536860f58ebe9afb148ca954d33a22a3baa692c7ad2b1a172a68ec4c9099a3efa683c1071a0d134e2e584d30b35341e056962684b31b2412c4cfd88ba3dca16ec5670b950b2616482dd0e35000e02580028a3b040c28e4ce5855e088a29fc08b027d147629f851c8ec3107c3d0913d21790d7e6838e8506be3a2a361d1e3028e4b74a2b965288471064211455d8d861d8228ec4d50ab902b608380ad0a39334e0428e24808b1cf40224cd1832617fa658cfcd200a5f0a64dc1db1f412f0e3d28bc2993301cc6694bc38e9e2f0a645cdf72b5d31ce311880c8f471e8c64d4c63a5ca5d8a62dd481028a15dc7fb4c478346311a5c5c42f2b0a5c5a16cc2d917152f5e3ea8753051a3f5a5ccc4951fd20b5c5cc46eb8dd6124c8234299853208b49434bc38492106c1a183a7116d2e2e88884c29713106c3a7927694d31cbc191828d056d1a9e2f986271fd212543534a5d8eb6552252dc79f08325ccc630897894931064705429fae725a4212ac29f04a9288e95f8d3e8dd35984171425384a61ba476542f78522105417b49ad8ff61f324b5c1852745108e2118a2292cb158c3eb83450f324042478c6e5171242aa463c2352fcd20064a596208fcb1b5c607463d874e45e22c9c3a70fc9162632585891002164c1ff961f06a22dac5b78b5b0f3e272c0d1863d234a115c965939707c22f0c5eb86012f821c4c38b8b071d9630b2400c59316de16245ad879f171618f60d182ab14b916262c48b1f16de2d6c3cf859316d61064847897d12261d1431e83e52d32469406f873b16621c8c4008add052e181c9e9964706dd20065b597ad16611ece3ac8eca8c7b1e7c5b58419211e260441489791fc206ac31e8ac3065626b470b92472cfa117a31ec79f16d6106484789791fc225f4489874501be1cec183973f080618443128b3116161c8c4638fdd05162b749e996470c0e25922d7d7e11681162658f8af5068a2dbc5b587450b262d6c3cf8589035610646e596a9211e3d640ca8a5b2b9e25e44788fe118c20fb47298b4f0e06192431190d71682485c598847910020054286459396da2dac3908b6f0b1218f43d9835116b61e7c0d196bd2c62164c40b8add17862b0c4b584230b5e37c231eca69163e1ecc5b68b6f16b61e7c5b587450e425e9c31e87910c2229245a74a69963e5b240ca8b1f16da5b2c5b747b396da2bd462d8a690b261eca62ec7850f991ece3d98b0b0f262dbca9b8b6a98b7068c534ca6916d91c061d3870098af5abc8cd4c298e061dda4b2c93311e61e7c62b856318522594bf0972f1915259662d896518b9181e18387ab212e43b43038d8a985330a463383470f2a1bea62bcc5718c631cc647c7ab0eb6269639189a498e7315c63197e118e531862b18c608d7b12ac35e480d901a1fca61ec78118793206b819260983711e46074b89a41a411a2c9d6a72c622fb22c4c64b0b12)) (q (ReplayFast.packedGroup 6 0x15c02a80530f121a4c34a887f0712419451a8a3d147e291cb008dab1b8629d467d40dd81b207343c4800f01be0e1405b80dd031a09fc67440df816e03740c6820101b224c4674850104c2036498780b704021f040e692dd284e342406f40e181c209d41348d7081c336ac1338d8081bb04e40e680d9063e003c3c4870910fe0e2483280dd0fea341457e8af115ea185411440dd8402036405b8931039a21fc00790650f120e243e0852701c2037440893cc84531a4c34a8af715f22bf4a2d909515f503760e680d9001e04e405b82010f8221fc83287890712184400384790d262bdc64a822911ea1044325838b01b908a63448d491a82112c6a24201839a003c6aa8dc708b236b20e6c0d90d321a54a118285016e1f1c0c987c50f02043c0218d7f0d2a360c4ed40df8022001c34a86970af217a4549976f1bbe51cc24440d9801e02dc06c87c5294d0366203800f800e11e406c800f01be388c52540df816e003c498800f01be02dc0c68781299e1f2c7a091d881bf003c06c80b70082001c23c87811a0a037c525810f299e0b4449787cb0d023d1419f40df81b2341405b8041001e07343e28201201a3d1479d80df2fee08a206fc0df067d08a63c4838914c61022100c1cd0cda02da0e6c0d91a0a003c05b80410f02073479d820113761f2a100d4cf001d073606c80b7001e17f468287810086001c3498e64801f001c23c80d9001e292c09c80b709c2442c2a781cd0e1e390c06f8228801f02dc020813909c208f40c685ff0af21a5434b976f039a1f0416587c50402001c23c86930e121a647438f4b11d602140778cd5055e037cae08ca91ab6001c3498695287652a40fc800f0d390abe09c82b3039908f605b80410272138406c8d050bfe061c0b48f45201a07343e087c504021a5434b976f2216537428094730022001c23c86930d3250ec72180df1ec208f433c84890b0e31e467141cd816e138409c80d900821e0415787cb039a3342157c35b016d080606c80b704021f14a16420181b237aa0e6cd0529ee438a09cc66b016d03fe5aa8b7309022cda020c5eb0081036630883e5016e1e0406c8677008203fca6787cb0fd604e207fc0ff0fd602dc33b80410c220f9409cc5cd0d2604e406e800516d62dcc5bf865b12d2462209cc69302721a548738b7116d22d7c5bd865b0f3e1e3c48c413992f225fc41288270cb61dfa07fd43d01b3036434a8697016e0104bb787c70f8a327c00384790d26601c6c18c9316e1036633180b781fe04e405b80d9039a30f4a1a9336839b181409c40ff855e04e405b867f01b239ac00384790d261c2434a86050aa6138c0428261050624b4100850117a600444ec80ff076207346ee8de31c2633e2157c0b701b239ac3c482af070e51948328af4855f04e405b8e6b0c0a0f9406c86d5000e11e43c487090d2a154c27180851bb20804b0a8b6916d62bd406f87431d722db20e6c0d9299e19646964139a1c602dc06c87810f9a1c5c3c4870902720f842a994cf0a2609f414182e5055e02dc3c480d90aa60a0c1c28a148273073405b80d90f021f3473587170e122eac3f58553299e144c03b82e3081e11fc09d81391a4d11fe34a8e6b0f0202dc3e680d90daa18441f281cd0fd61c5ca6787091756144c171847f0aa64dbca5589d90272191c324854701ba2a8c4158aac88ff2db45618b6916d61cbc970874327c90e2e349869515ee2be49588afc839b02dc33f80d90f021f34735800708f21c5c3c486930e121a5462281cd070e51948328553299e144c130892d05c2140407f8ab515ee2bc44cf981b08fe22146f041cd816e03643c087cd0e2e1c243f58553299e144c14182e3016e073406c40ff8f120e246228bf1286502de05b818b0716387405b838b29ee525c34995ad1e2203fc3e194cf080f36646aa845b1b8d0e2e87180b7292e39ac349838b080e3c4424587c301ff35ac07080ff1421122e05b9807292e1e043e494cf1cd60e2c20382af0e121fc478887170f123982203c38b03160dfc72287eb23b21ba2157c007007a36f46958e37195e357c6c48d75099a0abc0268d928717149c71589412346037c159d2cf102d038678880070d260aca05bc00719ee038424584070f8602dc6a78ce317e235446a984cd07162f4cc038d8f194634f4662949504d203c4007438b800e353c26689d91a020ec482b8d4c816f101c3e1848b01c233dc6228e6b000e11e438a870914c21fd405b852f1cfa2b7c60340ff88b62a1a05bc48b1cd633dc070840717a627641d88ddb106604243848a610fea02dc3e18007007a11e43c087870d261a5434c961501fe0a0470492ed06ba508ca47882d10a2307c1c586591b7a116c6c8438b8d2a39fc5b440ff93b20ec46ed8c450e2e1e24349870907160b845d48bb5050a205c19e8c0701fe5a5c66d94e694c31f0c00384790e2a1c24530852f1c62311473e8c071a72452a530d61501be298264fc00708f21e043c3869305020df47044c1f800e378c67c939b1a2d2b7e40b85550ca6452a530c0b7188a1a4c34a869902122f4cbab8e352c2a4ccc4ec82ab0a020ec44198ddb176a301c530848916a61b6c5a84a61800e00f43498adf105a336c5308b750c2a35a2603cde90cb2379207fcb4d1b5203fa5dacc450d262d3c5b38b5b19b603fa203c48b1cd6101c6228e6c950f) (q (ReplayFast.packedGroup 6 0x2a8c9a5885510a221e4ade8e5d01e607f432c8f8703261f1c3608f8b1e9228b47c2853b1f1912b625689e103e23dfc612923f0c6a0e5402c8aac987b2bac57f956f15d130960f284ac93c307c44f08d572b7a4462603c0f701e6387caaa8e5c93c327ec61285c70f9a301c4f04c398a86199426d8b90984b301c0d58166983f13342648f831f0a11b4a984c0782423b9c0d78e5d0a86048477381af1cba00a40d59542980b05b40b98ec512363a22600ce191cb90c96146832518092ff63ae880e92cb025c089887710f2210c42d886910a20d9c4aa819702624d2c3d38964950b408c10790692a911b4e6128da485fb045c1cb8152850f01043d492ab20361f2c19c82872fd60bf436946bf8e9e092435f47579e3e57dc77590c106f517ae2f580048da71d5c3694a7b8a76562a063c27914f502b654280ad018d2fc61f597c512de259c4b988a7200a20a465b4a038226161c099419f882a067c6ff48ad87e6466c4568a02975714d447e978e974716c400242d185a23b3256fc04115bd2b9ea6a83a72f8e0cbc3b089811c5220a4b254ae58f5a24b2571c6510b112b6e561830715e92b662b086a695a71c7c3ce86d71be2427c7e34ad187d62e8a44ec725065622744898baa959f0cac55d4ab3868a0f9c20c8745074e2fec7148761119a5a2a379c7ad06a224b2378c74521d5053e21a87a10fa61e4c1a183f5074e2accadb922123121f7c3f086f10de642343b0897b1302053c45588b512b220a4984836b2fb63ffc135820d044615f499795de95670e9c1fa879329aa117c3788ff3119d2a5e1f4821e93475e347e7821e8af73f8441289a31bfd08be40892b6843f07dcb1f40a795a608bc0538ae507d6087c4b397c515c5087e56980a715ca0fac2138cb115cd029e5688ad3084e2b9c20c80a7045e1e8457191070e8a25ec4bc88ab116a3f848b88ab30af62b6c5f88a97043e2b3c1f38c6125864abc1d394d5190629b456c819502920c7c10e81f10c4619247f28e2d1ce9087e2138ae7043e2b74b9f830715b218448104bf18af62b6c569842715ce087c56e910712f23f848b88ab312f6241c45a926525762b64b9f8ace8af72b4c2138ae70832087c56e910712f23f848b88ab312fe209c4bd8ae3014e110c3d083470fae08bc3d68645152e080c0fb8d470c8225644de86610c2215ec2e68c33060e2b645ebc8051725109e325864315a62b4454b842715b6087c56e81510f52029c220820303ee29dc759421fa7e22b4c850822f043e2b42211d383084529ee9a18a7a97a71cbc3ef46fd8dfa2f5a5d5cc55043a496a290c7ab2ca9108e2118baa8a2b148428a86e8979b09ecb094bb59aee2ca25d5cbfd082630025d4c3eb146d2e9e0ca923297172bfc583d2bb162919760a8865c886f10dc7ec4adf8f5a1f341b8892c8deb1bd458a4a8b9f9a198e331976316111c4e08191b4800f001c3894a87800e5a92056c00701592a160038d068593001c164496b800e25aa152c007054929f60038c3894ef001cb6b4a75800e2c1a531c00718a5027e003809e94c3001ca054a4b800e5b4a17cc00705f1291e003928c947f001ca8f40a5800e0292160c007058128f600393a2858f001c16340ab800e02aa51dc007209928d600390a69467001c6814a11800e3a324ecc00720d9273e0038e269207001c48149bb800e273a4cfc00724890afe00382be8337001c0cd4969800e29da497c00719bd24b600393b69247001cbd74921800e5d4a3a6c0070e99246600396aa91d7001c9cf487f800e591a2eec0070bb920ce003923a8a73001c29c42fb800e0bea415c0072741201600391c68f1b001ca744789800e4d323c3c0072a811e06003950a8eff001ca454743800e4d122e1c0070b851c6e00393fa824b001c0924719800e4e4a38bc00726e11c5600393aa8b1f001c2c7470f800e4d6a384c0072319047e003811e8b6f001c2db46e9800e1c6a353c0070f19084630582108d3b11a42584699800e48b49cf84488d2f12ac87f4695971a1fe2349c7f921ce1e7c5af46898e421cb459b4681800e20146ac467fa21a582a33cc9212a990e2671e83888cc710d4a034211800e08422a9c4451bf9153e8be92ba8a8f001c0c591f72a7d144e85680a6896759245504491883a3fba245cfcd2f322c42244c419160110a684794070851120654c83f5155d11fe003835128164942225cdb91555101e849964887df43841d8c41915390e2e3a28751168d031e16a80c68103001c040438588222f321adc3ef174d0b9639e86a685c71d4c5c542d1adca57d2165c6731bd90ace1f596ca81731d2405c42558eb60952157c66b21dd094e341915c847b1d6c12942299cce1c62100c3511b1907360bd8a3a8273506454540e187d6248a06fc4d9150903762648d1081b3132425940cd8e5e28ca05cc41520dd02de05c88228023043c2708d4a801f2abc1f58a9c800f001c339800f1932001a007c00718a2001c3c0810d001e1f3c8d1818f2ac9003e0038781214a1f342488552800f001c01e87890d261a6405b800f01b2073410087c101ba01e4029804700aa015c03980750022342407082cb019a0e1497697f5055624c434085012fd2404c2988a7d1969033600780d9039a02dc10087c101ba015407080570596001c01e804700a60044684882d10a2037c03a80cc81bf) (ReplayFast.packedGroup 6 0x66206dc16d25f902360ec81db1cba3e040468f5f06260bcc053408d811a16942df8ec503b6076400f855f01b600cc12a80e309863e142d38a811f0d036e2af82eb00aa02342d285bf1d8a073c773811703b63e040ec8e5d003e06ac0e4857d0d6a3e1c0c890412a7a464c2bc8e1f1986211c429885f176e3dc43df9069076e036c1ae833b17f21a9c50b8e888d6b02342df8ec50b4e3e140e48e028afb02342df8ec509c23e1c2d384d51f09157e00f8257039e076cbde81db1f02007c12e9109084502360d581cf1dce157c0468f868abf16fc76281db1f02076472e801f032213840868e39011e3d7c18982f3144902362df8ec5022e01ec42e8851021a17340e488bb1d124bd49a58f892e9e147c85b401f983e0234042801f0392157a2b8c1c928a5007e2b885bf003e0e946d045718ae23e144e481ab003e0e942808ec502de3c2435a8ee70afa39740f68ebe8afb3b1407997071d8a045c0278261039216942d38f871e8a15e45498f830afa165c4278e89108626bc25192fa8ae3007c2b88f090b7e3b140b785271c3e00dc2808f850356147c7c181cf1dce045c61280f103b23972612c4c7009e09840e48a93127e15e443094c302aa3e1c2d28f448ae3149c70f85011f0a013c00f83a504c202240e481f102f203dc28f8f83098e2a4c44285791dce4cdcba78f4500823dfa00fc01f011a07249be8f7105020a2400f8c071dda3e0c2b88f8b010a02340448d131ebe0724298855f0a02307c7c2846923fe539260fc0850392410a603c1c918f915c67c581c9099e31f47c1401f9ee2272478482811e9200ec042808d0112344c7af804d05123e2c70f801f0ae207940f68ee71cba301c26884cf09963e1c7c195a31f09301e07b8261010a02340e48823110a210c28090b90a62155a2b8cf0902da084e0f58ec4803f27247848e1f05023d2401d8085011a02246898f5f041a0a2413081ab1f02007c72e821303d23b12109c1ab04c2021404680891a260a241408f491ebe083401d89c91e12387c7c0801f1cba03dc7c5816d04263e1c8d0886105fa0ab60f18ee6842705b40a48f811c3e03dc1448f8b010a02340448d131ebe0a0413081c9055a084c2bc8bcb00823342156cf49007601340e485711f06133c49f882d10c2220417e95bf1dce53dc1564a2d83d2397200fc0f71ebe01347c5809305e65074423888f275209341cb86b9202a3b1400f8f87143b05ecb7b49c9839250c2337c54317211796a298f888b7f0754184c20303930c2476281c902d216fc7c381771d12046431881628b7f07241848ec50cde3c240bc81731ee23a2408c85bf039219bc78483091d8a05cc744811902d2058a2dfc5e50b6716fc2d9877e8d6b01fc78441c9839219ac7c341c986123b140e4863b1d1116de2718ff88b1f025c72e41c98cca3e242c792f51dce072418481211d8907263328f890b060c2476286571e12301c60f81c92fae21ea2c7c3091d8a195c42888790ce63c2460381c993c207f2090c1210392493a184c6730cca0c22237c38113910d9629894ea86133c2433583091f0e3e0c318846e86133c240b689e11f12195c3358f870b0213341848e5d01e607f443d890d22850c263358f871e12195cade85431dce0d9405f8e1f0b4a169ca498f8512c213543ad83092a361c5ca6f457d8af2165c9a58e8888df136c7c486590afa387c291807f1dce15ac7c284c90b4e02fc2bc922308de183a2bec36500fe3b9a1b2cf8902f6278432c80f703fa21e41b28f8310a221dc42d92f51d1218ec76281172a2e530c2d28f850ad714ec90644ad9f1219644f08aa686cb13342c094ee80ff27841b2831d26da3b1403f8a9903ca15f203fc07f2b7a3974079831d26da3b142708657095a064c4f086b503ca3e0421685b70bfe0ecc3df87c70af2066c353858f1f163a24109856b1f06133c7b7931f04de2a147a446b5863a1384256819313c2262c35a8e1f013a58540849547249a023c5178aa905023bb235ac9e11f1201fcade8e5d01e60c749b68ec506ca12b404986b5108a5484661853105d6287441e885302623a24a7b90b3033638945e54a1d8cae558c42bc5010aa91ad689988512a1204c47c188571d1101fe18e807f13c219ac553407f863a0d9425689e10c6e2bd42c485a50d6a3a246598ec500fe16cc2df8f81085a1a9a35ac93910ae1f1c35a8eed16cd0c7618e8a1d1d8a3e247c3865902f60d9425689e103ca078c72e80f303fa21e442881311d1253dc5e5431d943a3b147c48f870cb205ec1b284ad13c2262cade8e5d01e607f443c887d226621440988e89031653dc49c8f4923423e2c51781091c3e0ab418e4a1d895a077c040436586ba0d942be8ec526da12b42be8ec520963a247c489e11f0e160c7d28a5703be2a8a2becf81095a412c7448f8913c2044c2be8955298e16941cb8cd330663d7c68981931f0e287432c91471f0a3e0ca0f90388afb3a242568f8910ba21449a585790b063e1c0c984e10cd617fc0208bca86cb12b41ae904b1d123e244f0807f1d8a07941b2885d10a24d2c2bc85831f0e13843358193154e17fc30a80410fe62aba1b2c9e106ba12b403f8ec50822412c74483a51f12366c6cb8955298e1e9c516857d0b065d847c388cf0326117c3608364945b12b44f0904b1d1201fc762983312aa16940f281731f12)))) (q (q (ReplayFast.packedGroup 6 0x1694020815503b63dd203ec02f003227840e48f89154e184c30a8a9f236e2aba017c019005e03dc079807c805f007c7c384e1003e3e1c0178195031a023410585971f0616447c4807f1cba025c00c81c90442302c7628bbd14d614c4437883f1fee5424a258e1e8443007c7c3807f1cba025c00c8c0513c216942dc93211d89082e7c4801f1f0e278400c81c909c217fc02087f30589023600f8f87005e278400c808c83b7082c42e408d8b2a2a8a03fc01f1f0e0724877402f9d12045499a884f10d200640178095012e01f66008e1e805f27840cc401f93c204bc0ed8e89003e3b9c08a802f1f1219642c19060805f278400c81c9154e007c77381db025e278403e8c0718723054017807e80fb007c77381db1d12045404685cd00323e0cba784cd121616949f6807d1d8a024404b85a71cba039c7c2408d811a07c47bf41db83b600ce0198ee683b700640e484ad032a02340f881c903b6084c70f809500fe3dfc2bc91e284275294a2980290a7d076e00c89e1011a07c47bf818b0702084ca5281db005215e40a0421385be4152105d13310d6082a097c0f7025e387a105c0f70da504be00c80f31cba026c6d8408d825e023400f81db9dce006403f8e190b1d04be04689e1003207242bc81db025e173c55341db8b9a301cba7412f811a17344f08019039235b45538aa512361f44692865909b21792046c9e10032072470f80f7003e3b9c04a8aa70cb23e2403f85cf005e246cbec8ec480ff00640e489e1154e19647c485cd154601fc552898f0f5a46542b380810a8e167c2e5851f0a7612f203fc01913c22a8c0e48ee700fa3a2448d8ec50b4e3e1429d8d3080fb278408a956b266900be2e681c90af25d3c2e785d70a3e54ac61c84db1f0a397424b8467005e14c42aa402f909a4bea00fc5cd0c0a0c7200cc02f1cba0ab40178e5d02060234784801f1c3e03dc01b812f10d644cc00c8f8700fe3b140b6804b0356072408b8095136a065c28089dd1f0a1324a618861127e07b42a1959d17963e049fe84db08263e2c7c18bb900fa09a47448f4904ee3d7a00fc02f1cba007c2d280191f0e01fc76285a71f0a405c7c1812f111607244ee85272aa214047c484670b0212fa00fc02f1cba546c00f886511de00647c3808d1e1201fc762816d180e149c7c18f89099a19642f0401f805e397407e80191f0e01fc762808d1e12007c0d581db044201ec4aa91151f023c3c1cb81111d123b9c7af94f9206e3e7c69194de825f00647c3807f1d8a00bc72e808d1e1206ac42e821301fa082c123807b12aa44540888e891dce4ccc8259037025e40aca6f424790ba076c7c0807f1d8a08841cb8f5f042600647c3802f1cba07242d38f850a96524c18583110e1e2772110c08d1e1201fc762802f1cba06ac06d82ac8427084c105c08d0415084e0468f091c3e03dc42e887900fe3b140b6802f1cba007c0d581fd03c607b47738f811796036c04a84132fc6368c19d886c803302340178e5d003e00640c9820b9d7e076e01781ed1cb9038e9c2911480ff28b4017c02f1dce023478480338c0a01fa017c02f0d6a3b1408b808d1e1205b40ca85bf0afa038c175809701e6012400f81ab0392082c436886f10be212488a80db01a616940198f7103160e041ba837f1e9200ec1238f5f2b960974109844324124d542c885fe806714c42d2808d003e0e941c98f7f1ebe0e0c12b8f4900664d6426284a3098500be0ed80e3011a3c2435a8ec50afa0bac079801f23f63dc4535808d1e1205b400f81ab10da21bc435885f10f2445412a81fd1ebe095c9a1802f1e92585c9ac85d51f0d076e071808d1e1216fc35a8ec50afa0bac00f81ab03b6202c8fd8f71041621b442f82551ebe095c10b87cd0b221a9a105c6b505ad076e0468f090b7e1ad47628195022e05b4208857d01c60bac04b80f30092007c0d590d714d62ef4990886d10de1d5442f888301b6076c3d38f7104aa0e9c1d58f5f04ae4d0c1058f49044200ec9ac896322b620742518c11114a13ac2b2847b08d51ad60f585be8ca30de435345bf811a15f40ca80c903de038c7c082f31ebe0bac00f94210ca2095cbde84228afb038c04b81ab1d1204542be8ec50b7e213c434819703d65c8a2dfc08d1e123a240b9965906ba15f476281eb011a007c49d8ebe8afb3a2408a808d1e1205cc01c819501c6025c0798049019206ac6cb814903de10442be887710f221f4421885b10d22144069911501b6065c3aa87a712ca0d1c1238291199a22da2bece89022a02347848173012e03cc0d581fd0676157e4368198848f16942988243048e24fc40f84c50946119c261c4bb1f090cee0468f091d1205cc0d581c910a6217c99a9659222a036c2bc85cf06ba0e9c2d28f871ee2064cc1985fe85af29ac76240e3811a3c24665884501c63b144358a6a84ef0e0c13b82ab05ae52e470f421383563e1ca618f85283e2582071c1eb01c6023475f8c750232285cb6a85c10d4d038e071808d1e12332c42388531d1205ccb2c835d03d6286c75f40e3811a3c24665884510d6025c0d580e30192029c1898f5f011a3c24665884510d6211c44180970356084c7b881db06fe0d741c08f751e924bbc0f58ec5022e0fa40cb42139ebe03240538313011a3c24665884710be06ac10982558726036a0edc18b003e0eda071ce89022a) (q (ReplayFast.packedGroup 6 0x12440a889db0af207d40f984ab1b721b7436f8235a24613ea060c23509ba03044d34235934e030427b89aa8183278c0df89f3217e25e4412936113423f844be89130e8a1c8403980211ade0fac66b8ad1132243cc4e989bf05161cdc93c82351fd61b5406096790ecd13de4f181bf13e642fc4bc882526c226844be89130e8a1c84b33847d0ed513760d189aa89b301d403981fe837f18d43258643138e01d4039820913961ebc4ed805700a2014c4c581f70c8e26e42558eb51caa3cd40df88091e45134e011802100a2014c02089990a2656640d48e6f13150106039807705d60c9c02044c38ea235ba143c7a9102213dc25f880f0bd6001402c82871efd12fe3d488110f9912b63d488110f91049e093911d03510c2e067830a892f0c8c564447d864e029a235c4ef08d511ee19383c12cea1a82235c73d0dd10f063d2832712ea1afc83e86f910010ea69f9892719410dbe3d492a7000a1f3a19dc0170e350c9600b8708853f0a7ca6c4311994e0c4218ec0c52e8e2e4a188cb27061f0fd41f58aea86175c544a883098e8e465a16bc751019e2eaa168c8c512fa4bfa162c7450e4a385215ec425184d0ab654e95d7153109de2228f1484b73ca47a78eee84af3c0472d81af1dc9085e2b384d28423159c311860f0e22435c32085670f5a25a42f48a5314ae480c48d811f0b9637bc36284bd042e3b2a09cc13904ae01fc5ad8211163e105c12d8af516161e9c95d88b318c231cc5a7425b842204e4ae98c4d1586095c03f8b1f082e16245ad8b0b02a20d1c3d39171118643e445a890713020e741d282d104b62dbc85f8b6a84b71ea41ca85cd00b216ac17a8ad88423084413b8af4842304e4108918516de2c2c95b825b158509de09c92cb07fe18143f9421184ae162409c8add04ee4b2c4948211089109de09c92b715860c8c1468b0b15ea0d0c1d38bc3115a2da45b387ab0dca1ccc8ce425d8672006212dd5eb16d5095e09c9151200508861d295d6827339344088b6f0442272c5538b6b084a1d1412b8b5b2fa225ec45a825b163e2c2c95d8af502722da43d58247847e20ca09cc25b163e04e4150881116de2a9c12b8b5b16d61d1421297d112fa23f448982470442469459885af2dd221fc561873324de2d9a09ccaa710222dbc5b58745084a095c5ad97d112f622d409c8af525762c2a09ccb6b044246945988723154e20445b78745084a095c5ad97d112fa244c56e96210daa5c545a0825b163e04e486589cb04ba1eac3ac8ecb2a921c2441989cf064a0af449185771e5e2b0a12ecb6b044246945988723154e20445b78745084a095c5ad97d112fa244cb1086d50f3e2da4a54868d24f21bf4561425b954e20445b78b6b0e8a109412b8b5b2fa225f448988a712f21e7c11091a516621c8c70b8ac30e764f8c5a78c6115ea096c56e97152c4202e45a086d5048249e43d994a884b720445b7825716b61e7c5538b6b0e8a1094be88979044246945988e1715861cec9f18b4f18c22bd44be88fd1226091c14b86072dd22ffc1b74257844246945988aa710222dbc2128b6b15ca04e470b8ac30e764f8c5a78257161642fc4be915704b62b7414b860717fe2da45698b6684b742fc4be89132e2a19045a0425782722dac4088b6f154e2bd45598b0a82732dac11091a516621c8c553881116de10944e58b1f002e0d641ab8af5161657ac3d090bf158625f44bd873b18b223f448988b522da04e4b74909716822da4b2486bb133904e65b78b0b217e25ec45a897d122657ac561829b15ba1124b8a89ff168204e45b442219c9a1fac553881116d62dbc212978d12fa25e447e891304422d6c3cf824704ae3f945a7825b163e1bc46308ada84b7095c3f5881116d62dbc553842504425e344be88fd12262d6c12386550e8a1fa41f289cb080208144cf8ac31bce096a12bc7eb10222dac5b78aa7084a0884bc6897d11fa244c5ad82470caa25e47f087450fd20f940ca8257163e1004543899f15861d6412dc0a7115e52a4146889c84af4b0c92396f0848f2dac38884f909e62d0459887232c922674bf086d5094255245b44221af1a25e47f0897b116a25f448988fd0e8a0f944e5856f0c821eb45728b4104162bd4110871109e62cc458587232c9226744d287a122da1aec5b4422186820f94307960d032a305c58f420b9b1650ac1e041db87fe4b8a0e4c7b1024906662f4800481972044065412f9f461f7a065c73b2532180c3f7407f8b122a9a006c1bf001901f608c85b302c5010619e801880670104806402f809a474a00fc30f041e47f200cc01f1e120064184401f8066007c7c384e1005e15c403e402f805e15e400f8f870032072470f80cb031a246c762812f00fe17fa097c01f09c23e1a065ce1f003e3e1c1058ec50196138400f8f87005e15e40e4807f19a1032e1058ec51d1204540cc8f831c3e025401b812f005e006460289e11ee2036ca92847d0abe012c08a885310be20c406583a902a5036e41e81db10be036a105c01f1f0e006452141999c3e00bc2bc801f1f0e072426e819929e63b120ccc117003e3e1c26e807d025e00bc2bc8019180a27840e4807f1e8a334450f8f711d1206640a982551ebe076ca9285011e1a125c4fa825a83b720f442983a70195066608b809510ba21ac0cc408d812a4c8203fc117003e3e1c00c8c0513c2) (ReplayFast.packedGroup 6 0x2a9c0708a95024e2abc556832b0e8e07742c686170f1e2a7c2bf8aa8850f204c15640e1824e2abc07082871b4e2aa48c48973105225bc489872706a20ff4b4b80a7245a104454d8aad07520c9ca918aab08be58bc36a83a506de2a82143c127155e2a641568aad26c225b445a88ab12de244c390881304061e4c07082ab130a262454d863d06860e9c98480a706d61d7421d8287154606643238aa12c5e0e7c18f8beb210e60cc337439f82ee5924b17826f09a20cbc56a89f925721e9c1cf4287855a049c4098a99155e2ab49b08971104e2a9c30a858f0b9e0a1a2c7c65b154d0386070858f014d023e04787168b1f0ab448c84ad90264b3a070ca9d0c6a2a9c5568415024e2abc39080e12f0e2fdc30b861515522a6454f8feb15450ab632382ac88830c9c00c42ad855a184422087a9095a15a455681990f9a151c2ce42ad88820ab425686d51542049c55786350afe2aa4917896f12263f54556457f8c4213cc2becc330ab50ab654f82ad050d15de2b391950a8e295a156caa10f5212b436a8441024e2abc15685cd0f9a18d42b48aa70a8e185c4ae859f155611e43728c2315510ab655084ad024e2abc156872d0daa185c48e8aac895b0a1c3d485a50f9200145564441855a2ab43218aa51546049c69a42ad8c6a2a9a093caad0c6a049c55342878c862a92093c811050e2e8c093958d014e0e941938019067208bc49582ac850f20443d486570d4e0d0414387070eba1fc405383e500b20c9c25f8019074a0ce4314822f15390a1e408828708821cec54a832b1ad60062220c7a90d4e204440787f107920dc422080cb0809049e54d8a29153a2e8c25686d5024e1cec54a832b22e25ce43b64127902218043f740098012049a18ec0090639082e004820a802300240084573801226b22b8c009214915960048b9c85cb0024172455f8012288a2adc009191915160048c4288af002422b453f80125b82296c0091765144e00487fa818b0024062433380120cca27dc0091bdd08a6004822889ef002451a44f58012336226ec009130d13660048ce889a7002454440438012010a23fc009145d0f5e0048cdc8403002410043b78012362a19fc0091af50a8e00482a2867b00246b3430580121512173c0091a7d091e0048d36847f002486c4211801215ca104c0091a5d0816004894483ff002410241bf8012347a0cdc0091a3102b60048d14811f002427a40798012416a01ac009006901de004808e80eb002411f407380121ea4123405789e61ba2028c19b070d011e3a28c6e80831c7cbc44025842237ea011c55b0ff1008621890c6801300240398075041207fa004c04713d6002402892ab13c601444d380090082011c4f5807500e6015c03b80790042204440a89f3139642fc3a2897b130222d4414802328b20e9c05680252156276c4ff8999037e0c7ca6a968d07ce262c21c89aa837f011c4f580510e76002403c9453253902b639d807300ee0154221833d2145015614b82e105ce0c14056402380120154028804713d601d401182bb2e7e050202ac051134e011c4f5807500ae015403b83b71256574c3dc89f30f86278c93c86d1217e274c4ed897d0e3e1b5c7be89132c9226649fc89b911d626c2028c9a700a227cc4c889e3018342fc029c32b0e4a1d145224051808e27ac3d4881109a6278a010c04713d601cc03c87f50fe61ce45044009804203044d581ab07ca0104208804713d601d4039805500460144029807700f2269c1a3833f1322100ca2c813f076e0e9c00483d713e6110c0df87a1052e25ec4bc88b51fc24abc1df92c30dfe1c0c14a857f063e5bcc4dc9321207e1ddc4ed43d780821ebc21f89db13be029a19fc9a7004203044d5804122e2231487c88a7130206fc3d7843f13b62e2405341bf934e27cc85f89e28183010402389eb00ea01cc03b8079087a10041ff89f3134e2644a2c95eb13c500860208023004240a44c580c100e601e403a807728b2014402989a7076e0e9c2f740c19316010402389eb07fe111402389eb00a601444088e6e8083010403a80730c0a44940288053067d010602389eb018226ac03a807300a2014c03b807913c606fc64c8041102227cc20c978d12fa25e44898fe10de2264418394592586065419fc91f2dba262a020c04713d601043f741bf808e27ac4f180c11356015c02a807700f22054532880d0fde274c18387071462269c9f5852d1d96029c60c89da808301045188998818303044c5807500e606fc104c637041106fe060898b03465b72060c05100a606ac26c891f13c6011c4f580c1080218149ae40c180e606ac03a81ff00a2014c03b833e808f01d40398023004201440298077037e27cc4f180c1131607fc212978d12f220949b089a1008e247c0d4922d067f264419f832b1409011e0df80c1088a278c0df89f30182262c212978d12f220949b089a112fa244c039807503fe1d14390805700aa0144029807700f20d4423f83cd07ae182c02386a706f60fdc4c889a727a62b943d589c713b61bbc32e447f93c606fc4f980c113161094bc68979104a4d844d0807300ea07fc028805300ee58c44c8833f065638ea023c1bf0fb2205c32b89e313e603044c584252f1a25e4412936113420d444bf88730e8a260c03a8047004606541e6860b0c6618c4353847f1372271c4d387ab0282))) (q (ReplayFast.packedGroup 6 0x1a341b787d50daa1b5c5ae91e721120c2485f8b2f12f2454c2468b4d0a362b0493c822d15e65d842b08625067e3fda2bbc7390e8a1d6c27986250dd20a8c14582a1032a2c744af8b088a37244c378430992261d148758ac10e760a5c184875b10fe2cfc3d589a486132b0439d89130e4623f447982eb06de06ac3a28b5f2f122d743248b3f09d20c2400a8d7886df1fdc28d856d12fa244c1b78b2f0e465a4405385770af50dbe28d856d12fa244c007836f163a1bc45608b0915665744579436f8a36162c1b78ac08b17146c2c68b2f0e7215b44c08829001e2c2421a858b27dd16362b6897d12261d14398458b87ca087a066c4310199146e5b1851b165e1c8400787450fee195c212978d12fa25e432a8913104a4ebc9b08b4d15e6435c9e4819516ba1de43c78b1d24421a64560457b96ca1d14007869312fe209c4be891303ee43ac560873b2202184418387f515e60f945368b088aef15dc1508b650ada25f448986570e8a19545338de7165e1cec3988ac08aef2d94584856d12f23f840078b1d068e2acc47c8af30c0e2b022b6c7450d29146e00789c1138a2a2c288c6170e461d1448b894712ce196c32f876b0eca47cc268817b01f6143e13992b889e318f458a44dd922659b2261c4a12a9112ce3a9842116c22b2457d8b7318ae5f42240c56d06b21a9a1f6c745156a535455b43e18f421c021e3c79d2ed50cee5758b1d06762c6a1d8c64b001d0ea6737800e873f0cac12e436f880246921a1c3c72f290c5e338912e83c3111c0f08f2885c70b8c57840af922623cc391850f0ed602bc18f929c85c7256c58d42d18876091a052c10301490a66390829912925a4214cc3eb0af5077620b8a9682b320446e6408f82da44d40ac4055830e1362007c055155e049c558800f12ce3f34bcc8a9a80ab015405381dd1532049c558808f153a0d141f382e28253112462f408f824e2ac402a80a70ea65e6c3ff897d12260dbc54a8401234a2ab4bd68a9e80ab023c54a8055153a077454c8127156210641f690f913025e34556408f955a049c5588745011e0a5c02a81dd153204a41d887ff12f622d454d844522ee5f6a094c12715621d1402a8a9d03ba2a6418f83b107ce0b443ff891312f25c147f08a9f1ca623ac37c962f1541023e02a87410eb62aac3af8aa1155a049c558879d0ff225e47f0897b116a25f448988fd03ba2a6454e8345153610ac1f38e532fb6573c38196490d7614ca02ac39f06de2a5439d840100aa29cc04787110ebe04a46fb929c825329cc39d82f90c0a317a047c36f152a100454d81dd15320d0c1d3812715625e7402a8aad217e25ec45a8f4d048225f44898745203629cc39d82a121360c5c18f9705153e146c26e91e707c229d40948299011d0c5e39d929d1be60c5a02acaa9155a077454c879706de2a542008a9b074e049c558979d06861cec38f90bf12fa25ec8ab88b50fea3d3412083a900aa087435286d50dae2aac225c75b1d950ea61b78a951536077454c8343074e049c558979d217e25ec45a8f4d048225f4489871f0e8a0a84b4d87852bfe5e24555439f84562a541b7c1dd1532049c5588b87155908ae39d858a83bb077454a8403024e2ac455687450456029c1938a9b217e25f44899705234a2a7a115c12715622ab454d90bf12fa23cc8ab81dd152a0a5c183861108061cecb9f862510fe2a8c5ff8a9f15422aa4274851083bb0aac0938ab103ba2a7c556874506565c144a38fcd217e2a6a0eeca950e7218945568127156249241628a9c801f049c55881dd153e1cb48b28aa30aee003c54a83f7127a4624308861715522a9c2f98633242e18c4556920d065642ac616400f824e2ac40ee8a9f0e5a1f641158a9d0762003c9dc91890fbe185c55487710eea2a9c93c8f590c661b545568947096508ae0ee8a9f22ca2a8c6d383511552296455386330ad22a84353822b0f562aaa115d22d0822369c55483fd2c620ea436b8aac83bb049c55887d906de2a9c1cf81dd15521e3c8c4922107ca12040078a950e7a0a6c1158aa109de267c8298aad014e297c555422b86a258c455487270f1e18440938ab108962a8c9eb821d045618c486581a5154a080401a879f21321e0c4be897b22ae241c35484790b0213c4250907488970d44554844b043a08c426189691549130e39e8127156242644be91570d5211e439f80bd0ad2166c2f885f500ed112e14d902b106a3ff4a088107050a01e42f891ec87530d440938ab1216236e44be8aa522ae25a4af9821d27ad07761b78aa7024e2ac41d48a9507ee2f4c9798aa30a9a454c8de81dd15421b542258aa487530ea46d3857687532a742618a95075215de54c93611559130e1b78aa7024e2ac4261854d15410ea654e8feb15462b44556439f8fb224f4917839f152a2aa47f58da71546003c94f439f8fb22a64240926c86df2ab432b812715625dfc9b08aa31532435c2b4819505662a7400b88330f762aa43c79221152a25a434c865486d71eb42bb898e804f435c0d3802700110ab647580a6824f03840938aaf07ee12040078a951b4e48b421d8aa9014e1c9c5569769055a049c0708481155e0fdc54a800f245a2ab44098aa72c621a04bbf856915450a1e1a383be81c3191c07041dd8f1e489c55440e1850e2a9c0938aaf01c22a8c3218aa509522ab2070caa1050e) (q (ReplayFast.packedGroup 6 0x9cc07a80af06265f845878053064e02c400a883d02a2544c1d681f302fd0c4e36a8b5f0dae0fbc029831316b908b625f822d0ad220cc19f8af2897f17cc84c897d1226437436a87c90f9e199c3848b9303160dd44024477991e029a10bc64512d21eb45c9891b042e0dfc50b93c288eb5c5405344078e46101c8b244658c6a215a209c053157d0ebe32180ca86ff480c36282dc865b15bc2e5864501010a5614a80871776215a043c29510ae19ac42b85010c6a20543f987330e761c1c05784e90e8e1c8c196805306562ddc1d786d509c61da42ac894b010e238c3d5906b254a1f345ac8aff06fe31021d7d1590f922d943cd87ab16fa1b5c35e432d8e8e2b34060897d11fa244c299966909421b54aa483da815f1404057843f16950a5628081f98cca1552057c41316921c8c3a2805301822af44be897b0e76244c45a96910eca029c36a81f9168a1d6c84b8ecb160a139c12097db15de0c1c2018611015d07e6391874508262d24060897d12261d9436a876b063e5a4405388f300a62af439d978916861abc23c846508022c6420c84131692014c55e80c112fa23cc39189132d22029c3a2876b063e1d9436a873b2f122d0c357847908ca100458c83e524f22bbc36e832f065a260441489791fc226dc4d98e530e060a542848d790162184441e8bbb10622d041d781f908c1119639d87f5253a184428544138a02104c21fc6350aa9104e21f872316965d8c4be897922ae3f844129165167a104c3918b4b0f3e011c5a0861718c6116c44f443f936e26cc59f86310c8619145a08b4b001e14447e692a31609109e31a8b4a87df0fbc9b04413a6c22bbc0298abd0ad2186c3fb8b05083e17cc2ce9217027a11e42098b191752335c95680a7168606543758737198e18dc2b283330e22111465544139b4e20cc5a187ab0f1e4f3c5a243ef92ce3f3406043098c8a003a10fd0bf0e8a1fdc065879f2132423431583ee818342fc3a280c1001e109491297d11612190458240c18e8a1fe43228b8c80a7104c10f80c1001e014c213421f8e8a43ac10f89471f9a0c22110c4130441109e84c862a8827087c3a2866312fa244c875439b8f3e011a15bc44908e9087e3fb832b056e1b542098645001e109421386d721622604414843f08ee1e743d6839b03ee087c23283e507e60e943e787cb0b9a17a4481924105761844ac48af688ef2d241cc83a508ca18e4874443f8c8a003c21284272162260441482b70daa0cac3fb87d907ee117c1d28398884f19140078413056e1b5421f92a708ee109c1fb848d0c722da2246c425134511de15b86d5087e4a9c322800f084a0cac3a2839b2f1a25f44c0891310525c1410f90f5166910fe23b8413087e2c6223bc2b70daa104c322800f084a1d146b783e9051e4c5c213821f073510fe2098b052bd61bcc577442796924a9c5bd44138c8a003c0299224873b0cac392962e87371bb409c43998f5a5fe215bc72506561d9c4a38fcd217e0adc912800f0c8a426458442b78e4a0cac3b389471f9a42fc15b84250fb50ade392832b0ece29e44a3425d82722db2110c637001d082e2c1934a82b3195c0d5841703ee080c78a88091e3d032e5b080cb07322c745b183eb056e082c58440cb87322d9458e87a9102218d45ad8b61000a1f341d282210eba05640078b092076032c5604221814e0c9c110825c873308b45b04313958249e4579422d8e8a2c74189822d08522d8c56083f116110c4e3a28b1d15e60f841a2841907ce2b9c584422f88320a3c1f49314844324ac5798005045e12fc1108b1c856f1c844a3896726c24ee4568918915e62d345ae82b7158249e47f586d5165e185cb248312856f259c8c48b5d15a22d3439093b9128e225c195828f056e08747f48b2f0c2e5d94189cb5b0c662cfa105c413068e2d8c5b288b1200a3f74b2690f322e2109c04c828b0dfe1d743d48313041625cc1cc882916be117c23087a5063e0e6c1ce8241035a0c5421f80e084171c849b093b915a22bcc3088b4d0ad2082c384431395822d8c3908005074a0e9c579839510262d6c23b93b915a2462430b831288ef0e9400287a90f9e1b545608413068e2d8c390896f0732244c5af96491bae2cfc4758b2e873325bc48987a916c61c840028399074a4f1c3e7439992e620a44b7891316c61c84230839904824f1cb214399aab60e6223ac00f04063b0a214c477245a104423a897d08510806865820088eb244c23b922d091a10e41b78b5b2c522d8c86e8da716ba58c436a86d716be1d6c3d595ed0d9a20cc3c484750a37069c01a448d88ee58c491687f717e911de1168b630e422c7423b83eb158212345ad8b0919ae2fec5ae894724f218cc36a9649167d123658e822d16c611dc560874516122e347068cd72ef20c4e5978b5d1fd62d32116cb1d0e8a12345ad8309062625e45848913045a3f840539171064e2b04b8283070c4a2cba246d629058a2b021f0caf316120c244be833f16c608b405389130e8a0c9c1f094d52e0a2b041f28b2f0e764fba19fc309225225e2189c97d061342fc584422d845a15dc1848b2e845b244c584822d06261bc4560431392662d7c47f824112264fe459788fd06de1d144758b3f2c921db434986f90dee1c7c18f89790a6a2d747f080c90626104421c8b1d21e6394c1f2905d15e508b65848b5f0f3a) (ReplayFast.packedGroup 6 0xb9c03b8d9d1b82098413f8d5d00be36ec13cc4d10cf205a20e6cdbb1a86016c347868d0bc2073448481ab11ca12c412ecedf1b6d08960d7800e80db1a140b7405f80761a34345805f00da228c476417789b6043c01f40b5910244cc3458d7d2a5632b428080b482eb133403e416f8d221a2c1b1822482d31a34345827509a21b8a03ec68f0d161614243406d8b7a36dc027805b00be132caa5406b81f6361c13c84d880bf1a3c34685a50b7a36dc26584b080b7016c6a1816d1a1605cc676811902f236740bd8dbb00da05a4347868d0d16508403e91b10b4a15e42cb8db72a6a36ca02dc06d00d61a3c345805b0242342c0b5816f19da3674aed82e10af22224465830a80b7016c6ce817d02ea05bc6dd8ced1426342a02dcd2900be016c348868f04ba33b40bb816b022a36ec685833f126a206404b8095199e1e34656433f8f8e3704036806b06671a3434586e284bb01b4347868d04ba239c1998d0b2842509c2d283750962170c6db433382e236ec189c7c51b890976036806b0d1e1a2c440888b04ba509c8f18d0b0af20c2e0b884871b76165c6d9425d8d221a2c1ae838104b90b86348868b2e8e24e41ae825d844a3572118c16b0072012c2649478833f00c4a59412f8f0a0de440240af815e190c09640af825a02bc5b58139025e102c0cf8231014d067e096825d015e2c7c58587a900fe105c097813908162dac002812708f657a45b488c716cd04be09c80af025e2f44561807f16b616240968b1f16d6080c1958417033e3e847b988031f8a28fc92e8b0a833f0cac404839f00320c0c3ab412f825e191c096412f96d601fc00a8b4116622dac3a3812d015e2c7c12e8b951232029c5f880cf064e1dd40cf412d815e2c7c5b5825d16de04b4585842b172a38a2096cb0b16d62dbc3a28127015e2c7c12e87212f8e0fc44be8ac3122604b45b393c724f104b65b58b6f015e2c7cbe38979104a25ec4be87a1068e06543a2825d0fa61a2c3c79189245e25641de86110ac25e4448a4127815e2c7c09380a715ea0d1412e879302722fbc5b58721082a04ba093c12d15862dac093823192322cc43238014824f097457a8793015e04e45f78b1f024e2dba096c0af163e2bd412e879302722fbc5b58721051e04b400790f7161504b611880af163e097457a879302722fbc093d783161502be12e8b0b015e2b0c170812d16b601fc0938af50a9e0fe2093cb0b025a01fc17080af158609745b587210272049c5b787a9000a20cc5f6893d065610744b78973122620a422f83a50f9e1b54b1082d1014d04b612e812d169e1e441708b0b16d6191400789c32d8504b63d682e1015e2b0c12e856710662bd4096948d08f2283c5b384951662190442b412d84ba02bc17087ad0ace20cc57a8139178e25a41a08b0b16d61c84096859285c302bc5618b6b02721844170801516620c2c3d683130ace25a42f48a570902480c4198341025a474424a8af5178e1f3c1b68b6686270c2c3d68b6b015e2c2c09c825d169e1e44322856f0c86003c4198b6f178e1e8421a96b486172dac1708015166218442c4830b218233d47fb430b96d60b845a0874704ba0c4c5a78791024e2dbc5b580050f522c2c03f8b5b02a202bc561813904ba2fb4195841d215e0c2c4c986d5081e0e949da8832862716245b582e1002a2cc401381270e121ea45b7430b9d92432476042e1824e191c5b74127815e2b0c0298b6a815f2dac12e812716de0b8491680ae85c3049c5b78b6b04ba02bc0938b6f16d61d1458587a1082242344bc882512fa244c12e87211b4e2d9c91782e106165e245b4430bac620d4412e87ab0eb657b43c484f70e1255c2170ce4d0891049e5858b6b04ba1ea409384110876029cbae8af52c620b5e3058832824f2c2c9168af5074e09749168af50f260a6c5858b6b0c7a0fd49b080a712da25cc3ae88ab116a20a45719309024e087495d841d16b6117c326831f002a4a6c18a8b311c3239d438c42b5843a29a2118c64b16dd08b63a88534842f0ccc14b873d20660b8405e823100ed02be1f78af4802b119400a8217018205fc322897f104e25e441280af02fe0a548b28b6322c218dc12e40af82fe005414a80af16ae03044be89130c8a08b423a417f82fe18c442b4217852a085c057417f82fe003a116c015015e13a43a3822c82ff02bc2328015052a13a410b82d7014e0ad40bf8b62856b02bc14a8465002a085c27487470ada08b64be897911fa244c412853321ba459425086d514ba348210bc7470e462e0c5ac87912e4a459420386192b1e2ddc4b786d5159a23ccb739046802b215c30d8465002a215c2f980af042e18dc00785691726485c318891b241a2d9418580a7045a2df43d58a5d0a8e5dca116c4ab1da6054458a42178ce2215a00ac0150a02215c2f9861b042d005614a80af002a2d8c84c97e112fa2dec48987ab134a1d6c23a417f89d24264bf082d712fa11dc5bd4015815e215c2f986570af213a43a38723045a1e6c3d590d5008e0ad44be897b11e623f448988b50a6614d486e804f01ea132c139861b242e005423c912301ba14340be8093062602bc3a397e1094e2c3c193841f0ec20e841a583491455005639180af10ae08b43cd804709d21d1c86a897d11fa14d448990dd0a6623cc4c087ab056a17cc30d8b93242e04b423c850d0126))))) (q (q (q (ReplayFast.packedGroup 6 0x56f4667401d8f823712005c03d0002342c47088d91196224c42188590092350c00584c500de133426784c71b7637046db801d1b0e007c676805f020604246678cad0366330ca9082eb05de14c412f8d72803f216c0008d0b00961a443478113003e20640d581b30122039c667405f8002342c348868d031a0f5c7fc8d9d210235ca00fc0011a16531c09883a70f8e367200ec00b098e36dc2678dc1099a36ec46588590002342c02d810f05ce06346768a031b7e19dc821400b8092350c46c885b11c2221c465803d0002342c0058dbb003e0074676818d00be03bc07d806b00fa361c6b98d29002209546ce405f807a232c0058dbb0002342c025805b00e2017c02a8d8680bf0004685804b00b6232c01e807104c2002c6dd801d19da063426c401d807a232c0248d43003e002c6dd88d910b60004685804b00b6017c03880551b0e0074033c0111b3900760008d0b04da099c00e8d5d1ae6346c6d7405f8092350c465885911c2221c0008d0b00b6019c07d80f71b0e32b40088131140636741ae8dbf02de149c5ea8d5c80ab09c41398d9d0f8e370200fc0011a16012c02d81ad036606d46948ccf1b5e2b846c380fb00e20994139826b1ae6370400f8d5c801701246a188cb10b20004685800b19da044c2c295de80171a340008d0b11b223940748db7007a232c0248d4300aa34a442d884311c2235c443804b00b6017c041818b1b3a05a46e0807d00e209b413382711aba35cc6c3820f0d9209644a682eb05fe36bc66781b5176e002c06840e98b4e1aca03ec6910d16019c07d80f71b0e32b4aba8a830556088c6ae405f807a236446580491a86015402f807d1b7e0124465803d1a86236402a80c78c0a34a203fc5db0b4a01fa03ec5cd08f2184490b405fa66e34a202ac85b0002342c025805b0d221a3c88a81ad022e16942d388191b6e024404b8095199e32b42a580fd263203a40f68daf05fa35cc17f90591b0e370407d827300e101264708893007a01b4024857900be36ec2c28ced03124cdca4180551a51017e0c888e1112601b4024857911b2239446b80011a161a34345810d09c21a0c03b904104c2169437186b31b8236dc2b88ff900bd01b60008d0b0d1a133426784c71b7637046db8191021a16dc2b8805faa3201366b98d9d04c63572024c8cb10b200046858049269633b2024c8d9007a0004685804b0d221a3c0248111023620646948097012a333c656804d1c3101561ae88d910b6238444380011a16012c02d86910d1e1a2c08b8819012e02546678cad29be386415581ab03ae089c0a98daf1aba0e441c08d9c809300f40c488cb11b204fc02680490cea3712026c0011a16012c348868f039e07646948ccf022e0482024c0011a16012c02d83bb021603bc6c3807104e209ac6ce83811ab900060248183000236cc34681d51ce2246c96c8a431b6e33b42d28dbb09921a74a6d807c809300046d9803d0d221a3c6a1804d0356015467681e903d6077c6678daf1a5201240798097022a5d0440d8845082a0d9a02ac04d0356350c0008db30d1e1a343458119284216942dc81e903d6077c63a85c10b8a36ec6678daf1a5236dc26680f3012e1a7447388d51116211c24383671b3e50742bc82eb1b0e35cc807877f018d01366a1891b19da00046d9868d009a36ec266858500fa236446588e510b24cd4aef8d290222430476f85a50d3a36da026c06d20bd00060008dbb030e056c00085b91b75000626d80551b0e017c6a18001009a058c0c28122816f1a3c34684c9016d058e6a1807721be040c6948225199d013602f8d4300aa361c0f5804c81af11b429e86ab2a661b2410a85370dd1000602a8d8700be350c06b80011b820a24091400184c213440008d7304f6048e22e8d9c800306ac07d805b0002333c0f3804d88aa36ba000c04d0d221a34177824d10ce223c41188470002034206bc2610112021402f8d4309b601546c386910d1e437c0af8165123634a401481110246169467681630072367427a8d131b8235cc268804d02ee035c6678121812e206202fc4db00aa361c02d86910d1e060c6b18121021a0984694805f25b2493c48d85a5005204440918ced0072058c6ce84f51a2637046b984d1009a05dc66780f5012e40ba0bbc69101ce22546db416399da00a4346868b02c6370414185b71aba35cc1b1935305d60bbc0728cce82c700a42d2868f0d1a13440b4893511ca12c43a68db680bf04846948261030601546c386910d1a074c0e88daf199e03d4178824b108e223c474824d1ae609ec26f8d9d02d2370202ac6910d1a136c087815d1b3a01546a181831ac60b9c77b826104fe37046b98d5d00be36ec0b48935126e219c440824f02de0e3c6768d611b5d017e0c1805f02b7058c036c7871b8901560ae8d9d02b6508467681771b76015476e826104fe34a40368d5c82ef05dc05781cd8ce237120adc15d1b3a017c6dd815b02ef195c32c8dbf0a3e3dda02fc18700aa0b9c130827f1b82017c6ae415d850a05da0adc5a5039a0b842688dc105ce05740ad825c85c3016c2f0425d899209720e6c5cd09b60b8467685a51222242444388d711ca05a46e082e702b6073403784c902de36dc6ae846d0a7a53c4a808514839b33b40f8868f0d1a0734258806701ee36dc0b78cad08da42ec6ae42e18b4a043c02d81810a7e) (ReplayFast.packedGroup 6 0x147cacd404d801636cc26d804d199e01540748b9080ab01342a18cce809b017c6db805d195a0004685801d19da044c001800b1b66012c348868f0d1a03c404988211036224c47380550a6201b425a804d095e007c0a88dc100de350c1278191021a137c6b940558d1e1a440008d0b003a33b4089800300960174656809310362174422881900be36dc02d806100c62554a638cc309460bac4f782431ae64d0c6ae805504da019c6c340638cd606ac00f915d1a8501860008d0b003a33b4089800300960174656809301e201b400f8a811a85017e00595a31b6501760058db309b6148c0748f4a809b1a3c34684cb095d00760058db309b61a44345805d031a165c030801d195a148c084810b14e2127c03b8d5d006253b4b0b82ab24f2088c998805e803b002c6d9805d0b2e063426d80011a16016c345801d00c6361c008810f05ce136477b827f009a36746e08d731aba223444984cb072622044318db7295a2a3c1ae85a5028604440ab4063803a002c6d9805d0b2e018c6e084cb1b6e16ec497406380c201740c6800b1b66136c348868b00d2212c031807700be0a0c4468d5d11023392034c061001636cc02e8597031a000c26d80011a16012c348868f1126017c0818ccf0126018c423881d02220502031c05d021a350c00f8103199e002c6d98597031a136c66182eb05de35cc3358a1f149e1f042d884c10e290076030805d00060004685804b00b6018c433804d1b0e03e441788d700d200746e0406980c20cca026c05d031a002c6d984db0002342c3468011021e136477b827f0099018e030805d00060004685804b00b61a343458935104603dc07c8d431b0e134c3718dc080c3002c6d9805d0b2e063413084d91b0e09c4139826b1b3a37046ae86ad13f901760058db30002342c6dd803b00c2018c656805d1b7e567c2958db700621324035939511b6350c4329115018d018e030803b001636cc0008d0b0a4635f40828a391b6e350c69484c901c601aa02ec06100ba3574031806100ba3574034800b1b66000468586910d1a367403c808f1b824d3c356847108da0aa46db86a7099201ac36388ed1ae6224c840408f80c200ec02d82790cb24e546a1407980c2000c0058db30002342c02586910d1e00c4088811b269e34a46e080952e3205a2034c00b1b66018c6ce827504e2099c6e08d871ae64d3c01889d880c70e048f1405d801636cc26d805d04d609b46c38d9d021e14fa02ec0610006002c6d984db0002342c025805b0d221a3c03186570cb2350caed8d29022e025402e88190bae27bc3378cce80c700ec02d80631b82134413c8d9d2a9a000c0058db309b60004685804b00b624fc53780ef0a7e361a031c0610006002c6d980011a16012c348868f0d1a018c6ce80691a8604340c495db09be34a46b98117012a594413140698076000c0058db30002342c025805b003e03dc05b808f1b6e0e4c06b8d7280c7018401d8003001636cc26d80011a16012c02d818b0ae20f5c1738d4301de361c00f80b703fa36dc05a887880c300ec0058db300b615e42cc8dbf00c232b40318d43003e196407b81fd10f624342ec40638af2002c6d985991b7e0184656805d026e34a202ec03b0006002c6d984db0002342c02586910d1e045c02e80951a86206c42e807b0372333c339866e80c3002c6d985991b7e15e401d800309b60004685804b0d221a3c3458523147234a408b805d1a86062483f83052a8e4b6c6ae826101220aacb22403b8b4a00ea02ec6592a2e01a405f403b801636cc00081211a15000e0058db30002342c01c803b006e0184031805d19da3574656907f1a86007c0858dbb00f215e42cc8dbf0cb2000c2d281218b4e15ac6db4079801636cc01c8ced0076357401b8cad02160424291868d13aa136c670849f00f24f0a085c10909b606342cb8ce100ed03a63368dc481cf19a4057406d8d221a3c8df406b8d1e1a342d384b08017002c0358dbb02ea33b40008d0b0d1a01b40c48d43003e042c694811701d2039c6db410b801601ac6dd868b0d1e133424385810c0a36fa074c00b00d636ec036868f0d161334242850101d214ec6b240e9801601ac6dd868b0d1e1334243858101b336fc33d8dc480db01ac6dd868b0d1e002c26684870b0236fc2bc817519da0004685868d266e34a408b806d1a86007c0738db70cca0362073d4c3270a03a206cc0d9001601ac6dd817519da1a3c34584cd090a140424385790b0236fc0368d43003e000468593371a52045c01e804b00b61a444ee84d51bea333c2ab8cad0b5a025c087881b1032361c422882d107209441908cc281b3002c0358dbb02ea33b4347868b099a121c2bc85811b7e01b46a1801f0002342c99b8d29022e1a3403ec53101b214ec6db406d8cfa22ea035c00b0d1e1a2c270807d1a861a0c03584850a02569a035c4e100fa350c0c8810d00ee09840358ced099e131c0368dc11b6e22342b89519110236740b78d5c80fb01f400fc001003e342a03ec07d0626367203ec06b19da002c0008d0b0d1e1a2c03e8dbf0b0e121c50c946d1c96133c6db83930b4a370482c8d7280fb002c347868b00fa14042928517090a133c6e0845d08a6361c6d782f90abd01f622e8d8712623712035c01d1b821a2c347800b099e121c2bc8049831a24bc270866b149d007e0d681b31a52)) (q (ReplayFast.packedGroup 6 0x9b41338fb11ea63d94166820f060228cc799401d9e3e03ec0218271003a3e3a021c013000201242bc80311d9a3c7c0b6804b129e218402186591f5e56b47759453022e06b426a94c31f51010e0188ecd1e3e05b4025894f121e133401e80dd00fe3ea40d589e706f50076139826b04ca3d4c7b28381003a4742009c001009200c47668f1f02da012c71780f7002616542cc8fad1f4e13340218eeb022e06b404a804f00ce00640348fa9298621744309133129e0ca405840698032258429d806904e609947d886c91ec901a60188ecd02da012c42b888480cf013c02480130b2a3eb42cc8fa7099a3c7c71780f7000215e40188ecd02da012c08780670b4e3ea429d84d5285212ec29f85571f62119c7c7850104ea3902033c04f1c5e010c77580951e3e00c476681ad022e445442e886b032e0ee4065404f80863bac78f80311d9a012400985951f5a16647d384cd0af205b42d291152a722192021c60500273c7c0008faf00d201240008579006206342cb85911f4e1384009866f06f5004e78f8faf1c5e14140188ecd00263bac08b8095263626d2009cf1f2b7a398c5c7956305d620f446e800b1f5216d44b087ab00864d545e583d52151000602485790cca004c717866b1f5e3c7c027865700623b340b68fad000256f477581ad2a2e20ec2d285a70a0a3ea4031c56b1f4d00060188ecd1e3e05b46e480011cc60dec505809303fa21dc43c88432266034cab180b109d21d54283828d0e0a43f429984c90b4e41da009cf1f009e195c024857900623b340b6866b1f5a018ca8b8eeb1056027451c837b2a8e14047d39505099a004c8a440638cd63eb402480311d9a16942d38fa90a76135488884ba809300c47668f1f02da01247d680671dd606b40318657009e545c0fe85a50b4e21ec7d48665121a3ebc2b58e571f4d018e0338eeb00923eb478f80311d9a01a47d780631c5e01ac2d285a71f5225843d585dd0f9901ae0d6816d011901a67d68659015d019e01895bd06f658cc00781e518d1018e5f989412ba6084a02fd20d20724caca0f87b280b73c7c2808523061a38ba02ac0f700aa38ba027c0fb01ee03cc0278f751c5e398c2a6805a809f03ec07b80f31eea38bc731951b2926146429482fa807f55ac09940318062060c0ea80d480633c7c036806b0062195c0278fad0cb23ebc02f80631f4a39cc7758fa1108201e40c2817b0d96398c22a8f75050a057408782e7007e3e9c7d884d5007a019c1258847005e28747b2826f150a3d4a033c2eb05e657147b2406380d2003c78f81f70061013e02781e91485013e0358f1f009e39cc7d0845500223dd2027cf1f26da3bac73181af14fe3e840f5800e806301ac78f806d009e3ea40318fa51dd6210403d80311cc601f40b9806680fb07f443b884300f901ee78f806b00c63e9477588411ce63e840368fad02f607f443b884300f2398c04b82b11b3e50741758f751eca0a1456b96d480f307a40074063809e3ea4035806303d22f92031c04f1f5201e47d680631e3e01ac03686cb284201ea03ccf1f1f1e05e40278fa900d601b49b68eeb00f207f443b88430062398c03ed2fb0a625f72018c4d703d252cc018905e80f34db477584d700d63c7c0d581af20be067c731404f809e27ec027936d1dd601e474b81151e3e01b44e8906080f301aca10404f80d650847d684c91e3e05ec027806b00da3a5c03d8fa51dd621040fe942510f20d7442892f500f23eba03dce971f5a01ecb59807d00573e3c136802a80fb3eb474b807b0b063ebc01c8f1f02f655140d596e5070e01e203dcf1f00723e3c22e8f7502f6448c7c7826704da3d947a9820f20c631a2015c02b1ea501ae03585b90b8e1f32035c06b1d2e16e47d685c51f52132478f85a50102077c0f58eeb1f42045422a8f7502ba5acc48540798cca049a035c06b0102171c78f85b9030207ac7d084551eea0b9c3e4406d81ee03cc71795551cc501ae0c0811902be01a60f58c6880cf508474b4063803e54c2030d01b0c5d017e26684c91f4e3ea428f853b0aa900de7d385c900963ec47d385a702e2132c72c805f1eea132c01b86b302561ae435d86db0a623d9495c8e2101e2398a02fc4cb006e03e4287405d88a2006202dd2d10556026c07e80c305860b547a98539292641c417582ff1f6220dc45e8f651f4e3ea410695bf26624e4202ac0fb01e63dd4731951b29be1cf428c82c30a720beca49402b9f1e099c13882751eca3dd47d889d9006200aa026c66b032617fc2da87c71f52132c7d8403b8356075c0e58fa11dd60e5c17e889105d900aeadc934f13b20d5409d8386803f13242668fa908da3e9a00ecfb10d8e083c13e801d003e1a9c7f6901e803f083c7d8827d003a08ec34d86c7024a3b3408f802908f21e2c10887c701be3eb4b5985c91f510076363811f1d2e0494766816b022200a4107847906ba0dcc3c082110f8e037c7d696b31f5234741748134801711a426384828007188439a84952826454c277852f0212409c271950d005617e4b04813d0b4500060e68003003e350c101804d1b7600ec0008d0b003a33b408981ab00f62174428800304160362001c0011a1600746768113009a36ec01d807b10ba1a3403e868f0d220004685801d19da044c001804b103621440268dbb001636cc26d907b195a082c0498dbf199e) (q (ReplayFast.packedGroup 6 0x1874057820311ea3ce42e7862115e101868a98af080bb13cc02e405f89e61e3c57b805d8ab617e48e140039732000a02dcb39002a2dfa027c08901163db4660404ba36e0c1c02d804b1576014c0278b3a8097012c02d86330529016e3f983ff164a0c1c56491b7166e012c31a8b81045e33fa027c635009746dc96783070fe60ffc0258b1117020ddc592404b8fe646dc3f7804b07fe11141f28307009e1924043404f96062aec59d82cf162d013619c80550031012e0258307236e43c2025c307236e1fcc1ff87ef0e0e1c34026812d0096013c00c8055055e0c6202ac0a708fa125a027d0f11c360c642118b9a809b1fbc38395e4809746dc6454049881a007a021c41b078100fe0ff8fc8807b0b7c618403b923e003a01cc5f70bf201da01bcdd11c0900c600a8aec80570d7c747401f942a003200ec43515d100460af81c902c90036006801100aa3c7a008c00d01de0c6c73180f101ea38bc7ba867300224dcc1654011813e26ec161870e801b00e47d484d50022007c731801d0cae00347d680311d9a002c74b811300963724015803b1e3e0dec01b86592bbe51b42d285d51f5e213c42a920d09765cc46fa8843107e237c7d38467075638bca908483090e024c2818cc301621ca446892588077007432b80391c063ea201cc01d0cae00ac0068fad00623b342d384c90016414474b403780163a5c0188ecd06f6392a015c00d1f5a002c74b85792d66160c2c28faf0a3e01847f84011803e398c0068fad00623b340058e970a6200dc29d8fa90b4e126c0dc8eeb0056160c008402b803e00c40068fad1d9a14ec7d485a70a62398c0058e97006e126c1bd810d022605ac025938b00563e9c095938911cd00de0068fad099214ec7d4402b89b600aa00fc01d003e00dc7d4402b84c200ac0c78076806f00347d680311d9a169c32b800b2b7a040c2a18eeb0072076498c866f1c5e136c27196b3006d00e632b800d1f5a002c74b80311d9a3c7c32c81ad1f5e392cb59851f1bf1007e00e86570a3900760068fad00623b340058e9702d600e401d8fa90992007448685e0803b00347d6803b1f52002c74b803900623b340b5887b003e3c7ca8b81fd1dd60dec0da8fa115c2006400e8230803f00347d6800b1d2e00e400f858301ce3eba01dc00d1f5a002c01c801f2d663a5c2c18faf0af2147ca95401f801a3eb40188ecd00163a5c089816b228a04cc72584cd09a2132400f884f03563e9c7d88fa90d56216c29e8f9701ae3d941cb83931f423e3c052857106f500e60068fad00623b340058e97022605ac02585a50b4e3ea401c813310aa00ec4a78062807700c4766800b1d2e044c0b5803902662164477800d1f5a01bc2f14039801a3eb40188ecd0b4e3ea42d2800b0af2017cb59400d8cd6003200ec26504d63d947ad8f52802707dc05740118c0a3eba006c00d18a23c7a006c0131dd6138400694531c5e02540188ecd00163a5c089816b035a00442bc803e8023138400980551dd600c476681ad001a514c717809500163a5c03585a519a240347c780db01661404743400d89c2004c77580311d9a002c74b8faf001a3c7c0d680af001e01540088f8f08a6036c7d081ed1cc6025c00e85870c263e9c5de952500b614c4a258e2e803b004c775800d1e3e002c0188ecd035a003c0088f8f08a63e840f68e63012e3a5c0b587e3074e2f6a008cfaf001a3c7c2708013001602bc02a8eeb00623b340d68e97022605ac0c9801100321f1c7d88273003a04240818e2f1cc600e401d8133109e0c8c4218cca807700c4766800b1d2e05ac02585790c260134442403982264c7200ec27300623b340d6800f00163a5c089816b0072012c68980771eca0a0422a8f531f4208340f68e63012e4e341778847014e544c40e823d1f52119c53d400d84a6326c0d584e1021a064403b80311d9a002c74b816b003a004468985130d8200647b28f53001a00ec731401d80623b340058e971f1e1dbc8bf827f00b9004e25280130b4a002c74b80311d9a0074725803d008638bcad685231f5e161c7d340438a0200c4766800b1d2e044c0b5815510ba44ccab18048807b004c2d280311d9a002c74b811302d600740aa8861109221748998f1f09c2010c71780f7007a0126ade8e6280871904a25403d8126548466180b10a620c8cb96810f1ee9007601895bd06f5004eade84e10062129478f837b001e07947d080130af2334453f40139f4200c4766800b1d2e51b41c88f8f00222f2a005c6870003002c2d28f1f00aa004c024857900623b340b6804b021200047d3803d003a013c7d6818d0b6a179c03b8fa904c22a4c411850110b628e469940018016010c009800100923c7c2cb859920f63eb47d7864f0cb22a9a027c4cd098e3eb42da8fa88017004c024804f1f5a165c7d381090016133c2638fb1175a3ea2005c04f1f5a06340098f1f00920424270807704c2165c7d3803d00aa15e40188ecd02da012c4188071108e232c03385010016120c7d48467263d019e0278fad1e3e138402a8013000200c4766951b1472512c73183651dd5013e0218f1f0026000402485cd003a3e9c2cc8faf018a1964553865320f5010e0098f1f00623b340d6837b10563baa00ecf1f00aa004c23c801d1eea041c021804f1f1e062c23f8fb104de09a47a9846f1ec9013e009810704ea) (ReplayFast.packedGroup 6 0x2b04310805d000e2ae403b87ab158e0f6c6dc40078006000431a8acd0c6e003c310805d158a0ee4218831715961e3c87d8cf08003188402e8003158a435c010800f15921c7c0008acd000e295c2f487ad12d242cc3e780770daa2e7c55c4007800600045668ac91582009c0038ab8804f000c5648001159a435c0ca80270c5a0f947418ab6804f2b340ca82b3159500060018021001e0004057880327fe01dc87d840b02b22ae2010c0031592000c3258acd0c42192455e84f30c8a2b0484c897d122624cc86b81a31572078c0ce81a1219e017456281950e3e5e2cb24962f158e1b5418f87ab0e120d041a180a7273a297411e8e670a5a483480080388003000c86b912f15960004325864903462b3455e8ab900da2ada000c62106d6000c5648001159a1d148978acb0c420174562878f0d9e2b04bdc90fb000f000c310805d158a5d8c4be891300ee1eac0208ac6800344bc0008049004e1ea4384400380060c5c001800700420fdc5c1822116fd01fe36b8df08043000c010840b00f319c400640218c42001c03f808721ae0f4c0d381a50c6e009c010805d0be601dc5c9807923da14b43d594f7009e46cc82786ef070640b2043c0210c66021a03fc621000e0084319807f010f430c5c08b7f0f3e0e2c03d407f8042003403cc66d00ee485c3d5847900a62e0c3f28b7c804301745bb805316e5000e003862100ba435c0ca8003004218b403c800d010e01fc5bb8b211d062c32043d0d72796009c03b89690f6e5784062407f8e4a022c4b4807f171a1d14043807b1625022e392834101162e0c594878f0bd9022e1a0808716020a3c7e583c5001e43e43228981043d021e3a287a1059e01ec5934079800e18b402983f71705008600180070c42008403c80ae80ff2e0c5bb8b1516521e3c1a385ec80f30f94392800721ae06540298b1516520cac548964d2d02231432484dc8043435c9e583d300421ce403f8a3b0a821952010c05d07ca014c5bb8b83231225bc48980770f5649bc5be4003800e18845c080210c9219040078b610f3e01e41f28087164a000c045805d16e5022e5bf872f001e2e043c795d91621000e3108649001e190427987392492267c00184b3014d021e5c090d7032a487a03cc0070c5a01e440b800c80f30fdc5bf4021800e2e041c58b4700f21914007802116fe033403f8b248043003c5c090d7032a18b41f2807f164a00847f183c280ff009c5724079800e2e041c590d709e615a431086552ada068c5928079018a0f9403ed6db162101e686b80070caa068c5928b61168e2e041c597cd00be01e45bf83f1162101ee3958c3e80f344bc17a80718f6e1c22003c00700be18d431086430c8e435c0ca93ff0afe1ea403b8071000a2e4c619904e80e32dcc5bf8b250e560a3c1ad40078c6a191c86b819500024ffc2bf87a90e12005c216894316e500063108643000a2e4c09e92170c6a192c86b93ff0f521c2403b8203025e43ec0038001100e1452037c339206901b63a883b90f4210ac84689791fc21f6487d8c8080c7030484193b880bf007427c806315fe01c402f8afd15f603040298979156a3f84ba5935d2dd22bac1f280a71fba2ba202fc01d0c92003c57d8079015e017c576861700dd017e038801d09f21f6457d8079015e01b45788fe50ad2018c57f864115e65d8c4be91570e421d1402f805d2f722bdc1f2831d281a168423c93cf0d462be436a87590a76552203cc633003901c600e863315f61844057807100de003a038c649003901be03189bd15fd01b60378afc803b0074576801515f5007600e8afd0c4a13cc39c806315fe2bbc3a887f507ca2bec060805312fa25e455a88fd1fc25d2c5758ae91fba3a0c87980a7032a1c0c84b908b0a662be42558af280c318c4057401d80c62bfc57d8aef002a2bb4030863115e642644be893322ae1874390801d0ad2435c907805f0be6166c57b8b9308f25e2c351811b23a2148457c401d80c62bfc57d8aef002a2bb4030863115e61e7c390875115e21e449fb830f00c62bfc3188af30ea21c843cf8af10f224fdc1f290990c3a25ec48386370336003c0ca801d15f2255c574401d80c62bfc007801d0e42266c35c8ae90ac642644bf887312f622d44be89130f3e1d445e4815110ea174c2e881c7008e59a422e80fb019e09cca23406195f600545768aef00c62bfc057806100e22bdcb8f878f15f21eac03b806d15e101de9e580270e1101c60378af10ad2188486b91c3281a4ef2037c06315fe1e44036c6151e4227da030caef15f602bc0318aff002a2bb43908aeb00da28540378af700e2029c8248af921ce0f1c030897880e31c840318aff2f2a10bc4bc816100c3209436a93af00c101be5758aef00c62bfc00a8aed0e425c7c57c9049014e5e544bc8825275e2bc486b8195187901b60318aff0e421d4451b80a700da2be48248ab507e22ba2036c06315fe1c843a8879d2e3e0f1c9fb8af70daa1e4403040698fb2205c204830f0019018e321806300d22bc43d4881310222bec57e80050e12191c018864b0412003c10188f510122bac204830f082e3c52035c635015d01a60318671015e190c579881115f612a457e4067994e0032031c63515f6191c00a8aed00c646dc57e87a90c86001457980af095230cc5eb8af080c72bec323801515da190c579864b000a)))) (q (q (ReplayFast.packedGroup 6 0xc1c55e405780ae435c0ca80f301f3007c3a2879f000e372c00e4057a34a0f941dc801f0f3e43544bc8fe1000e106402b80f9003a10141718e53014e1c0c824877716a503e602b862501ee0c1c0524057803e189407b841901e246941f2879f21aa2604414897f104e25e47f0897b120e25f448988a70ac6173c3d1900b14b640f4330805f03f60c1c4c68ac700ae029c02a93131fba02e4a5d876c80af1894183801f0e8a1d6c55b96f500ad03de162801e81e75cfc00040d58c8a023200fc0d902720354311801f011a001c5a580f3167619149e590d700ba18b40008b65165206545bb83e52e7e00745c0871f01260a7c8e680a7118a4124499978b16f903ce00f800701e5035600f800701aa2cec079c0151701037e32280ca81ab007c0038b4b011a1ce431284f317021fd41f280d503460ffc200960d2c0e2c5400e8acd014e0e9c1ce935f24b1035600f8b2901aa1ce431287f507ca2e045ac808d0c8a2d942b189f1000e2d2c4f68093162a012c3d38acd080600743cc8a07074e58ea06ac01f0e7218943fa8b81011a19145b28b59000e2d2c1958327159a029c2018401209200745948c0916fa1e643eb890481430dc462e408d8142204404680d9000e19545728555019f1894279960d234902868a880ce811b0284046880d1022033c05080d9000e1954572856f011a472c7fb40cf81b2001c2aa40cd96962df42558b6481430364003801f0caa15bc3d683b715ca0d04007808d060e183c0ca80af05ea005c07e80e7159a46941f28fca811b001c96f401f800e007a025c28f07d21f5c3a3832b21d61c944a489531fc222643bd8829248e0efc15c84e909d613b4231834f069a59ec4da401fa7fe03ea003c01f0c0a1924007801f0c92012c31287eb01b2080c323800700be0ffc2228e1b0119012e00f86230096036432482030c8e001c27c80a111ea52040a3814523c6139408e9233088a1132050c01f0c0a007c311804b2956036432482030c8e076c222803b01b2007c3128e1a80e32d8406f8b648097036400f86490406191c003805f001e0aec30280810a86247c0ed8444803f001c00f830700bd007e27c80a10c1e1e2c03880070c8e033406c86490406190402f801f00961d7c3f482a28143001c32380d90c92004c10180710c82017c00780cb21c20c1c22290c11d6605445888ab700a62c52028ca21172e105c15e404b8096036402840718c92191c320800701b2080c02f804b01b20ffc1a8805180a20312003c647000e1924038864116c101c65c0800f084a1e7c3fe897b116a03ca012cb81164a29245aa40078c920364323801304060d7427c8641000e0094311807101a658dc05096e9014e265c9508b288143036431180d30ad20004050840501aa381c18e95891e3a141424c8f1680e3001c311864701b20094320835d2e96000400f875f019e0f341ea87f300e20c72067c01f019e036487840cfab7a421a00fc0d901fe02ba003c6410c8e13e400f96e9000e03dcba54007801e029c210874901b2004c4cb82030196111c5948b1b1a8e158c0038b00803f190406c80af0026080c323835d003e4ba40658405234a0354067832b159a08e455f401f803e0364057864701f203fe053805506720ada07cc64101b2004c101864706ba13e4150899f0ebe015c39987e70fd203e406280750f821f143db8f452d26382465c401f81b2191c007801304060d7427c915101fe013400f80d5133e1cccae4969d21e230ec62487ed1efd03feb7492b703c103461a382490e9e3eaa04ec62100b901fe3ce807e813303fc39d84030802017c04e8b2112f210647f094d92586394c053828b0df21c0c04c829310fe02744bd88b512fa244c47e8745168658bcb24822d0a660cbc0688847161a223c9c897da81ff0f9406c81ab002603fc0828ac508061004081805f15662c32081c0d90356004c0814105884a0cac246846318ce5e5c4664103981a29b458640ff80a62b1406c801307ca13e4b7492a1014d03f647c916303b903ee06c855481f3036436194810f0652c207bc29b0e760364302865510fe04a2079d2bb162103c606c80ae81df2d5400a8b2c81b318d406c401f880a007a074cacf17b1037e0298ac081b70fcc02f40d981b218dc6e995dd0456037c06d800f0c6618c40738b73159203fc5b08b471fb61094bb840e7802a0352071c41316a9037e40a861f0096017a06ec6310195036e40a861f009617cc8978e690c662e4cb8e904e80af1ce402b40d9902a187c06c91b7167503665c080d78c66005206acb3b00a62aea069c3e526ba2852009c013001d033e8788efe817700d4279861d0e7a02ec2a84097a1f6025a066c04b1019031e1d283e508b21132061c75d210d02fe2268f6b089e11547b440b7836e06c472340b580aa2812059c3710d4d01463db87c500a102c656488eb168d02960008abe813f0a545a3409d81822dca04dc41f1621025e205800c812b000459d40678812019a049cbb5083e1222048d62b0542584a047c7ad131e25a42f484bd0a8e30d2046c38504b5022e0008acb0c2e2aea043c5e90f5a295c48d82dc810b1eac94a40258c460092036c08517990126333881680732e0c593956f1625009e1b0805e8043116400640078faa1e8450090188007091c419400180062b2400180010c6a2b343198abd0c62) (q (ReplayFast.packedGroup 6 0x95c05b81bd1c9d020631b80ae80ab435c310864900ee1c24000846b2aee0a74004405196ee014436b8b7c80a31b54338808480930ff402f403d80da2d643c885630de900ee36b8dd72126296201cc05104ed000e3e780030f91006e31985492b76331a001c7b9005a00e43388003007a006c30286010f0202cc08980f11012191c02493190075012653e82de803719c4089802d0006006c30596310ade00e43dc87c5022e032c33880af022a00f400780f11012201c32381bb037e173c39e80ee8037012401683b50f721f1408b81150f86000c93c8671007220cc53087810166183c1aa801b085a0154525873d01e2024440480a280931f143dc802d022e04540018671007201244198a610166183c1aa88fb00ab192c32280c4809304543c58049100e03c2024c2c9058e248a022c3510401000e00187c5005a1ee408b8621095a012201ec0810c8a25aa001c0030c021ee401680b30f02298441986710f86011404d933b1ad6149c28f8049085a202401e40038ce200e401683b50f7203c432589211012201c32380030136039c0078dfd14fa1c4c50280550186399c05582288233014c07041178e120dd45c940a38e8655dc24e80a301dd00e601c8bc4822b18241db41138c9603c2016c02d0073192c31b80f0800f001c01c408b800e022a024c0070091019e00380668223001c1cc405b800e016a086c007194d042e003869e8213001c5f64107800e3de2082c00707b9040e003899481ff001c65d40fd800e522207dc007243503e600383de81ef001c87440f3800e2792078c007102d039e003840a81c3001c56540db800e2c4a06cc00716c503560038b2681a7001c5ab40cf800e2dea063c007169102fe0038b38816b001c5bf40ad800e27a2036c00717050116003862e807f001c5ba402d807e1ee4056806d010202b4007803f0f86024405a86350c8620244038247006a29843018cd330660f3c0229025123e3074075802d062a52cc13d9695203d02d604880ad007e1ee405a83c9125a19c432a40b5800e02b40248034815b001c204803e814b001c20440a3814602947da85831d3102962c285811d39028e5d28fb880db182c52340458582476a01ac1ff2f7a15141f184fd09fe0d6401a403f800e1ee404f863500da00fc18887c31012201c323864b0102080c0708dfd095a56f49b78a7d0f1206a447d933b140a011405180548143435c7f293e10e161ac2036c7b900da1e2401f950f0c162982036c007007e0c4403686351012192c04082031bfa0382036c007102e18dc04086750622154c007403f800e01b401f804901424e5c4049273046d0286302803f800e01b40cd8281007e50640568237047642144038c2080db01b4048809f0c6a29f204fc0071841024600386470c66205a036c0a10336115c66987b90f12027c3e180a5054200fca0c91cf012201b401a8fd31992297425b91b4814b115c97c84570336479482291e10f721e2404f9419006a15d453083d91f3e0b7c05a800e8143001c669809f0cce012432590250c0a20240408c1d007500fe01f807514c100fe003835906ae027c01a84fd07aa00fa04fc00709fe0a9c0d3803f807e2024024409b800e43ea04cc007081d025e5958015168d0236003809680fb0d4404696bd054225a403e887f0ca901f60038817000e1844b18835112d21c243cd87ab011a5af497183e5015e026c00982a107be104404c807c8137001c5b18ac116ca37545af40998e3a0d44b5e92e307ca1c243cd809880fb0d4404696bd2c62435c971807d1242004c47b40999c6602640038bc102a230da04cd2e50ff902360039631102e013203ec3b50bf204f405087d107124022038c8d30ff9015e5c08419164900c604d8b80804b029455d401f889a02fc063845319f900761a98a62800f007400380f1003e1fdc06a83e1085201c200ec00709720232003c01f0062015c3a8801d000e2b2459283e900f9001e02b803101e2007c0038afb2e7e0c1c5aa862519d62cda003c01f00ae00c406c801d164a1d443cf87f7000e0f9c6e58025032a34c200ec01f00ae1d44018879f01e2023400e84012e96311c3088b550b9e008a00ec08d0346007c02b875100621e7c0038ac91622107c6e7897d12f623f445a8099003a036c53694d5255e07c402a81492d7a10e40f780cf0192465c59b4099811a068c00383ff1e8646940fc40578062001c5a34031800e00c404c8b190132015c312801f000e5d2c0298abc8133015c8d283e50c4a007c3cf90d512fa244c046839d0132033c1ff974b2d7a01541f64099803e1e7c86a897d12260e740188ab90132015c8d283e50c4a00c400f80f10f3e43544bd89070e8a001c183801d16022c6ca6a85cf0f460c9c04f409980ae469427986250062007c3cf90d512fa244c00380d90afa000404c871f00825a4404fcb232092029a02bc031003e03c43fb808d000e00540738b1708025d2c6238611204203ba018c057003e03c43fb8007013e039c06980ef2042296c30883070061034e0038015003e1fdc02b80e7013e10641dc879f21aa25e47f0897d122623f43a286232e7e007407c80d3068a394c0ca95cf0e063f94b2487770a661c4436a84c31669027e02b8007013e2caa02bc01f000e46941f2805701e6007407c8419032a382c86b8b3c81e703dc02b8625000e) (ReplayFast.packedGroup 6 0x10436a87cb24f20e9401f8f4d0e3e5e2c1209785019e112c053404182c236e438f80cf118e00fa01ec4190ffa25f4489803d0f921b543b68327055900f61a384190ffa25ec45a897d12261734abe803d0f961b540b0876d08b6573a01ec3a50f8e3d3493c8241007e1ecc02080ce8077192402d40378006001c03680010832037c00ac44501f5001e06e8003016a18d403680c112f23f844bd88b512fa229c00a8001083216943cf80db0076029c2218327000e3f7405c82f700320654068824101924afc9b280cf0f5628f44d48037001e08140f7403b8006000400a803b0c6a019c05a806d011a03044be897b01b6241c4998419007a014401f88eb018e5e2c06787ab240a1f341da82970ae60cd405e821706fa3292028d279118e1b540678db911d6031a01ec3470f3e02d43a285cd0be617ec2fe80d3042e158c1f28bc90df6003c3ca863f007e031c46387a3019d00ee001803a802b000c00a803b8c66016a00ac0030c6a01b405a80c112f622ac02980e10002005417280d300761b5493c938f00be043410e834514921e641b480cb074a044201dc0030c6a01b405a805301c2000420c80c112f23f8400a803d0076029a01ed4d900be231c93c80cf0f6a1f0423d80da8077000c31a806d016a014c070873d052e18c4824887f0196033c6dc80c6802b000c31a806d016a014c07080c112fa244c3a2803f0e3e5e1405387650dae41240674003807602bc338805d00aa2e0402a806900c6017402b8531007602bc001800107d6005459d80510c6200f2028c5f305ca189c5bb8051183616a2034c00107d60032031c0a500020fac01d8079015d0176000805d00be0fbc7958b1080bb015c01d80af0006000402e806316e6231c93c8b790daa36e406e406399ae2c4202ec00100060fac060897d12f2244c412918915a201745a892790daa437202ec00107d603044bc882523121c84031861100ae14c400a803b015e000c2f9805d1666231c93c8b350daa36e406587ad24ae18ec1bf405d80020fac0608979104a10647f0970312ed015e000800300ba015c20c83eb168e2c1404b83ef2a6e335c02f879116863fac59e405d807602bc319805c807b00f4065405d8076109c05740578076008a02ac06b0077015c000803b0532029a01dc03b00020fac325800f00aa02940ac4055800200ec325800f07d6015404d8cbc80ab00ec3d4864b001e000c48c800107d6184430b86150c862cb4002856902b219445c9403b8e42195c001800107d601a414c80a700aa00ec03180c10c2e25e441291891666231c93c8b350daa0f1a01dc65700d203c4006872100022cec0818015256a13e45c2896d12ce2ddc48090050f1e00ec5be8641019647045ac85690f560a940498b150daa0a1c37f809080ab000414c80a70cae03c402a83090002000c32b80f100aa23ac065805d2092024c05180cd007a3edc31082d881472944159819512c2435c6908fb680bb412416d800f07d61c8420890cf007a294445f8b5318522cf202ac6570356015202bcb1100ae2d54000805d1702335c7068b73013a2cda02ec05d0761015e00083eb260a259c02e800f0c9640147e6800107d62e0402b92fe80bb00041f581f700ba1854982896712e21adc4138b81258e0eba02ecb5500ba00040d586570006028c0788055888a0152051c9190d122cdc30b93b9013725c4413910080bb00041f586570356080c0fb8417014e017414887a90e120d041df90f912e646245b9809d010f1a24c078b3680bb03c40f040558356438400ec20300263ca2001c0550c6a02bc00e800280ab027c046401d8cae023407888090119000e07380010c96003c101801301fd000600080031651000602e80cb00021eac0438b2280032c9404d80551632017406580d5213225e4412897d12261e7c3a88001015e1994390801507de014c58b805f1572005c0518b1b0f224fdc1f29491238a0e1c00e811f0175028e00b8055002a2c5c06a872100ba032c00080af0be60b943e7808716421b5459191892c42401c37383e5014e04f410b409b80aa035400080af164a00541f78b1700be0ecc1da833c810f0004057863516522c94060897d1266014c55c80d507de017c02a8b191b725e2c36a965680bb000403040558002008e31980ae800701ac000c0011652191c0008b2901aa1ea401180030f261e4402f83251635008e06a87211649000e5928b1900022ca43d4865701aa119458b800316361c243108199002e2e4c619880480071854bbf87dd12de173448997290005000604d87f7164a008c00a8b170002188486b805d0e7a1e6c3cf879d0f12032c59186450bd241240438a4b0aba000a011c0551642008c591879d0e8a0354390809b0af2027458b80a3019617a43d6800306761b543c980908147035430b872118c6227c22d80468047015459087450136035491387ab0dca2c5c953861701961e7c01185cd0005015604d80d50f1e028c59186410eb21eac065805513ae185c58b40a381aa026c01d86d7162e000447580a71efa2c0202ecb190ea21fe44be89791226209458c809b01aa18842b490d70002017439e8b210e4e46241f28b252e3e58bc591831f0f561a9c3c480170431026e06a8b1b0f22195c083809b0196275c592409b81aa2b9400b86570fee01a2048d3e52331021612b80b71db2))) (q (ReplayFast.packedGroup 6 0x431880f1016a005c006805d0c8a00c403083c912d100c631880f1016a005c006923f00620072030cd3b006901763228023175e190c05a80230c62005c63f80f1029e003456f8c1280831d443a58c6c804702d400b804100ca017405a8061004501963258041816a008c30a87910fc2259c03286450c922e0405a80230c2a1e443f089671f9a5e640208c2e80cb01742458bbe80c3190c5d894672471017605a80230c2a1e4400b809b0fc1008e0308b61004601ac02e81ab170202d43c890d312f625e44838825244245940318b37209202c45bc89571621008e053806116c2008c0358b8100ba02d43c88b470f3e1d4c05a801727ee1bdc21b4063800602d202ec081001d015e06c815101b50146332819a8097383c740402b80560e3402f404582024de2021c64b001e010c31a84210039010e3d48bfd014d00a601480e480834264615403d834600d201cc01700c900ce00b800c805b005cbe240098002599c0b283a8800f18dc001c039001e000c0fb80070065000e007804b084a005c004800308c10026007804b084a005c46788cd104a3f347ef40038012003c02584250086005c1d28003158a46244b7896712e6455c7e688711052290486390d308c60114bc692a321b600b40be803d0bbe244448488a910b60cc407a81c32b8e071201ec4d1099a303a016d1891c0225c2001c009000600b402085cd0079010607887cc807b0024007804b002e00e4019809d0bd20144597879f008100e60218abe8013010c0048569157d0026007804b0c62000c2128043002e00dc006866700c618cc0ca88c1007a2b1452a800900ba2f82004c5f301522e4c906848f123619d478c80091d623c6c0d385a7179d000e3c2802d002e000c03382030f5a015c5d3803880c7199c0314067802e000c00686670c62015c0ca806383360002001c79b001e012c2128043002e000c0318071157e1eac00b800f009610943cd87830c661ff44bc882523122b144be89332ef60264073861b0be62e849ba849307061594050821b01d21b5412088ff02fe2de2031c0030c62065402b405daaf22ada02bc00f00ae012a001c00f0096000c0ca87ad00af2adcabc8ac080070264073800f005a000c02ac7ad00fa37ea028c72d0c2e32fa021c01700861e44be28ac8809700b45664043805a2b344b38fcd001e109486390d300860114318863317b901160228be6808725c44138042808b19045ef404383ee185432f403d884a005c3c7918919e2259c5f48fcd21a500de01b80e6806700cc096401fac5a10ec061957b2b76334c00f403790660262019c64b005b00040358657002e080c009803306ba02640068ab7074e00b4785403380be01ac32b80130f52005c4198569006648e455f403386a2284456040258132003200bc00107ea0fac1f2805f002e0094b18923d1b4e5e040ca81a50822003c02280370066434c4be897b12fe455c4998913120e21cc01e87ab00961c9c0218051161e55e422d839b16f10146b1881952f02003c02380512af224945884051aefa1d2c007801308b607dc319807f168e2c4483c8db90956255c0a882450db208d2025c02507ea000402f83e52c62069402287ab07d6005c01b9781001e00cc869897b120e1e6c0ca8da7161a2dc4abc81510e96004c22c87610c661df493e8b42808f07cc0a581c080875e040079631034a01143cd8411032a07d4abc81c301ea011c588403d9136273201bcae507ca58c40d280450f522d946d38b772f02003c3d58b1521822df40a88b810dae00dc04f8ebb1dae11643de8ec6806f2df45bb8b810dae080caaf96190ce21bbc76b4033804a0fd402f83eb002e2b942148b60804b0fd4000805f07ee0f940128033006e115c00782030026010c01e8ac0808704241fb8acd07ca16943cf8a8d018a2afc2e680418116490201bc03307ee00041fa805f004a2b3401b8abf007a2b0403e8ab7032a068c00780132af100f61fa805f07d6005c572403787ee0fd402f83eb002e00dc5728ac0806f00cc08483f700020fd402f8025159a294456440338cca0fdc1fa800100be18c45608025159a0f9422b800f21a625ec48380750c6620cc55e800701c61eac55b8957158d00961f2807280070d44b1883e5015e000c01281ab2f3a2b945c687fd12f2209498280e2804b038402980b4800702bc0d5820306a258c4001806d01ee038406987a90c864af406c80a70b9e0c8c06d8a7702a23adc75680331e8a0cda001c0af06a20f9400192bd162a2d64982896d120e49943798b64800702bc0d582032c62029c01286110006185401a8013157e0c8c0374025815e58c40d590c5159a2afc009864324722b0200ac7210e3e00fa003c5791592035c01240038206025407e4001800e005407883af0006000400a80070c96003c07b8203082e02bc05a85a5000a1ea405680f3100e20243238f2500b6031c2e7804b01a6038486b873d015500560038003002a1ea405a8643019600141ca80db12d600dcacc80a700770c9c00c810f26f100de00780f704064f7200ac00100ce000c06d8001000601b420c80370f3e1ff44be8913011a00543d580cf016a00f46dc803b018d00f636a86d724f200fa01dcdd700860ab405f40158006001c057806d0002106400a8037011a02d401d834708321e7c3fe897b116a25f4499803d018e) (q (ReplayFast.packedGroup 6 0x260098001000a009400180070872013414d80a700da0304193897d1226002439e800d019e414c47880c7002a58ba006c001000a01b4060897b116a000c00380db004a10e402680a714be27fc01f8da700bd0026000800500da03044be89130006001c21c80a7064e1d24085876a800f004c0008005000e01b406c8003007a192431b861100b600c405740078006000400482a1000e068c07c4007802e001c0018001000a48b402f8e1107de25bc48986491faa2d2a004c00700020094053804d149a48b402f40078002001401280070012029c026922d003d002600480032d7a0002004c001000a00941a887850daa463c0448c4f23b200643b1827b000e008c119829b00be1c841f79361064e2ddc4b780a70dae244caff8b7c800f1b540098001000a009406c806d02321e7c02980c1245a25ec02f88b5000e464462780db01120a048ec841f2fb64abc7aa8019029a0cbc1938ad4800f0004002806d02320a6c839800380260004002800300da03044bd88b5001e0364015801300020ee4002800300da014c1ae802502320ff400683fb1192003c06c80c112fe21cc2129631032a011c6d3803f002a25ec45a897d12261e7c079801100ae12440fa845b00421d9c1d086e1005d000e0098001004a0074019801b079a000c1fe804d004e001c19580191f8a0c0c0044003800200140018037001e017c9b0896d116a2c1a00dc0250026000400280030066003c00d83512dca0f4402f8b151eba081a00dc013000200740078025003600a4916804d004e001c150832b07c600647e29337256619fc673402980020014001803700362d643c8802d12da22d45c5800e8037004c01b800f0036017c9b0896d12ce22d47e692bb0051006e0098001001e0074012922d009a009c00382a106560f8c00c8fc52566339c080801a806f004c000800500062d9200ec01300020014057801d06de2d9200ec01d00070094001401d803a02bc007872100260004002802503ee005c01c803316b20f346fd86111c6500760078001000a009401b9677003900de000976312f2209401b922d26c2017a01bc053004d00c69e58030803f017c1f784f0802700dc00f806d0c6202bc2b780250f5a0004419805d0182034c4bf88270c82016c322800f0406004c4de86610c22160c62d8e80806f00dc012805d000100de3908631015e009400f803716b24ebc019897310522b7c02f8b150c6202bcbdb8308806f00043908631015e00940608979104a4ebc209803587de01240194031a042034a012c671004a0002001c003006500ae02f92bb01b500a600f800f162a434c584401181b600cc01480038002014c1f7805f07fa000a003c011000d00a600f8b14804f000c0704025800a03c200fc0050001004619596110031001600f8005014e1ea421d891905a200dc008401f8c8e10fa008c00500221d740534011803e1ea440780110959007e31a80252bf6191c6ca801e804b00140534011a83248f41ac84f6800b0bac0088339004a58c4625864b000a18d49b59365257e002c00788092c6249cc082802700b23274b324027820a247c1ac815e804b192c002880900220bac0028339004a0a6c16988071475009600882eb257e00143d48339245a201462588070c1a0afc0078421005500460058327000a0bac1d881ab002220240128a0508e6191c07640258356343a008c00510120ec40d58d0f05d60044042864321810046012864d01d6020c008402582ca059c0418028800b0bac00580050bd600ea002c04300160bac012832700324afc506864300864afc21e800b000a059402283a8804b1ea416b82eb00161104021843d079a003400787a9257e28346258ae121be397c40280270095008e5138024803718dc00d400b80c20004018861b008200d402883c90e121eac7f284fd0e221c2c01181ab001618d422490d70be6485c5c986330132013c9dd82332fc646ccb8e8fd1047d013e3388030808300c4319861b0be62e4c005904f2e3a00c430d85f31726002c000904f013a01dc338804e806315a401181ab00022c4401887a909021c241018041148e0f5405a8017083a4a3c78a404186ae0f2c27d40318ad2008c0d58001006201040ca83cb2961010601181ab040603c400080411621002e2b480230356000458888330f52002c10180f100aa0654020c0b5002e1074947928a8017000401181ab0ad220cc3d48b110f561e6c05a861b0be618cc5c992170276002c1f2838307fa018c3978065091e019c034821b04822e0405a843500825f2c90a88b90eea0e8a034c51b09f5019e0188b6080cb008c0d5800100160ff403183e50ad220cc3d5863316221ea43cd8065016a1cbc0338c971922010403d4067970210740a880b500824a8c90a8cf312f61dcc34b8c6a8017186c2f98b93016a19c400b800a80cb00c458880b51912321c6428017083a33ca011c0310046019c63880651761019e05a801700022c44011800f0c96019463f9799083e5f2c4bc88a1104a462463b80691806192403340698346008c05a84392cce00f4609861124d9019e0118c65016a005c0188b11086631ec478961b056a2f8a032c0010c9602d400b803116224f2c31b8b812f3225e441280b5010e1622018c031162101860118b548063190c018405d8ade1eb42f487cd00ee0cb4320808e8063) (ReplayFast.packedGroup 1 0x2c0128001000a000c0038439014e0134004800d162a00cc31e8048801b002400080250006001c21c80350099)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39664 : (runProg 6 (evenMask 217) (s39664,get4 s39664 0) p39664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h104 h109 h111 h120 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s39664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3237 u47 47),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u78 78),(R Z4129 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1535,Z5234,Z1535,Z1535⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6767,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩⟩,⟨⟨(R u68 Z167 68),Z3489,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R Z4677 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨(R u104 Z2497 104),(R Z7081 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R u68 Z366 68),Z3710,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1162,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1162,Z1162⟩,⟨Z1924,Z6174,Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z7425,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3886,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1328,Z1328⟩,⟨Z2147,Z6442,Z2147,Z2147⟩,⟨(R u121 Z2936 121),(R Z7659 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3325,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,Z4186,Z885,Z885⟩,⟨(R u32 Z1561 32),(R Z5414 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u109 Z2379 109),Z6829,(R u109 Z2379 109),(R u109 Z2379 109)⟩⟩,⟨⟨(R u65 Z208 65),Z3534,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R (R Z4740 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1765,Z5966,Z1765,Z1765⟩,⟨Z2580,Z7176,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,(R (R Z4820 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u104 Z1962 104),Z6238,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2755 53),Z7453,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z3988 u14 14) u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1366,Z4973,Z1366,Z1366⟩,⟨(R Z2187 u122 122),Z6498,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3012 57),(R Z7740 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3378,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R Z4297 u120 120),Z917,Z917⟩,⟨(R (R Z1600 u91 91) u96 96),Z5550,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6908,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3591,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1104,(R (R Z4759 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1816,Z6034,Z1816,Z1816⟩,⟨Z2639,Z7228,Z2639,Z2639⟩⟩,⟨⟨(R Z488 u78 78),Z3806,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1235,(R (R Z4852 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6306,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨Z2806,Z7501,Z2806,Z2806⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4013 u14 14) u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1470,Z5056,Z1470,Z1470⟩,⟨(R u111 Z2228 111),Z6561,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3095 124),(R Z7829 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3427,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z970,(R Z4408 u120 120),Z970,Z970⟩,⟨(R (R u32 Z1629 32) u64 64),Z5692,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6997,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z323,Z3639,Z323,Z323⟩,⟨Z1124,(R (R Z4779 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6106,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2678,Z7302,Z2678,Z2678⟩⟩,⟨⟨Z541,Z3861,Z541,Z541⟩,⟨Z1300,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1300,Z1300⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R Z2857 u120 120),Z7586,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z745,(R (R (R Z4035 u14 14) u78 78) u120 120),Z745,Z745⟩,⟨(R Z1498 u125 125),Z5148,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2267 u60 60),(R Z6650 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u111 Z3247 111),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4142,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5326 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6784,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3496,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R Z4694 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1738,(R Z5813 u120 120),Z1738,Z1738⟩,⟨Z2507,(R Z7117 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3725,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1166,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1166,Z1166⟩,⟨(R Z1945 u40 40),Z6190,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2738 117),(R Z7433 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3975 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1338 u122 122),Z4912,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2157,Z6454,Z2157,Z2157⟩,⟨(R u121 Z2943 121),(R Z7684 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z890,Z4210,Z890,Z890⟩,⟨Z1565,(R Z5457 u91 91),Z1565,Z1565⟩,⟨Z2386,(R Z6838 u64 64),Z2386,Z2386⟩⟩,⟨⟨(R u65 Z218 65),Z3550,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1070,(R (R Z4745 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1777,Z5982,Z1777,Z1777⟩,⟨Z2585,Z7183,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z431 65),Z3780,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1193 32),(R (R Z4825 u14 14) u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u104 Z1966 104),Z6253,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2759 53),(R Z7460 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z3994 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1396,Z4993,Z1396,Z1396⟩,⟨(R Z2210 u47 47),Z6518,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7753 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R Z4314 u91 91),Z935,Z935⟩,⟨(R (R Z1604 u91 91) u96 96),Z5567,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6921,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩⟩,⟨⟨Z281,Z3601,Z281,Z281⟩,⟨Z1110,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1110,Z1110⟩,⟨(R u4 Z1827 4),Z6050,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z7248,Z2649,Z2649⟩⟩,⟨⟨Z493,Z3827,Z493,Z493⟩,⟨(R u57 Z1250 57),(R (R Z4857 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2018 111),Z6314,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2810 53),(R Z7511 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z732,(R (R Z4022 u14 14) u78 78),Z732,Z732⟩,⟨Z1474,Z5087,Z1474,Z1474⟩,⟨Z2235,(R Z6567 u64 64),Z2235,Z2235⟩,(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3441,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z4506,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),(R Z5734 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2484 111),(R Z7030 u64 64),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z330,Z3645,Z330,Z330⟩,⟨Z1128,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u53 Z1874 53),Z6122,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2701 124),Z7353,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,⟨Z1310,(R (R Z4884 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6386,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2882 u40 40),Z7633,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4043 u14 14) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1502 32),(R Z5161 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2271 124),Z6694,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3291 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4162,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z5362,Z1553,Z1553⟩,⟨Z2348,Z6791,Z2348,Z2348⟩⟩,⟨⟨Z175,Z3503,Z175,Z175⟩,⟨(R u53 Z1038 53),(R Z4718 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1749,(R Z5853 u120 120),Z1749,Z1749⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7129,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z387,Z3730,Z387,Z387⟩,⟨Z1174,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1174,Z1174⟩,⟨Z1949,Z6202,Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z7442,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3980 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1347,(R Z4948 u120 120),Z1347,Z1347⟩,⟨Z2166,Z6474,Z2166,Z2166⟩,⟨(R u57 Z2952 57),Z7700,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z4252,Z901,Z901⟩,⟨Z1569,(R Z5492 u91 91),Z1569,Z1569⟩,⟨(R u111 (R u109 Z2428 109) 111),(R Z6868 u64 64),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩⟩,⟨⟨(R Z249 u14 14),Z3572,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1090,(R (R Z4750 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R Z2608 u122 122),Z7192,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z461 u14 14),Z3787,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1205,(R (R Z4842 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1977,Z6266,Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z7467 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z708,(R (R Z4004 u14 14) u78 78),Z708,Z708⟩,⟨(R Z1418 u60 60),(R Z5025 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2216 111),Z6534,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3037 121),(R Z7768 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3413,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,(R (R Z4354 u91 91) u120 120),Z942,Z942⟩,⟨(R u32 Z1611 32),Z5576,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2446 111),Z6935,(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨Z302,Z3617,Z302,Z302⟩,⟨Z1116,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨(R u4 Z1838 4),Z6062,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,(R Z7264 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨(R u121 Z1268 121),(R (R Z4862 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2067 104),Z6334,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u53 Z2820 53),Z7522,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z736,(R (R Z4027 u14 14) u78 78),Z736,Z736⟩,⟨Z1479,Z5108,Z1479,Z1479⟩,⟨Z2244,Z6602,Z2244,Z2244⟩,(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3460,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z4565,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R Z5757 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u104 Z2488 104) 111),(R Z7052 u64 64),(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩⟩,⟨⟨(R u4 Z335 4),Z3671,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1137,(R (R Z4789 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u117 Z1903 117),Z6134,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R Z7382 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,(R (R Z4889 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z6406,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R Z7642 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z758,(R (R Z4047 u14 14) u78 78),Z758,Z758⟩,⟨Z1509,Z5182,Z1509,Z1509⟩,⟨Z2279,Z6719,Z2279,Z2279⟩,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4173 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1557 32),Z5398,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2365,(R Z6805 u64 64),Z2365,Z2365⟩⟩,⟨⟨(R u1 Z192 1),Z3528,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),(R (R Z4735 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1761,(R Z5871 u120 120),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7137,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3759,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1179,(R (R Z4815 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u104 Z1954 104),Z6226,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2751 117),Z7446,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z3984 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1362,(R Z4965 u91 91),Z1362,Z1362⟩,⟨Z2180,(R Z6490 u64 64),Z2180,Z2180⟩,⟨(R u57 Z2956 57),Z7733,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3372,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,Z4274,Z913,Z913⟩,⟨Z1593,Z5523,Z1593,Z1593⟩,⟨(R u111 Z2432 111),Z6901,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R Z254 u14 14),Z3579,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1100,(R (R Z4754 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1808,Z6014,Z1808,Z1808⟩,⟨Z2613,Z7200,Z2613,Z2613⟩⟩,⟨⟨(R Z466 u14 14),Z3795,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4847 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u104 Z2007 104),(R Z6290 u64 64),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2787 117),(R Z7482 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z716,(R (R Z4008 u14 14) u78 78),Z716,Z716⟩,⟨Z1447,Z5042,Z1447,Z1447⟩,⟨(R u111 Z2222 111),Z6542,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 Z3085 124),Z7787,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z966,Z4382,Z966,Z966⟩,⟨(R u32 Z1618 32),Z5675,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2467,(R Z6970 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z307,Z3632,Z307,Z307⟩,⟨Z1120,(R (R Z4774 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u68 Z1854 68),Z6086,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z7295,Z2669,Z2669⟩⟩,⟨⟨Z518,Z3837,Z518,Z518⟩,⟨(R u121 Z1280 121),(R (R Z4867 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6354,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u117 Z2844 117),Z7542,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4031 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1490,(R Z5134 u120 120),Z1490,Z1490⟩,⟨(R Z2263 u60 60),(R Z6626 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3158⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3470,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),Z4582,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,⟨Z2492,Z7071,Z2492,Z2492⟩⟩,⟨⟨(R u4 Z346 4),Z3682,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1157,(R (R Z4794 u14 14) u78 78),Z1157,Z1157⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6154,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2725 53),Z7402,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3882,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1320,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1320,Z1320⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,⟨(R u57 Z2922 57),Z7653,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4104,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1518,Z5207,Z1518,Z1518⟩,⟨(R u124 Z2284 124),(R Z6747 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u111 Z3243 111),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4130 u91 91),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1544,(R Z5273 u120 120),Z1544,Z1544⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z6778 u64 64),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩⟩,⟨⟨(R u68 Z168 68),Z3491,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4678 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1734,Z5802,Z1734,Z1734⟩,⟨(R u104 Z2498 104),Z7084,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3713,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1163,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1163,Z1163⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z7426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3894 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1331,(R (R Z4903 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2149,(R Z6446 u64 64),Z2149,Z2149⟩,⟨(R u121 Z2937 121),(R Z7666 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,Z4188,Z887,Z887⟩,⟨(R u32 Z1562 32),Z5417,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u109 Z2380 109),Z6830,(R u109 Z2380 109),(R u109 Z2380 109)⟩⟩,⟨⟨(R u65 Z212 65),Z3538,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z4741 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1770,Z5970,Z1770,Z1770⟩,⟨Z2581,Z7177,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z427 65),Z3775,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1184 32),(R (R Z4821 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z1963 104),Z6242,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2756 53),Z7454,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1367,(R Z4975 u120 120),Z1367,Z1367⟩,⟨(R Z2188 u122 122),Z6502,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3013 57),Z7743,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3382,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z922,(R Z4298 u120 120),Z922,Z922⟩,⟨(R (R Z1601 u91 91) u96 96),Z5557,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z6916 u64 64),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩⟩,⟨⟨Z277,Z3593,Z277,Z277⟩,⟨Z1105,(R (R Z4761 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1817,Z6038,Z1817,Z1817⟩,⟨Z2645,Z7229,Z2645,Z2645⟩⟩,⟨⟨Z490,Z3808,Z490,Z490⟩,⟨(R u57 Z1239 57),(R (R Z4853 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6309,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u53 Z2807 53),Z7502,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4014 u14 14) u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1471,Z5066,Z1471,Z1471⟩,⟨Z2230,Z6562,Z2230,Z2230⟩,⟨(R u124 Z3096 124),(R Z7845 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3428,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z973 4),Z4414,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5710,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u111 Z2481 111),(R Z7000 u64 64),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z327,Z3641,Z327,Z327⟩,⟨Z1125,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1125,Z1125⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6110,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R Z2690 u60 60),(R Z7306 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z543 u91 91),Z3866,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1302,(R (R Z4874 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2866,(R Z7587 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R u111 Z746 111),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R Z1499 u125 125),(R Z5153 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2268 u60 60),Z6674,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u111 Z3256 111),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z4145,Z811,Z811⟩,⟨(R (R Z1550 u78 78) u96 96),Z5333,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6785,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3498,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1743,Z5838,Z1743,Z1743⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7119,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3726,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1167,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z6193,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2740 117),Z7434,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3976 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1339 u122 122),Z4920,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2160,Z6458,Z2160,Z2160⟩,⟨(R u121 Z2944 121),(R Z7687 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R Z4238 u120 120),Z895,Z895⟩,⟨Z1566,(R (R Z5460 u91 91) u120 120),Z1566,Z1566⟩,⟨Z2388,Z6839,Z2388,Z2388⟩⟩,⟨⟨(R u65 Z219 65),Z3566,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,(R (R Z4746 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1782,Z5986,Z1782,Z1782⟩,⟨Z2598,(R Z7187 u64 64),Z2598,Z2598⟩⟩,⟨⟨Z436,Z3782,Z436,Z436⟩,⟨(R u32 Z1197 32),(R (R Z4838 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,⟨(R u53 Z2760 53),Z7461,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z705,(R (R Z3996 u14 14) u78 78),Z705,Z705⟩,⟨(R u32 Z1399 32),Z5007,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2212 u47 47),Z6526,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7759,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3388,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R Z4330 u91 91),Z938,Z938⟩,⟨(R u32 Z1607 32),(R Z5568 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6923,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩⟩,⟨⟨Z289,Z3613,Z289,Z289⟩,⟨Z1113,(R (R Z4766 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1828 4),Z6054,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z7253,Z2659,Z2659⟩⟩,⟨⟨Z500,Z3828,Z500,Z500⟩,⟨(R u57 Z1251 57),(R (R Z4858 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2021 111),Z6318,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2817 53),Z7513,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z733,(R (R Z4024 u14 14) u78 78),Z733,Z733⟩,⟨Z1475,(R Z5090 u91 91),Z1475,Z1475⟩,⟨Z2239,Z6570,Z2239,Z2239⟩,(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3443,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z982 4),Z4517,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1680,(R Z5739 u120 120),Z1680,Z1680⟩,⟨(R u111 (R u104 Z2485 104) 111),(R Z7033 u64 64),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩⟩,⟨⟨Z332,Z3647,Z332,Z332⟩,⟨Z1129,(R (R Z4785 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u53 Z1883 53),Z6126,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u124 Z2706 124),(R Z7361 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1311,Z1311⟩,⟨(R u121 Z2117 121),Z6394,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7634,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4044 u14 14) u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 Z1504 32),Z5164,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2274 124),(R Z6698 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3296 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4165,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1554 32),(R Z5378 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2359,(R Z6792 u64 64),Z2359,Z2359⟩⟩,⟨⟨(R u1 Z176 1),Z3505,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),Z4730,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1752,Z5856,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7132,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3732,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1176,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1176,Z1176⟩,⟨(R Z1950 u40 40),Z6206,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2745 117),(R Z7443 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3981 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1349,Z4950,Z1349,Z1349⟩,⟨Z2173,Z6478,Z2173,Z2173⟩,⟨(R u57 Z2953 57),Z7703,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,(R Z4254 u91 91),Z903,Z903⟩,⟨Z1571,(R Z5493 u91 91),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2429 109) 111),(R Z6877 u64 64),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩⟩,⟨⟨(R Z250 u14 14),Z3574,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1093,(R (R Z4751 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1790,Z5998,Z1790,Z1790⟩,⟨Z2609,Z7193,Z2609,Z2609⟩⟩,⟨⟨(R Z462 u14 14),Z3789,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1209,(R (R Z4843 u14 14) u78 78),Z1209,Z1209⟩,⟨(R (R Z1998 u40 40) u47 47),Z6274,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2784 117),Z7472,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z710,(R (R Z4005 u14 14) u78 78),Z710,Z710⟩,⟨(R u124 Z1435 124),Z5028,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2219,Z6537,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7771,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R Z4362 u91 91),Z950,Z950⟩,⟨(R u32 Z1612 32),(R Z5582 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2447 111),Z6937,(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨Z303,Z3619,Z303,Z303⟩,⟨Z1117,(R (R Z4770 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1848 68),Z6070,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z7277 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z514,Z3832,Z514,Z514⟩,⟨(R u121 Z1270 121),(R (R Z4863 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2071 104),Z6342,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u53 Z2821 53),(R Z7530 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z737,(R (R Z4028 u14 14) u78 78),Z737,Z737⟩,⟨Z1481,Z5114,Z1481,Z1481⟩,⟨Z2246,Z6610,Z2246,Z2246⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3465,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z4566,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1698 65),Z5769,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u104 Z2489 104) 111),(R Z7067 u64 64),(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨(R u4 Z339 4),Z3675,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1146,(R (R Z4790 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6138,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2722 53),(R Z7397 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3879,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6409,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z7643,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4048 u14 14) u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1511 32),Z5186,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u124 Z2280 124),Z6721,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z4174 u120 120),Z859,Z859⟩,⟨(R u32 Z1558 32),Z5401,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u109 Z2375 109),Z6821,(R u109 Z2375 109),(R u109 Z2375 109)⟩⟩,⟨⟨(R u65 Z202 65),Z3530,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1762,Z5954,Z1762,Z1762⟩,⟨Z2560,Z7140,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z418 65),Z3760,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1180,(R (R Z4816 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1955,(R Z6229 u64 64),Z1955,Z1955⟩,⟨(R (R u117 Z2752 117) u125 125),Z7448,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z637,(R (R Z3985 u14 14) u78 78),Z637,Z637⟩,⟨Z1363,Z4967,Z1363,Z1363⟩,⟨(R Z2183 u122 122),(R Z6491 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2999,Z7736,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3373,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,Z4290,Z914,Z914⟩,⟨Z1594,Z5531,Z1594,Z1594⟩,⟨(R u111 Z2434 111),Z6902,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z264,Z3581,Z264,Z264⟩,⟨Z1101,(R (R Z4756 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1813,Z6022,Z1813,Z1813⟩,⟨Z2623,(R Z7201 u64 64),Z2623,Z2623⟩⟩,⟨⟨Z476,Z3797,Z476,Z476⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4848 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6294,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u117 Z2788 117),Z7484,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z717,(R (R Z4009 u14 14) u78 78),Z717,Z717⟩,⟨Z1450,Z5046,Z1450,Z1450⟩,⟨Z2223,Z6549,Z2223,Z2223⟩,⟨(R u124 Z3086 124),(R Z7790 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z967 u91 91),Z4398,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1620 32),Z5687,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6973,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z310,Z3633,Z310,Z310⟩,⟨Z1121,(R (R Z4775 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6094,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2670,Z7296,Z2670,Z2670⟩⟩,⟨⟨Z523,Z3839,Z523,Z523⟩,⟨(R Z1282 u91 91),(R (R Z4869 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6358,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u117 Z2845 117),Z7567,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4032 u14 14) u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R Z1495 u125 125),Z5137,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2264,Z6634,Z2264,Z2264⟩,Z3177⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3471,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R Z4605 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1713,(R Z5779 u120 120),Z1713,Z1713⟩,⟨(R u104 Z2494 104),Z7072,(R u104 Z2494 104),(R u104 Z2494 104)⟩⟩,⟨⟨(R u4 Z351 4),Z3683,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1158,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1158,Z1158⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z7413,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,(R (R Z4896 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2137,Z6422,Z2137,Z2137⟩,⟨(R u57 Z2927 57),Z7655,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4118,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1525 u14 14),(R Z5208 u91 91),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u124 Z2285 124),Z6749,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3244,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4134,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5294 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6781,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩⟩,⟨⟨(R u68 Z169 68),Z3493,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),Z4686,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,(R Z5803 u120 120),Z1735,Z1735⟩,⟨Z2499,Z7086,Z2499,Z2499⟩⟩,⟨⟨(R u68 Z371 68),Z3718,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1164,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1164,Z1164⟩,⟨Z1942,Z6182,Z1942,Z1942⟩,⟨(R u53 Z2736 53),Z7427,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3973 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1336 u122 122),Z4909,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R Z7672 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z888,(R Z4196 u91 91),Z888,Z888⟩,⟨(R u32 Z1563 32),(R Z5429 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u109 Z2382 109),Z6831,(R u109 Z2382 109),(R u109 Z2382 109)⟩⟩,⟨⟨(R u65 Z213 65),Z3539,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R Z4742 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1773,Z5974,Z1773,Z1773⟩,⟨Z2582,Z7178,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z428 65),Z3776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1186,Z1186⟩,⟨(R u104 Z1964 104),Z6246,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2757 53),Z7456,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1394,Z4977,Z1394,Z1394⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z7744,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3384,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,Z4306,Z926,Z926⟩,⟨(R (R Z1602 u91 91) u96 96),Z5558,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6917,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3594,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1107,(R (R Z4762 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨Z2646,(R Z7237 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R Z491 u78 78),Z3823,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4854 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2013 104),Z6310,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2808 53),Z7503,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4015 u14 14) u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1472,Z5072,Z1472,Z1472⟩,⟨(R u111 Z2233 111),(R Z6565 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3430,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),Z4477,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5713 u120 120),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u111 (R u104 Z2482 104) 111),(R Z7008 u64 64),(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩⟩,⟨⟨Z328,Z3642,Z328,Z328⟩,⟨Z1126,(R (R Z4782 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u68 Z1864 68),Z6114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2694 124),Z7334,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z544 u91 91),Z3868,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1305,(R (R Z4875 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u57 Z2097 57),Z6374,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7596 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4041 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1500,Z5156,Z1500,Z1500⟩,⟨Z2269,Z6682,Z2269,Z2269⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u111 Z3257 111),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4149,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),Z5334,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6786,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3500,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R Z4713 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1744,(R Z5839 u120 120),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7120,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3727,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1169,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1169,Z1169⟩,⟨(R Z1947 u40 40),Z6194,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2741 117),Z7435,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3977 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1340 u122 122),Z4935,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2163,Z6462,Z2163,Z2163⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),Z7688,(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z4246,Z897,Z897⟩,⟨Z1567,(R Z5476 u91 91),Z1567,Z1567⟩,⟨Z2391,Z6841,Z2391,Z2391⟩⟩,⟨⟨Z225,Z3568,Z225,Z225⟩,⟨Z1087,(R (R (R Z4747 u14 14) u78 78) u120 120),Z1087,Z1087⟩,⟨Z1787,Z5989,Z1787,Z1787⟩,⟨Z2602,Z7190,Z2602,Z2602⟩⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,⟨(R u32 Z1200 32),(R (R Z4839 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1970,Z6258,Z1970,Z1970⟩,⟨(R u53 Z2761 53),Z7463,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z706,(R (R Z4001 u14 14) u78 78),Z706,Z706⟩,⟨(R u32 Z1400 32),Z5014,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2214 u47 47),(R Z6530 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7762 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3390,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R Z4334 u91 91),Z940,Z940⟩,⟨(R u32 Z1608 32),Z5570,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2444 111),(R Z6931 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z291,Z3614,Z291,Z291⟩,⟨Z1114,(R (R Z4767 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1833 4),Z6058,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z7256 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,⟨(R u57 Z1253 57),(R (R Z4859 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2058 104),Z6322,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2818 53),Z7514,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z734,(R (R Z4025 u14 14) u78 78),Z734,Z734⟩,⟨Z1476,(R Z5092 u91 91),Z1476,Z1476⟩,⟨Z2242,Z6594,Z2242,Z2242⟩,(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3445,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z984 4),Z4529,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),(R Z5743 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2486 111),Z7038,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨Z333,Z3649,Z333,Z333⟩,⟨Z1134,(R (R Z4787 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u53 Z1887 53),Z6129,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u124 Z2707 124),Z7365,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1313,(R (R Z4887 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u121 Z2119 121),(R Z6398 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7638,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4045 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1505,(R Z5174 u120 120),Z1505,Z1505⟩,⟨(R u124 Z2276 124),(R Z6710 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z3302 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4166,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1555 32),Z5388,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2360,Z6799,Z2360,Z2360⟩⟩,⟨⟨(R u1 Z180 1),Z3506,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),(R (R Z4733 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1755,(R Z5859 u120 120),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7133,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1177,Z1177⟩,⟨(R u104 Z1951 104),Z6214,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2747 117),Z7444,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z599,(R (R Z3982 u14 14) u78 78),Z599,Z599⟩,⟨Z1355,Z4951,Z1355,Z1355⟩,⟨Z2175,Z6486,Z2175,Z2175⟩,⟨(R u57 Z2954 57),(R Z7704 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R Z4256 u91 91),Z908,Z908⟩,⟨Z1572,(R Z5494 u91 91),Z1572,Z1572⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z6883 u64 64),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩⟩,⟨⟨Z251,Z3575,Z251,Z251⟩,⟨Z1097,(R (R Z4752 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1791,Z6002,Z1791,Z1791⟩,⟨(R Z2610 u122 122),Z7195,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z464,Z3793,Z464,Z464⟩,⟨Z1211,(R (R Z4844 u14 14) u78 78),Z1211,Z1211⟩,⟨(R (R Z2001 u40 40) u47 47),Z6278,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2785 117),(R Z7473 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z711,(R (R Z4006 u14 14) u78 78),Z711,Z711⟩,⟨(R u124 Z1436 124),(R Z5038 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2220 111),Z6538,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3083 124),Z7772,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R Z4365 u91 91),Z956,Z956⟩,⟨(R u32 Z1614 32),Z5586,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2452 111),Z6939,(R u111 Z2452 111),(R u111 Z2452 111)⟩⟩,⟨⟨Z304,Z3620,Z304,Z304⟩,⟨Z1118,(R (R Z4772 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6074,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2666,(R Z7289 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z515,Z3833,Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z6346 u64 64),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u53 Z2822 53),(R Z7538 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4029 u14 14) u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1485,Z5129,Z1485,Z1485⟩,⟨Z2247,Z6614,Z2247,Z2247⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3467,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z990 4),(R Z4573 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),(R Z5770 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2490 111),Z7068,(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3677,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1151,(R (R Z4792 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u117 Z1907 117),Z6142,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2723 53),Z7400,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1317,(R (R Z4892 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6410,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2918 57),(R Z7651 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4061 u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1513 32),Z5196,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2281,(R Z6730 u64 64),Z2281,Z2281⟩,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4182,Z864,Z864⟩,⟨(R u32 Z1559 32),(R Z5404 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u109 Z2376 109),Z6822,(R u109 Z2376 109),(R u109 Z2376 109)⟩⟩,⟨⟨(R u65 Z206 65),Z3531,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R Z4737 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1763,Z5958,Z1763,Z1763⟩,⟨Z2575,Z7141,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z421 65),Z3761,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1181,(R (R Z4817 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1959,(R Z6230 u64 64),Z1959,Z1959⟩,⟨Z2753,Z7449,Z2753,Z2753⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z3986 u14 14) u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1364,Z4969,Z1364,Z1364⟩,⟨(R Z2185 u122 122),Z6493,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3010 57),Z7737,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3375,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z915,Z4292,Z915,Z915⟩,⟨Z1595,Z5542,Z1595,Z1595⟩,⟨(R u111 Z2435 111),Z6905,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z270,Z3586,Z270,Z270⟩,⟨Z1102,(R (R Z4757 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1814,(R Z6026 u64 64),Z1814,Z1814⟩,⟨Z2634,(R Z7226 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z482,Z3799,Z482,Z482⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4849 u14 14) u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u104 Z2009 104),Z6298,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2789 117),(R Z7485 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z719,(R (R Z4010 u14 14) u78 78),Z719,Z719⟩,⟨Z1455,(R Z5052 u120 120),Z1455,Z1455⟩,⟨Z2224,Z6550,Z2224,Z2224⟩,⟨(R u124 Z3087 124),(R Z7793 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3424,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z968 u91 91),Z4402,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1623 32),Z5688,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6981 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨Z317,Z3635,Z317,Z317⟩,⟨Z1122,(R (R Z4777 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u68 Z1859 68),(R Z6098 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z7297,Z2672,Z2672⟩⟩,⟨⟨Z526,Z3841,Z526,Z526⟩,⟨Z1288,(R (R Z4870 u14 14) u78 78),Z1288,Z1288⟩,⟨(R (R u104 Z2081 104) u120 120),Z6361,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u117 Z2847 117),Z7576,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z743,(R (R (R Z4033 u14 14) u78 78) u120 120),Z743,Z743⟩,⟨(R Z1496 u125 125),Z5139,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2265 u60 60),Z6638,(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3472,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1723,Z5782,Z1723,Z1723⟩,⟨(R u104 Z2495 104),Z7073,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u68 Z361 68),Z3684,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1160,(R (R Z4797 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6166 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2728 53),Z7423,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,(R (R Z4897 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2143,Z6430,Z2143,Z2143⟩,⟨(R u57 Z2928 57),Z7656,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z780 u14 14),Z4122,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1531,(R Z5221 u91 91),Z1531,Z1531⟩,⟨(R u124 Z2287 124),Z6750,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u111 Z3245 111),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z809 u96 96),Z4141,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1548 u96 96),Z5302,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u109 Z2326 109),Z6783,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u68 Z170 68),Z3495,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1736,(R Z5807 u120 120),Z1736,Z1736⟩,⟨(R u104 Z2500 104),Z7109,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u68 Z372 68),Z3719,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1165,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1165,Z1165⟩,⟨Z1944,Z6186,Z1944,Z1944⟩,⟨(R u117 Z2737 117),Z7429,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3974 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1337 u122 122),Z4911,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2154,Z6453,Z2154,Z2154⟩,⟨(R u121 Z2942 121),(R Z7681 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z4206,Z889,Z889⟩,⟨Z1564,(R Z5430 u91 91),Z1564,Z1564⟩,⟨Z2385,Z6832,Z2385,Z2385⟩⟩,⟨⟨(R u65 Z214 65),Z3540,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R Z4744 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1776,Z5978,Z1776,Z1776⟩,⟨Z2583,Z7179,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z430 65),Z3778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1191 32),(R (R Z4824 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u104 Z1965 104),Z6250,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2758 53),Z7457,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u109 Z645 109),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1395 32),Z4978,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R Z7747 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨Z928,Z4310,Z928,Z928⟩,⟨(R Z1603 u96 96),Z5566,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6920,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3596,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1108,(R (R Z4763 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u4 Z1822 4),Z6046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,(R Z7247 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R Z492 u78 78),Z3826,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2014 111),Z6313,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2809 53),Z7510,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4016 u14 14) u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1473,Z5081,Z1473,Z1473⟩,⟨(R u111 Z2234 111),(R Z6566 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3439,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R Z4498 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R u111 Z2483 111),(R Z7021 u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩⟩,⟨⟨Z329,Z3644,Z329,Z329⟩,⟨Z1127,(R (R Z4783 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u124 Z2700 124),(R Z7342 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z545 u91 91),Z3873,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1309,(R (R Z4883 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u121 Z2112 121),Z6382,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2881 u64 64),(R Z7604 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z748,(R (R Z4042 u14 14) u78 78),Z748,Z748⟩,⟨(R u32 Z1501 32),Z5158,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2270,(R Z6686 u64 64),Z2270,Z2270⟩,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3259 u125 125),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4150,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5339,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6788,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u68 Z174 68),Z3501,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4714 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1746,Z5852,Z1746,Z1746⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7128,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3729,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1172,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1172,Z1172⟩,⟨(R Z1948 u40 40),Z6198,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2742 117),Z7439,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3978 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1346,Z4936,Z1346,Z1346⟩,⟨Z2164,Z6466,Z2164,Z2164⟩,⟨(R u57 Z2951 57),(R Z7696 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4250,Z899,Z899⟩,⟨Z1568,(R (R Z5477 u91 91) u120 120),Z1568,Z1568⟩,⟨(R Z2400 u78 78),(R Z6847 u64 64),(R Z2400 u78 78),(R Z2400 u78 78)⟩⟩,⟨⟨Z228,Z3570,Z228,Z228⟩,⟨Z1088,(R (R Z4749 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨(R Z2607 u122 122),Z7191,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z456,Z3784,Z456,Z456⟩,⟨(R u32 Z1202 32),(R (R Z4840 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1975,Z6262,Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z7466,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z707,(R (R Z4002 u14 14) u78 78),Z707,Z707⟩,⟨(R u32 Z1406 32),(R Z5017 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2215 u47 47),Z6533,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3036 121),(R Z7765 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3412,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,(R Z4346 u91 91),Z941,Z941⟩,⟨(R u32 Z1609 32),Z5571,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2445 111),Z6934,(R u111 Z2445 111),(R u111 Z2445 111)⟩⟩,⟨⟨Z301,Z3615,Z301,Z301⟩,⟨Z1115,(R (R Z4768 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u4 Z1834 4),Z6061,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z7260,Z2661,Z2661⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨(R u57 Z1254 57),(R (R Z4861 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 Z2060 104),Z6330,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2819 53),Z7520,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u111 Z735 111),(R (R Z4026 u14 14) u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1478,Z5106,Z1478,Z1478⟩,⟨Z2243,(R Z6598 u64 64),Z2243,Z2243⟩,(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3446,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),Z4534,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),Z5746,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2487 111),Z7042,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z334,Z3651,Z334,Z334⟩,⟨Z1135,(R (R Z4788 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 Z1900 117),Z6130,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2715 u120 120),(R Z7369 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1314,(R (R Z4888 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6402,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7641,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z752,(R (R Z4046 u14 14) u78 78),Z752,Z752⟩,⟨Z1507,Z5176,Z1507,Z1507⟩,⟨(R u124 Z2278 124),Z6716,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3314 u96 96) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4170,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1556 32),Z5397,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2362,Z6801,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z186 1),Z3527,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),(R (R Z4734 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1760,(R Z5865 u120 120),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3758,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1178,(R (R Z4814 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u104 Z1952 104),Z6218,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2748 117),Z7445,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z3983 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1358,(R Z4952 u91 91),Z1358,Z1358⟩,⟨Z2177,(R Z6489 u64 64),Z2177,Z2177⟩,⟨(R u57 Z2955 57),(R Z7732 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,Z4266,Z911,Z911⟩,⟨Z1573,(R Z5508 u91 91),Z1573,Z1573⟩,⟨(R u111 (R u109 Z2431 109) 111),(R Z6900 u64 64),(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩⟩,⟨⟨(R Z253 u14 14),Z3577,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1098,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1098,Z1098⟩,⟨Z1803,Z6010,Z1803,Z1803⟩,⟨(R Z2611 u122 122),Z7197,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z465 u14 14),Z3794,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1229 u96 96),(R (R (R Z4845 u14 14) u78 78) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z2004 104),Z6286,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2786 117),Z7479,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z713,(R (R Z4007 u14 14) u78 78),Z713,Z713⟩,⟨(R (R Z1441 u91 91) u96 96),Z5040,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2221 111),Z6541,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 Z3084 124),(R Z7781 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),Z4374,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1617 32),Z5665,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2454,(R Z6945 u64 64),Z2454,Z2454⟩⟩,⟨⟨Z306,Z3625,Z306,Z306⟩,⟨Z1119,(R (R Z4773 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u68 Z1853 68),Z6082,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R Z7292 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z517,Z3835,Z517,Z517⟩,⟨(R u121 Z1279 121),(R (R Z4866 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2078 104),Z6350,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2843 117),Z7541,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z739,(R (R Z4030 u14 14) u78 78),Z739,Z739⟩,⟨Z1487,Z5131,Z1487,Z1487⟩,⟨Z2253,Z6622,Z2253,Z2253⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3469,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R Z4574 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,(R Z5775 u120 120),Z1706,Z1706⟩,⟨(R u104 Z2491 104),Z7070,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u4 Z345 4),Z3680,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1153,(R (R Z4793 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u117 Z1909 117),Z6150,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z7401,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1319,(R (R Z4893 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6414,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2920 57),Z7652,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u32 Z768 32),Z4102,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1515 32),Z5199,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u124 Z2282 124),Z6733,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4185,Z882,Z882⟩,⟨(R u32 Z1560 32),Z5407,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u109 Z2377 109),(R Z6828 u64 64),(R u109 Z2377 109),(R u109 Z2377 109)⟩⟩,⟨⟨(R u65 Z207 65),Z3533,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z4739 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1764,Z5962,Z1764,Z1764⟩,⟨Z2576,Z7173,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z422 65),Z3762,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R (R Z4819 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u104 Z1961 104),Z6234,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2754 53),(R Z7452 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z639,(R (R Z3987 u14 14) u78 78),Z639,Z639⟩,⟨Z1365,Z4970,Z1365,Z1365⟩,⟨(R Z2186 u122 122),Z6494,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3011 57),Z7739,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3376,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,Z4296,Z916,Z916⟩,⟨Z1599,(R Z5547 u120 120),Z1599,Z1599⟩,⟨(R u111 Z2436 111),Z6906,(R u111 Z2436 111),(R u111 Z2436 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3589,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1103,(R (R Z4758 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨Z2635,Z7227,Z2635,Z2635⟩⟩,⟨⟨(R Z487 u78 78),Z3803,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4850 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u104 Z2010 104),Z6302,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2805 u120 120),(R Z7488 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z722,(R (R Z4012 u14 14) u78 78),Z722,Z722⟩,⟨Z1469,(R Z5053 u120 120),Z1469,Z1469⟩,⟨Z2225,Z6553,Z2225,Z2225⟩,⟨(R u124 Z3088 124),(R Z7802 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3425,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z969 u91 91),(R Z4406 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5689 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z6991 u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z321,Z3637,Z321,Z321⟩,⟨Z1123,(R (R Z4778 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u68 Z1860 68),Z6102,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z7298,Z2673,Z2673⟩⟩,⟨⟨(R Z540 u91 91),Z3854,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1299,(R (R Z4871 u14 14) u78 78),Z1299,Z1299⟩,⟨(R (R u104 Z2082 104) u120 120),Z6362,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u117 Z2848 117),(R Z7577 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u111 Z744 111),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R Z1497 u125 125),Z5141,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2266 u60 60),Z6646,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3488,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1726,(R Z5785 u120 120),Z1726,Z1726⟩,⟨Z2496,Z7077,Z2496,Z2496⟩⟩,⟨⟨(R u68 Z365 68),Z3686,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1161,(R (R Z4798 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6170,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2729 53),Z7424,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z569,Z3885,Z569,Z569⟩,⟨Z1326,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1326,Z1326⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u57 Z2929 57),Z7658,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4126,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1533,Z5233,Z1533,Z1533⟩,⟨Z2290,(R Z6763 u64 64),Z2290,Z2290⟩,(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39664 ok39664)
