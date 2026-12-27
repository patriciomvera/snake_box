import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 1130525561790906382) (lf 90117)) (node (lf 1351717) (lf 837764097751072812) (lf 8560280120191559106574) (lf 1351717)) (node (lf 55531042086981) (lf 1144046255204073479) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038111) (lf 9371864822732938641460) (lf 14967038111) (lf 14967038111))) (node (node (lf 1646725) (lf 3440943) (lf 120952923586592) (lf 1646725)) (node (lf 24741897609229) (lf 918833288956182580) (lf 7674701301061115166742) (lf 24741897609229)) (node (lf 51132458688581) (lf 112160789921868) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282160193960348811304) (lf 9371927874227233570870) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14026940557) (lf 3424599) (lf 1022424880169648188) (lf 14026940557)) (node (lf 12282388643) (lf 1080966174210916410) (lf 936857579513495584) (lf 12282388643)) (node (lf 14027448525) (lf 819749696892747820) (lf 14027448525) (lf 14027448525)) (node (lf 7449731119) (lf 1144026463994544204) (lf 7449731119) (lf 7449731119))) (node (node (lf 1270064574753816586) (lf 3539325) (lf 6125057699778824273932) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 131950455947348) (lf 7674728336952530599984) (lf 9224227824150619963546)) (node (lf 9076798002144061571222) (lf 1035930175722176558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 8855473100950141190230) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1204359) (lf 3260685) (lf 1044959918052671508) (lf 1204359)) (node (lf 810742502000967812) (lf 1035922481355735084) (lf 738671706507608084) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1035922482899238956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 122060556402896) (lf 9371909858729212428340) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10403029131) (lf 3309881) (lf 1022438072698765348) (lf 10403029131)) (node (lf 130304007577765) (lf 1135006070465789957) (lf 990876586591322138) (lf 130304007577765)) (node (lf 114912724082829) (lf 119857371365460) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 8855355991966666555450) (lf 811083) (lf 811083))) (node (node (lf 12013756563) (lf 3244383) (lf 1022431477373730878) (lf 12013756563)) (node (lf 99517816152213) (lf 981896877879017548) (lf 8191102056431446442020) (lf 99517816152213)) (node (lf 6107603027) (lf 8043699245025388494892) (lf 6107603027) (lf 6107603027)) (node (lf 111225344864161882050265136) (lf 9298239989218691383372) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403094669) (lf 9060515845) (lf 882782497342423052) (lf 10403094669)) (node (lf 12685107373) (lf 1080981565829988357) (lf 936856480001851448) (lf 12685107373)) (node (lf 1794139) (lf 1144027563506122798) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1144040757645852772) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1220741) (lf 3277079) (lf 1022425977131155478) (lf 1220741)) (node (lf 1035927981061849222) (lf 112159112134702) (lf 8117423157731438084116) (lf 1035927981061849222)) (node (lf 5973352521) (lf 819754098831573044) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 8486340043499488362550) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758472331) (lf 3195205) (lf 1130525563401519142) (lf 13758472331)) (node (lf 34637770711055) (lf 963870384741597238) (lf 936839987327189024) (lf 34637770711055)) (node (lf 44535523139599) (lf 1144034162723766362) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056395) (lf 8486466146488078221370) (lf 2056395) (lf 2056395))) (node (node (lf 10256777044238889312262) (lf 3228009) (lf 999920070199853148) (lf 10256777044238889312262)) (node (lf 65425170161703) (lf 113258758045774) (lf 792724797640802342) (lf 65425170161703)) (node (lf 102762974726248130400632900) (lf 8855401020266358947884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 1035941170838798414) (lf 974931) (lf 974931))) (node (node (lf 105014032031895) (lf 112160790339660) (lf 7674521152677973508110) (lf 105014032031895)) (node (lf 12819325111) (lf 1080983766396960858) (lf 7674737351848366751806) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 138546787418158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 1022413881831981068) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204805) (lf 3227941) (lf 1022431474957811738) (lf 204805)) (node (lf 15637749925) (lf 126452763508782) (lf 6125057705276382412822) (lf 15637749925)) (node (lf 5167996939) (lf 981884784928833590) (lf 5167996939) (lf 5167996939)) (node (lf 131407277777063) (lf 9298086854736732602422) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927828394254614662) (lf 3440975) (lf 138001326243896) (lf 927828394254614662)) (node (lf 16174686381) (lf 918836587491065914) (lf 120952453529632) (lf 16174686381)) (node (lf 122609439695047) (lf 94564711252012) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177933) (lf 9298239979323086733370) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 3391859) (lf 8559955859918876213260) (lf 3825410071)) (node (lf 1405154423445291048) (lf 1144027563976278094) (lf 7674728331454972461094) (lf 1405154423445291048)) (node (lf 65426780905495) (lf 98961684070446) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056371) (lf 1135026961187029076) (lf 2056371) (lf 2056371))) (node (node (lf 19327623192) (lf 131951999451141) (lf 7010510423617259749390) (lf 19327623192)) (node (lf 1540272) (lf 139646903238756) (lf 1540272) (lf 1540272)) (node (lf 16980353229) (lf 7527109350565335220276) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 1022407284896333838) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 1022407285298987028) (lf 286727)) (node (lf 29140078370853) (lf 94563637493765) (lf 738671705165398036) (lf 29140078370853)) (node (lf 97926681115943860034904068) (lf 1144052852273938439) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122610245099727) (lf 9298086853637220974644) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1384601) (lf 3375413) (lf 1022408385884373028) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 98964972666932) (lf 8560181045397803286550) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 1035940075085283404) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 1144014369366769718) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812111379) (lf 3227993) (lf 936852083230507068) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1144016568389681157) (lf 990906273405468704) (lf 6863008549520194945170)) (node (lf 16174948559) (lf 7527109346167288709164) (lf 16174948559) (lf 16174948559)) (node (lf 17114718439) (lf 9298122895628379537484) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698143899) (lf 3441023) (lf 8117306059743079727116) (lf 14698143899)) (node (lf 33539064504365) (lf 139646433132549) (lf 8560181059691454447664) (lf 33539064504365)) (node (lf 1777753) (lf 927853678659469358) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 9372026971011221946454) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3244303) (lf 1022408384944848918) (lf 1335435)) (node (lf 56628540203047) (lf 1135001673023848492) (lf 7010510426915794632724) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 98966650126382) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14899937488) (lf 9371927873127721943092) (lf 14899937488) (lf 14899937488))) (node (node (lf 11476787339) (lf 3440955) (lf 124805710282790) (lf 11476787339)) (node (lf 130304812884133) (lf 1144013270325116980) (lf 7674737332057157451802) (lf 130304812884133)) (node (lf 114912724033677) (lf 138549069316180) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 8486430117691059191866) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46732801122323) (lf 3391845) (lf 1022425980218163268) (lf 46732801122323)) (node (lf 1098981675319574676) (lf 1035940071326973957) (lf 855774093315080228) (lf 1098981675319574676)) (node (lf 14698602707) (lf 9371864818334892130348) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 1035941170838667342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832328845) (lf 139647037456389) (lf 8117423153333391573004) (lf 14832328845)) (node (lf 16980091061) (lf 1135024762768031830) (lf 936857579513495608) (lf 16980091061)) (node (lf 51133398212635) (lf 131948912214062) (lf 51133398212635) (lf 51133398212635)) (node (lf 16510779624) (lf 9298240003512342544486) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 122887) (lf 3244315) (lf 1022439171270885398) (lf 122887)) (node (lf 3825541159) (lf 5637521413) (lf 8560181044298291658772) (lf 3825541159)) (node (lf 14027399367) (lf 98966650388532) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 7600977392753112088630) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758734477) (lf 3342661) (lf 1022424879364341808) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 100062269456389) (lf 96760781733920) (lf 91277957943850287122169870)) (node (lf 52232238784527) (lf 139648580960356) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 981886980059775034) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3359083) (lf 639588115048153100) (lf 100615985488019)) (node (lf 100617327796375) (lf 981897977524863054) (lf 8191147093527231856678) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 8855419034664868462636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 9298239990318203011150) (lf 679987) (lf 679987))) (node (node (lf 122608365592731) (lf 10604290132) (lf 792711602964267022) (lf 122608365592731)) (node (lf 17114325175) (lf 1144034161046044762) (lf 8117459212916736180292) (lf 17114325175)) (node (lf 1810525) (lf 1144040757645852718) (lf 1810525) (lf 1810525)) (node (lf 8389500989) (lf 1022424876948422668) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 335889) (lf 3211559) (lf 1044959918455324698) (lf 335889)) (node (lf 3020251171) (lf 131950321729582) (lf 747680005273993238) (lf 3020251171)) (node (lf 13893214411) (lf 1135007172259708982) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394278) (lf 1080963973643927606) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473615) (lf 3211601) (lf 124807857881144) (lf 3288473615)) (node (lf 1080961228892078224) (lf 102260219002885) (lf 891816085010481184) (lf 1080961228892078224)) (node (lf 8781587041621250719886) (lf 6715425585324827770924) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906480301) (lf 7896134317226884448332) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 3539315) (lf 7969669056758351577100) (lf 5972893717)) (node (lf 1531963) (lf 117656804573268) (lf 8117459196424061763622) (lf 1531963)) (node (lf 122610110882003) (lf 1135006070465789998) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 1080990361923141716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1335331) (lf 138549069316101) (lf 8117360104038119899150) (lf 1335331)) (node (lf 13624713411) (lf 1080990363466727526) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8043618184630142189620) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 124804099670030) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 846758100450377748) (lf 286739)) (node (lf 88253503491431971867082756) (lf 963864887317676076) (lf 846758097832902676) (lf 88253503491431971867082756)) (node (lf 112163609419908) (lf 819749700785061932) (lf 112163609419908) (lf 112163609419908)) (node (lf 140202699579599) (lf 98962758074420) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1138699) (lf 3522869) (lf 124805576065060) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 98962757812229) (lf 792718200034033690) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 113260301549646) (lf 59928551661581) (lf 59928551661581)) (node (lf 893027) (lf 9372026953419035902006) (lf 893027) (lf 893027))) (node (node (lf 5570224147) (lf 3359067) (lf 990895278759051324) (lf 5570224147)) (node (lf 33538930286629) (lf 927853682350473292) (lf 999920069864292384) (lf 33538930286629)) (node (lf 16174948557) (lf 837764095402262572) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 8855419052257054507084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698111115) (lf 3211649) (lf 7969741114352389636108) (lf 14698111115)) (node (lf 1423171021246464044) (lf 981902372551442437) (lf 8191345257408394657840) (lf 1423171021246464044)) (node (lf 1549287205854838808) (lf 112156897542190) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2023655) (lf 1144034160576069722) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3178773) (lf 124804636540950) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1144008871808172039) (lf 8191147083631627206676) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 10603888686) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1144013269855141940) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3195197) (lf 1022421580158320678) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 837769595309211702) (lf 792723697592205344) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1035945572643422294) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 963872580610719802) (lf 1941707) (lf 1941707))) (node (node (lf 10182981059645284720644) (lf 3539301) (lf 1022439174357893188) (lf 10182981059645284720644)) (node (lf 1499191) (lf 1135019264605519877) (lf 8117414159328276348964) (lf 1499191)) (node (lf 14698569875) (lf 981879282807242796) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 963883576666538062) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832607381) (lf 98966650789940) (lf 8560226075896518934540) (lf 14832607381)) (node (lf 12685058221) (lf 1144031962157006934) (lf 999920069864292408) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 1135024762163740718) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16376463576) (lf 138001326563388) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 1171591) (lf 3244321) (lf 1022407285701640218) (lf 1171591)) (node (lf 7046766629) (lf 117656804573230) (lf 8117261029244364079126) (lf 7046766629)) (node (lf 14564270277) (lf 1035926880945750068) (lf 14564270277) (lf 14564270277)) (node (lf 65427989127239) (lf 918834386253217846) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9961593089371192508422) (lf 3260743) (lf 1022431476434206768) (lf 9961593089371192508422)) (node (lf 26941189365777) (lf 1080963973643681797) (lf 990888681219162144) (lf 26941189365777)) (node (lf 100949364644900102929465358) (lf 1135039058096914544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 9371927876426256826426) (lf 7584194605) (lf 7584194605))) (node (node (lf 6715326495144419672198) (lf 3506539) (lf 8117206980551277395980) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 1035941170838618117) (lf 990883183661088806) (lf 1107989974220161190)) (node (lf 52232775721031) (lf 1135001672419672108) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 117654455763028) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592719) (lf 117658348478550) (lf 972855590743441422) (lf 122608365592719)) (node (lf 140200551866527) (lf 126452897726564) (lf 8560226106682844512324) (lf 140200551866527)) (node (lf 68725718556749) (lf 6863008549512073887796) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703804) (lf 1022435872064864268) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1106053) (lf 3326247) (lf 15234170912) (lf 1106053)) (node (lf 3959775243) (lf 138547525812270) (lf 792716001547780118) (lf 3959775243)) (node (lf 13893198019) (lf 102265185271866) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 8486466144289054965814) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3375445) (lf 120952923586616) (lf 5435957261)) (node (lf 3557187619) (lf 963872583899070522) (lf 882809985133166624) (lf 3557187619)) (node (lf 1712209) (lf 7896017206044386557996) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 9298086866831360507980) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 3187075) (lf 792710503452639244) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 6711574533) (lf 8191345251910836518950) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 1080963973643681838) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 1144046255204073556) (lf 8389566517) (lf 8389566517))) (node (node (lf 2886000675) (lf 139648581034110) (lf 7674692289463813898254) (lf 2886000675)) (node (lf 14161633475) (lf 1144040757645852677) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 9371783757939645825076) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523849841) (lf 1130506870092955662) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1022425976996937748) (lf 1204357)) (node (lf 99517413531813) (lf 94566926286892) (lf 990873288056242196) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 94568603877420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967087321) (lf 1144013269855010868) (lf 14967087321) (lf 14967087321))) (node (node (lf 5033271307) (lf 3178809) (lf 1022424878559035428) (lf 5033271307)) (node (lf 97318390292621) (lf 1035926879268028468) (lf 792718200571035674) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 1080977170870698062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909411) (lf 7896125300132025040954) (lf 909411) (lf 909411))) (node (node (lf 14161191059) (lf 3490139) (lf 1044938474623098940) (lf 14161191059)) (node (lf 64324987297813) (lf 112159246417996) (lf 7010510435711887654948) (lf 64324987297813)) (node (lf 16174948497) (lf 9371783753541599313964) (lf 16174948497) (lf 16174948497)) (node (lf 7584161873) (lf 1144026463994675276) (lf 7584161873) (lf 7584161873))) (node (node (lf 102815008776331) (lf 98964972404743) (lf 8117360102938608271372) (lf 102815008776331)) (node (lf 1548475) (lf 117656804687958) (lf 999902477677985848) (lf 1548475)) (node (lf 14564384969) (lf 113255335444526) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 9298239996915272777818) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 172037) (lf 3326229) (lf 1130506870629826582) (lf 172037)) (node (lf 819747502366670982) (lf 100064484048942) (lf 990873288056438804) (lf 819747502366670982)) (node (lf 7047028807) (lf 126454441230382) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 9372026952319524274228) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 3424579) (lf 1130512369261789222) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 927841587856785462) (lf 990882084149297184) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 119857371447386) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 1080966172667183162) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 3457383) (lf 1022439174492110918) (lf 1237015)) (node (lf 65425170178103) (lf 1144026464464650316) (lf 7674728330355460833316) (lf 65425170178103)) (node (lf 51133264076869) (lf 1135001672419541036) (lf 51133264076869) (lf 51133264076869)) (node (lf 958563) (lf 8486484171881704013902) (lf 958563) (lf 958563))) (node (node (lf 120958896783508) (lf 100066162434102) (lf 7674512145478718750734) (lf 120958896783508)) (node (lf 34638576148527) (lf 1035947767908483077) (lf 8191291220809935880252) (lf 34638576148527)) (node (lf 104576584825607806998102042) (lf 1135026961187029038) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 1022401787203895308) (lf 1007707) (lf 1007707)))) (node (node (node (lf 139271) (lf 3359011) (lf 1022420479841370138) (lf 139271)) (node (lf 11342766245) (lf 6711263237) (lf 936831191234117654) (lf 11342766245)) (node (lf 15638143177) (lf 837769596852715574) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 9371864823832450269238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 711647915559436422) (lf 3440973) (lf 1022439173015715888) (lf 711647915559436422)) (node (lf 11216124826914795094032) (lf 1135007170581987382) (lf 107756703383584) (lf 11216124826914795094032)) (node (lf 122609573945543) (lf 837764092583591980) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501005) (lf 1144016568390025274) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026205551422750854) (lf 3408241) (lf 6493920523659648335884) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 1135020364117164037) (lf 8560136018197622521894) (lf 9076653868811560468630)) (node (lf 52232641470487) (lf 9298239971626505338924) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023651) (lf 1144031961552699476) (lf 2023651) (lf 2023651))) (node (node (lf 999903581552459918) (lf 10604306532) (lf 6125057700878335901710) (lf 999903581552459918)) (node (lf 12752224432) (lf 138546787418117) (lf 8560226107782356140102) (lf 12752224432)) (node (lf 1810651) (lf 8043600170231632674868) (lf 1810651) (lf 1810651)) (node (lf 2089087) (lf 1022398488803180558) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3457325) (lf 124807723647008) (lf 1646727)) (node (lf 12550758563) (lf 819754097153851444) (lf 936831191234314262) (lf 12550758563)) (node (lf 14698504331) (lf 1080966175754420282) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 981884781036519478) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731956877) (lf 3490133) (lf 127558583386168) (lf 9731956877)) (node (lf 12550840499) (lf 102263641899066) (lf 891820483057057824) (lf 12550840499)) (node (lf 62127843418129) (lf 9297969755648862617644) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 112156897607756) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 3416479) (lf 882782497342226444) (lf 1269787)) (node (lf 105016045559963) (lf 126452763508820) (lf 999895880608186416) (lf 105016045559963)) (node (lf 122609976533143) (lf 927843783054671918) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072821) (lf 9371927891819419615318) (lf 2072821) (lf 2072821))) (node (node (lf 12013838499) (lf 810742499986800684) (lf 7674728318260832927758) (lf 12013838499)) (node (lf 55531042021443) (lf 1135039055815114757) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587355) (lf 8043699249423435006004) (lf 17114587355) (lf 17114587355)) (node (lf 25770819696) (lf 1130512367651176462) (lf 25770819696) (lf 25770819696)))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 1044959917650018318) (lf 548869)) (node (lf 29140078338083) (lf 918828890909671468) (lf 675621310113693716) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 1144046255808168048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587343) (lf 927840484922605620) (lf 17114587343) (lf 17114587343))) (node (node (lf 1253521) (lf 3457327) (lf 124809334456352) (lf 1253521)) (node (lf 26941055082509) (lf 927840488210939956) (lf 8117450180428713984022) (lf 26941055082509)) (node (lf 42336231399437) (lf 963882481047224396) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 1035927976699265078) (lf 16175145191) (lf 16175145191))) (node (node (lf 14027202705) (lf 3473751) (lf 891816086956720188) (lf 14027202705)) (node (lf 12282388627) (lf 1135009369000722437) (lf 990900775847247904) (lf 12282388627)) (node (lf 132505178595533) (lf 8486322023603420708908) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 8043744298613848326220) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671579283) (lf 3359103) (lf 6936714439023520940044) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 138546787287045) (lf 8117450194722365145136) (lf 9224218816401005428890)) (node (lf 9076770979996205891734) (lf 1080966172666970158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 9298194958719975735382) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335431) (lf 3326221) (lf 1022401787874983958) (lf 1335431)) (node (lf 810742502202318980) (lf 1080958477495304236) (lf 7231862348601457147924) (lf 810742502202318980)) (node (lf 118211393151171) (lf 1080958479173025836) (lf 118211393151171) (lf 118211393151171)) (node (lf 122060556402896) (lf 981883681524891700) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 11476770955) (lf 3326265) (lf 1022439172210409508) (lf 11476770955)) (node (lf 103915728511117) (lf 1135006071070359604) (lf 7674692296060883664922) (lf 103915728511117)) (node (lf 112713566560397) (lf 10604019796) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 9298077849736501100602) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 3318163) (lf 1130524465500487742) (lf 14161240211)) (node (lf 103915996881045) (lf 981896878013235276) (lf 7674638258362913259556) (lf 103915996881045)) (node (lf 6107619411) (lf 918828888695078956) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 9372026965513663807564) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684845205) (lf 126452897726469) (lf 936825693676175372) (lf 12684845205)) (node (lf 16980091067) (lf 1080981567239487574) (lf 972885277557686328) (lf 16980091067)) (node (lf 52233044189267) (lf 117653516222510) (lf 52233044189267) (lf 52233044189267)) (node (lf 16577798361) (lf 1135039055815114852) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1351813) (lf 3293463) (lf 1130512368188047382) (lf 1351813)) (node (lf 1384489) (lf 112159246352430) (lf 7674728321559367811092) (lf 1384489)) (node (lf 7047094345) (lf 837768497341087796) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 8855274924974350483510) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11611021453) (lf 3227973) (lf 1044959919260631078) (lf 11611021453)) (node (lf 61027123585063) (lf 963870384875814966) (lf 972868784883023904) (lf 61027123585063)) (node (lf 52232238784583) (lf 126454441230436) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 8855401027962940342330) (lf 2056363) (lf 2056363))) (node (node (lf 100615985504407) (lf 3260777) (lf 1022439175968505948) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 963883575726948357) (lf 7305703377987562766374) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 9298122878036193493036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974899) (lf 1135020364117344334) (lf 974899) (lf 974899))) (node (node (lf 122606218076311) (lf 113260301500421) (lf 8117243010447808053262) (lf 122606218076311)) (node (lf 12819325087) (lf 1135026961187028997) (lf 8560181067388035842110) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 139646433263662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 846753702403866636) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335877) (lf 3260709) (lf 990876587061379098) (lf 335877)) (node (lf 15637815465) (lf 126450682675207) (lf 738672806019235862) (lf 15637815465)) (node (lf 6107553867) (lf 100066162147382) (lf 6107553867) (lf 6107553867)) (node (lf 135805324288167) (lf 9371873831031705026614) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3457359) (lf 124807320944696) (lf 1187857)) (node (lf 132503030833297) (lf 918836587625283642) (lf 122052099375136) (lf 132503030833297)) (node (lf 122609439662223) (lf 1080958476085477420) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177901) (lf 9372026955618059157562) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 3424627) (lf 675616912067182604) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 1144027563506122759) (lf 8117450189224807006246) (lf 11511025036863824265240)) (node (lf 103367511432038939215151174) (lf 981883680853491758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 1144034160575987796) (lf 1859795) (lf 1859795))) (node (node (lf 19327623184) (lf 131951999623280) (lf 7674593210272011567118) (lf 19327623184)) (node (lf 4765294659) (lf 139647037456484) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 7600896326860307644468) (lf 1810637) (lf 1810637)) (node (lf 140204310257855) (lf 1022408384407977998) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1022408384810631188) (lf 155659)) (node (lf 55528357437477) (lf 94566926155820) (lf 747678904554356756) (lf 55528357437477)) (node (lf 918844288368394372) (lf 1144052852877934716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 122610245099679) (lf 9371873829932193398836) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1646745) (lf 3391797) (lf 747687706351681572) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 963869285364187188) (lf 8117504223624242528278) (lf 90673421238059478307651620)) (node (lf 59929625501773) (lf 1080976071359070284) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175145161) (lf 9298194941127789690934) (lf 16175145161) (lf 16175145161))) (node (node (lf 5570207763) (lf 3277145) (lf 1022431477239513148) (lf 5570207763)) (node (lf 1482805) (lf 1144016568860000314) (lf 999913472794427424) (lf 1482805)) (node (lf 14027448465) (lf 837764094328520748) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 9371909871923351961676) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627475) (lf 3473791) (lf 6936723446222775697420) (lf 12550627475)) (node (lf 68723570860085) (lf 139646903238740) (lf 8117504237917893689392) (lf 68723570860085)) (node (lf 48934106603593) (lf 112155823800366) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 9372081014206750490710) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3260687) (lf 1130494776001740822) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1135001673158066220) (lf 7231871355800711905300) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 102265185058862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14765719760) (lf 1035926877187637300) (lf 14765719760) (lf 14765719760))) (node (node (lf 13624270987) (lf 3473723) (lf 846767996055027750) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1144013269854748679) (lf 8117504225823265783834) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 139648580960340) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 8855364999165921312826) (lf 1958125) (lf 1958125))) (node (node (lf 46732801155093) (lf 3424613) (lf 1022431477776384068) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 1035940073407561804) (lf 990882084149461028) (lf 1098977826827436180)) (node (lf 14430134467) (lf 927836086876094508) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 1080977167783460942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832607387) (lf 94568604278828) (lf 8191210129628363997196) (lf 14832607387)) (node (lf 1548461) (lf 1135024762163740679) (lf 1044943972181000248) (lf 1548461)) (node (lf 52232909905947) (lf 138546787287086) (lf 52232909905947) (lf 52232909905947)) (node (lf 16510779608) (lf 9372026979807314968678) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 188423) (lf 3277083) (lf 1130525562327777302) (lf 188423)) (node (lf 7046766631) (lf 8926167086) (lf 8117504222524730900500) (lf 7046766631)) (node (lf 14564270279) (lf 963869286907691060) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 918834385179476022) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 1022425978875985968) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 100064484425782) (lf 882802288551657504) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 1080990365010231398) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194661) (lf 8486484160886587736122) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171532435) (lf 3391851) (lf 7010402336126691033100) (lf 118208171532435)) (node (lf 105015642742935) (lf 113256409186309) (lf 8560081975002093977638) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 9298140892434703007788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 9372026966613175435342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014031999119) (lf 10604306516) (lf 78069083930638) (lf 105014031999119)) (node (lf 17114325151) (lf 1144034161180262490) (lf 8191246189211708604484) (lf 17114325151)) (node (lf 51133398294605) (lf 1135039055815114798) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389369917) (lf 1130511268005314572) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 598033) (lf 3227943) (lf 124805575901216) (lf 598033)) (node (lf 3959791659) (lf 131950455947310) (lf 7231871356900223533078) (lf 3959791659)) (node (lf 13758980291) (lf 1144014371514466358) (lf 13758980291) (lf 13758980291)) (node (lf 8781695141208057757862) (lf 1135007169977679926) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957263) (lf 3244369) (lf 138001997414456) (lf 5435957263)) (node (lf 1466419) (lf 102263507550266) (lf 936852081955274784) (lf 1466419)) (node (lf 8781650092566125297806) (lf 7527082324569524437036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399170220) (lf 8043708269816829296716) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 3825475609) (lf 3252619) (lf 8117243009348296425484) (lf 3825475609)) (node (lf 34638710399003) (lf 119852807913477) (lf 8191246172719034187814) (lf 34638710399003)) (node (lf 119311441748119) (lf 1144013269854748718) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1135033558256894036) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 138549069389948) (lf 8560081961807954444302) (lf 2617548835)) (node (lf 14161584323) (lf 1135033558256893957) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938767) (lf 8486340042399976734772) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443547838) (lf 137998239203342) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 1022420479438716948) (lf 548883)) (node (lf 88255274378863047984037892) (lf 981879285692973100) (lf 882786895388737556) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 837764099294576684) (lf 1630279) (lf 1630279)) (node (lf 140202699579551) (lf 1035926877187506228) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1006739467) (lf 3408183) (lf 846766896543399972) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 98964972798004) (lf 936833390257373210) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 963883580558852174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 9372080996614564446262) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 3391835) (lf 1130524465366270012) (lf 10134659219)) (node (lf 33538930286613) (lf 927853682484691020) (lf 1044956066809085984) (lf 33538930286613)) (node (lf 14027432081) (lf 8486340038001930223660) (lf 14027432081) (lf 14027432081)) (node (lf 7584210993) (lf 9298140910026889052236) (lf 7584210993) (lf 7584210993))) (node (node (lf 14698373275) (lf 3277185) (lf 8117315066942334484492) (lf 14698373275)) (node (lf 1423205656064114740) (lf 981902375571374166) (lf 8560280138883256778800) (lf 1423205656064114740)) (node (lf 1549287205720621080) (lf 1080976068271767598) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2023639) (lf 8855473103149164445786) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 137998776074262) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 1144008872412823596) (lf 8560081965106489327636) (lf 100616656707747)) (node (lf 4899528773) (lf 117658348077102) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 9298194940028278063156) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3350935) (lf 1130507971215212582) (lf 1155085)) (node (lf 8707709974640019669132) (lf 918834388467810358) (lf 90163711868960) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1080981568917209174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 981886979388637242) (lf 1941675) (lf 1941675))) (node (node (lf 12147925139) (lf 3359079) (lf 1044959921273897028) (lf 12147925139)) (node (lf 31339772796967) (lf 1135019265209892940) (lf 8191201135623248773156) (lf 31339772796967)) (node (lf 981902380672499858) (lf 94564711563308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919390896) (lf 8855401038958056620110) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832607373) (lf 98966650126343) (lf 8560280119092047478796) (lf 14832607373)) (node (lf 16980091061) (lf 119853479051269) (lf 1044956066809086008) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 1144031961552699438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1022395190134030348) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1237127) (lf 3277089) (lf 1022408385213284378) (lf 1237127)) (node (lf 3825606697) (lf 119852807602181) (lf 792716001010778134) (lf 3825606697)) (node (lf 15638012101) (lf 1080962877219536948) (lf 15638012101) (lf 15638012101)) (node (lf 65427989127207) (lf 8486421108292781178934) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9961593105863934074886) (lf 3293511) (lf 936845487771353136) (lf 9961593105863934074886)) (node (lf 62125695688749) (lf 1080963975053443126) (lf 999895880608120864) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 1144046257351671920) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 1035930175722520634) (lf 8389501029) (lf 8389501029))) (node (node (lf 7895918115861830975622) (lf 3539307) (lf 8190993956846249820172) (lf 7895918115861830975622)) (node (lf 1107989974220161174) (lf 1035941173053407310) (lf 1044926379994841126) (lf 1107989974220161174)) (node (lf 65427317923927) (lf 1144008871808630828) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007251) (lf 1035945568885194836) (lf 2007251) (lf 2007251))) (node (node (lf 855771350710796430) (lf 119857371734106) (lf 990869989521358862) (lf 855771350710796430)) (node (lf 140200551833759) (lf 131948912345093) (lf 8117540277710028996676) (lf 140200551833759)) (node (lf 1567320846287667276) (lf 7527091336166825705524) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 1139548161054572732) (lf 1022438071088152588) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1187975) (lf 3375405) (lf 103360737280032) (lf 1187975)) (node (lf 11611234467) (lf 139646903238702) (lf 7674638250666331865110) (lf 11611234467)) (node (lf 14698537163) (lf 981886983952089146) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 8855401025763917086774) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3391829) (lf 124809334456376) (lf 3288604689)) (node (lf 3557187603) (lf 981886982408585274) (lf 936853181466918944) (lf 3557187603)) (node (lf 44535523156041) (lf 8043591158634331406380) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211023) (lf 9371873843126332932172) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 3219847) (lf 76969572302860) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 8926298196) (lf 8560280133385698639910) (lf 94905178124558541550600218)) (node (lf 135804250415255) (lf 1135007169977434158) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 1144052852273938516) (lf 7852564565) (lf 7852564565))) (node (node (lf 87650737709102135901454371) (lf 94566925844524) (lf 7231979438893234110478) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 1144040758115811430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1576329145188270158) (lf 7600977391653600460852) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 211114689265776) (lf 882783598934523918) (lf 211114689265776) (lf 211114689265776))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1022431474555158548) (lf 1335429)) (node (lf 6641602578041397330052) (lf 94567060504620) (lf 1044916484389994516) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 963864888861179948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967087313) (lf 8043744285419708792884) (lf 14967087313) (lf 14967087313))) (node (node (lf 1812062219) (lf 3211577) (lf 1130511269615927332) (lf 1812062219)) (node (lf 103915460059301) (lf 1035926879402246196) (lf 7674638252865355120666) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 1135020366399242318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007727) (lf 8043699252721969889338) (lf 1007727) (lf 1007727))) (node (node (lf 10403111059) (lf 3539291) (lf 1044959920737026108) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 963882479369502796) (lf 7231871364596804927524) (lf 93091568025198314593337380)) (node (lf 8855378520966094717072) (lf 7600977387255553949740) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584161841) (lf 8855473095452583051340) (lf 7584161841) (lf 7584161841))) (node (node (lf 120407194820747) (lf 100064484048903) (lf 8560081960708442816524) (lf 120407194820747)) (node (lf 16980091067) (lf 1035945568885194757) (lf 936853181466918968) (lf 16980091067)) (node (lf 14564384921) (lf 1035941170838618158) (lf 14564384921) (lf 14564384921)) (node (lf 17114783927) (lf 9372026973210245202010) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 303109) (lf 3162391) (lf 1022421579084578838) (lf 303109)) (node (lf 1035920284480454790) (lf 100064618266670) (lf 1044916484390191124) (lf 1035920284480454790)) (node (lf 5436416069) (lf 131951999451182) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 9372080995515052818484) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 3457347) (lf 1022431475763118118) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 100061195714565) (lf 792724797103849504) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 1035947771666677850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 1135009369000935482) (lf 1958059) (lf 1958059))) (node (node (lf 10256632912558071889926) (lf 3539303) (lf 1044959921408114758) (lf 10256632912558071889926)) (node (lf 31339772698647) (lf 1144026463994478599) (lf 8117450188125295378468) (lf 31339772698647)) (node (lf 51133264076821) (lf 1144008871808499756) (lf 51133264076821) (lf 51133264076821)) (node (lf 958547) (lf 8855419053356566134862) (lf 958547) (lf 958547))) (node (node (lf 120958896783500) (lf 102265185689658) (lf 675618011578810382) (lf 120958896783500)) (node (lf 69823216705591) (lf 1035947770123173978) (lf 8560226102284798001212) (lf 69823216705591)) (node (lf 122610245066907) (lf 1144034160575987758) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007675) (lf 124803965255692) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335879) (lf 3457315) (lf 1022421579353014298) (lf 335879)) (node (lf 11879653543) (lf 8926298158) (lf 972859988789952534) (lf 11879653543)) (node (lf 1663051) (lf 918834390145531958) (lf 1663051) (lf 1663051)) (node (lf 108202919607636519910162470) (lf 927841584434233398) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 1130525564072607792) (lf 7600770206283894702214)) (node (lf 11216124826914660876304) (lf 1135007170716205110) (lf 108856349229088) (lf 11216124826914660876304)) (node (lf 131405666967751) (lf 918828887084220460) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 8855473085556978401338) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253401) (lf 3457393) (lf 7231790286609372577804) (lf 1253401)) (node (lf 31339772813353) (lf 1135020364721520718) (lf 7231979452087373643814) (lf 31339772813353)) (node (lf 47834326425623) (lf 9372026947921477763116) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 119853479051348) (lf 2023635) (lf 2023635))) (node (node (lf 999903581552427150) (lf 126454441230341) (lf 7674584203072756809742) (lf 999903581552427150)) (node (lf 1556668) (lf 138547391594596) (lf 8117540278809540624454) (lf 1556668)) (node (lf 139103053766861) (lf 8855256909476329340980) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523800639) (lf 1022399588314824718) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1187973) (lf 3522861) (lf 124807857881120) (lf 1187973)) (node (lf 12550758539) (lf 819754097288069172) (lf 990874387568066582) (lf 12550758539)) (node (lf 8043708269824413548682) (lf 1135009371282964538) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 8486484158687564480566) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456911) (lf 3539285) (lf 855787289937690684) (lf 11879456911)) (node (lf 12148170915) (lf 1035930177802911802) (lf 936856480001851424) (lf 12148170915)) (node (lf 12396576851988690042896) (lf 9371756731943835041836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927727) (lf 1035940071327039564) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738707987) (lf 3441021) (lf 936825693675978764) (lf 50031738707987)) (node (lf 105015911276699) (lf 126452897726548) (lf 1044931877552980016) (lf 105015911276699)) (node (lf 135804116066455) (lf 102260219002926) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 1035945568885309526) (lf 2007221) (lf 2007221))) (node (node (lf 11476983971) (lf 819749699107340332) (lf 8191237152325639897102) (lf 11476983971)) (node (lf 46734412161093) (lf 1135039056419192944) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 8486421107193269551156) (lf 14967070879) (lf 14967070879)) (node (lf 3162371) (lf 1022431474152505358) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 1022399588717477908) (lf 90119)) (node (lf 55528357404707) (lf 918828891043889196) (lf 6124994653782087483412) (lf 55528357404707)) (node (lf 97926681079912863791333380) (lf 1144052852273938437) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14966972575) (lf 7896134304032744914996) (lf 14966972575) (lf 14966972575))) (node (node (lf 1384593) (lf 3260721) (lf 124809468690464) (lf 1384593)) (node (lf 33538393350157) (lf 927840488345157684) (lf 7674737329858134196246) (lf 33538393350157)) (node (lf 51132458688525) (lf 981896879556739148) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404841) (lf 1080963973644058678) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3178841) (lf 1022425979681292348) (lf 1204243)) (node (lf 12550824099) (lf 1135009369605242938) (lf 999907975236206624) (lf 12550824099)) (node (lf 14027448521) (lf 9297978762848117375020) (lf 14027448521) (lf 14027448521)) (node (lf 17114734831) (lf 8486466156383682871372) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579275) (lf 3383707) (lf 7010501415318493364236) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 138547391594580) (lf 7674737344151785357360) (lf 9224227823600260169882)) (node (lf 9076798002144061472918) (lf 1135009369000722478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 9371981935014948159574) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597575) (lf 3162383) (lf 124804636344342) (lf 1597575)) (node (lf 1368103) (lf 1080958477629521964) (lf 8117306064141126238228) (lf 1368103)) (node (lf 127007486173379) (lf 1135001674701570092) (lf 127007486173379) (lf 127007486173379)) (node (lf 14899970264) (lf 8855419039062914973748) (lf 14899970264) (lf 14899970264))) (node (node (lf 13624254603) (lf 3359035) (lf 1044959919126413348) (lf 13624254603)) (node (lf 130304007577741) (lf 1135006071204577332) (lf 7231979445490303877146) (lf 130304007577741)) (node (lf 121510062301381) (lf 126454441230420) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007659) (lf 9371864826031473524794) (lf 1007659) (lf 1007659))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1130525565012131902) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 112156897542149) (lf 8117360116132747804708) (lf 846776247694688404)) (node (lf 6107586627) (lf 8855355984270085161004) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074417) (lf 9372081008709192351820) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832328853) (lf 131950321729543) (lf 972854491232010252) (lf 14832328853)) (node (lf 12685058221) (lf 1080981567373705302) (lf 990899676335603768) (lf 12685058221)) (node (lf 52233044189211) (lf 119852807913518) (lf 52233044189211) (lf 52233044189211)) (node (lf 16443580633) (lf 1144046255204073572) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1613957) (lf 3326231) (lf 1022431474689376278) (lf 1613957)) (node (lf 2751782949) (lf 113254932529157) (lf 8117450179329202356244) (lf 2751782949)) (node (lf 7047159881) (lf 918833290633904180) (lf 7047159881) (lf 7047159881)) (node (lf 107598382910851810972958756) (lf 9297996782744185028662) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13758505101) (lf 3260741) (lf 124806381371440) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 981884780365135877) (lf 990883183660941344) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 131951999451236) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 9298122885732774887482) (lf 1663147) (lf 1663147))) (node (node (lf 118208171548823) (lf 3309929) (lf 1130525567025397852) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 963883579015348302) (lf 7674638259462424887334) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 9371909854331165917228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 1144027563506303054) (lf 811091) (lf 811091))) (node (node (lf 105014032031887) (lf 113260301951054) (lf 8117261024846317568014) (lf 105014032031887)) (node (lf 17114325179) (lf 1135026961791287386) (lf 8117504245614475083838) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1080990361923141678) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1022420478901846028) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598021) (lf 3309861) (lf 1022438072027676698) (lf 598021)) (node (lf 1400875) (lf 126452897726510) (lf 6936714444521079078934) (lf 1400875)) (node (lf 6107521091) (lf 1035927980457377846) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 963870381587464246) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3490127) (lf 138001460478008) (lf 1140973581)) (node (lf 16174686377) (lf 927843786745823290) (lf 127550328602656) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 1135001672419229740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 9372080998813587701818) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 3473779) (lf 6936651388628737638412) (lf 2214797333)) (node (lf 1405154423445192728) (lf 1144027564110495822) (lf 8191237165519779430438) (lf 1405154423445192728)) (node (lf 103367511432038939215151126) (lf 98962757812270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 138546787418196) (lf 1859763) (lf 1859763))) (node (node (lf 158331889188880) (lf 131951999451143) (lf 8117315068041846112270) (lf 158331889188880)) (node (lf 97322144410151951708749891) (lf 1080990361923141637) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2072797) (lf 837768492375031860) (lf 2072797) (lf 2072797)) (node (lf 140203773386943) (lf 1130494775464869902) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 1022413882368851988) (lf 286731)) (node (lf 55528894308389) (lf 94567060373548) (lf 792714901499150356) (lf 55528894308389)) (node (lf 918844288368394372) (lf 94568603566124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 122610245034143) (lf 963869282075836468) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1646761) (lf 3424565) (lf 792723701014855716) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 981883683739484212) (lf 8191345243114743496726) (lf 90673421184014633310388236)) (node (lf 51132727140365) (lf 1135019266887614540) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145129) (lf 9371981917422762115126) (lf 16175145129) (lf 16175145129))) (node (node (lf 1812127763) (lf 3293529) (lf 1130517868296405052) (lf 1812127763)) (node (lf 33538661834773) (lf 1144016568389681159) (lf 1044949469739221024) (lf 33538661834773)) (node (lf 132505178595473) (lf 7896044227642150830124) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 981896875664425036) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698111123) (lf 3506559) (lf 7010510422517748121612) (lf 14698111123)) (node (lf 68723570860077) (lf 139646433132551) (lf 8191291214212866113584) (lf 68723570860077)) (node (lf 48934106603545) (lf 963882476215304238) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086115580952630) (lf 1035947767908565082) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1022413882503069718) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1144008871808172037) (lf 7674638249566820237332) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 112160789856302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 1080962874132430900) (lf 1859683) (lf 1859683))) (node (node (lf 11476885643) (lf 3506491) (lf 1022420480646676518) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1144013270459334708) (lf 8560226083593100328986) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 981902377114878038) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 9298086856935755857978) (lf 1941731) (lf 1941731))) (node (node (lf 10182836929063844724740) (lf 3457381) (lf 1022435875822960708) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1035940073541779532) (lf 7010609514903689986084) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9298086849239174463532) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 1135020364117213262) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684796045) (lf 10604290094) (lf 8117450174931155845132) (lf 12684796045)) (node (lf 16980091053) (lf 1135024762902249558) (lf 990906273405468728) (lf 16980091053)) (node (lf 52232909840411) (lf 139646433132590) (lf 52232909840411) (lf 52232909840411)) (node (lf 135256306680024) (lf 9372081023002843512934) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 319495) (lf 3178785) (lf 1044959918186889238) (lf 319495)) (node (lf 3288670245) (lf 9060384814) (lf 8560226080294565445652) (lf 3288670245)) (node (lf 15638012103) (lf 981883685417205812) (lf 15638012103) (lf 15638012103)) (node (lf 65428391796839) (lf 7896125297933001785398) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1171471) (lf 3211591) (lf 1130512369932877872) (lf 1171471)) (node (lf 1450033) (lf 1035927978779656246) (lf 891809487940616224) (lf 1450033)) (node (lf 52232104501263) (lf 1135033560538775654) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389533805) (lf 8855419042361449857082) (lf 8389533805) (lf 8389533805))) (node (node (lf 118209782145171) (lf 3441003) (lf 7305550241306580729868) (lf 118209782145171)) (node (lf 135801968320663) (lf 113258623959118) (lf 855775192826708006) (lf 135801968320663)) (node (lf 1761367) (lf 9371927868729675431980) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 9372081009808703979598) (lf 2023669) (lf 2023669))) (node (node (lf 122606218043535) (lf 117658348077061) (lf 846754799298019342) (lf 122606218043535)) (node (lf 105015911309471) (lf 126450683117573) (lf 8560181070686570725444) (lf 105015911309471)) (node (lf 68725718605909) (lf 1144046255204073518) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 1022425976460066828) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598057) (lf 3260711) (lf 124805710135328) (lf 598057)) (node (lf 3959808043) (lf 138546786975749) (lf 7305658333195195957270) (lf 3959808043)) (node (lf 14698520779) (lf 918836589168787514) (lf 14698520779) (lf 14698520779)) (node (lf 9076843046387410583718) (lf 1144014369366638646) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 3260753) (lf 124808529051704) (lf 2214731789)) (node (lf 3691421747) (lf 102263641767994) (lf 990895278289027104) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 7600869300864496861228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 8486430127586663841868) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 3342711) (lf 7010456379322219577356) (lf 5972959257)) (node (lf 32439015923739) (lf 119855693643860) (lf 8117504232420335550502) (lf 32439015923739)) (node (lf 122610110881991) (lf 981884780365135918) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 1144040757645852756) (lf 8389566565) (lf 8389566565))) (node (node (lf 2885984291) (lf 138549069406332) (lf 936826793187803150) (lf 2885984291)) (node (lf 13624729795) (lf 1135033558861054054) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 8855274923874838855732) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555359906676926) (lf 846754801915494414) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 1022424877485293588) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 981879285827190828) (lf 891794094777696276) (lf 88255274414891845003001860)) (node (lf 47834057990211) (lf 918828892587393068) (lf 47834057990211) (lf 47834057990211)) (node (lf 140202699514015) (lf 1080962874132299828) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1812045835) (lf 3424567) (lf 1022420480512458788) (lf 1812045835)) (node (lf 97318390292645) (lf 98965107015732) (lf 6494001596149522546714) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 981897979068366926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893003) (lf 7600977394952135344186) (lf 893003) (lf 893003))) (node (node (lf 10403094675) (lf 3440987) (lf 999902478013808700) (lf 10403094675)) (node (lf 31339638464533) (lf 112155823800325) (lf 6494001601647080685604) (lf 31339638464533)) (node (lf 132505178579089) (lf 8855274919476792344620) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194665) (lf 9371927886321861476428) (lf 7584194665) (lf 7584194665))) (node (node (lf 102815008776339) (lf 3309953) (lf 7231916387398939181068) (lf 102815008776339)) (node (lf 12685107381) (lf 117654455762949) (lf 8560289146082511536176) (lf 12685107381)) (node (lf 14564384969) (lf 1135019264605519918) (lf 14564384969) (lf 14564384969)) (node (lf 2023607) (lf 9298194960918998990938) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1089541) (lf 3277077) (lf 846759199962005526) (lf 1089541)) (node (lf 127005875314855) (lf 98964972404782) (lf 882786895388934164) (lf 127005875314855)) (node (lf 5436416071) (lf 119857371365422) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 9371981916323250487348) (lf 811043) (lf 811043))) (node (node (lf 42334217707533) (lf 3547567) (lf 1022424878693253158) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 918834388602028086) (lf 846766893925957664) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1135024764445753430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 102261292957754) (lf 1958115) (lf 1958115))) (node (node (lf 12147957909) (lf 3408231) (lf 1022431477910601798) (lf 12147957909)) (node (lf 34638441930791) (lf 1135019265344110668) (lf 7674701308757696561188) (lf 34638441930791)) (node (lf 51132995625029) (lf 1035922479140995116) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367650955440) (lf 9298122896727891165262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 103364428988556) (lf 98966650806324) (lf 666610812324053006) (lf 103364428988556)) (node (lf 16980091053) (lf 119855693725786) (lf 8560172059089269456956) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 119853479051310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024123) (lf 1022398488668962828) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1368199) (lf 3293473) (lf 1022413882771505178) (lf 1368199)) (node (lf 7046832169) (lf 119855693643822) (lf 82467130441750) (lf 7046832169)) (node (lf 14564335817) (lf 1135006072748081204) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 8855355989767643299894) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113810124972175) (lf 3342663) (lf 1022435874480783408) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 1080963975187660854) (lf 1044931877552914464) (lf 11215841098488869093392)) (node (lf 114912858300615) (lf 1144052854421438588) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693645) (lf 1080966172667314234) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 666609712812425228) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 1080977169192976462) (lf 7010609516003201613862) (lf 1107986125593821334)) (node (lf 52232775720983) (lf 9298194935630231552044) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 1080981565829988436) (lf 2007219) (lf 2007219))) (node (node (lf 999886538786652302) (lf 10604019717) (lf 999877188910317582) (lf 999886538786652302)) (node (lf 1144019321196298398) (lf 131950321729636) (lf 8191345268403510935620) (lf 1144019321196298398)) (node (lf 14832853197) (lf 7600878312461798129716) (lf 14832853197) (lf 14832853197)) (node (lf 1139548160517701820) (lf 1022439170599796748) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253511) (lf 3391789) (lf 124807186710560) (lf 1253511)) (node (lf 12550774955) (lf 139646432821255) (lf 8117360108436166410262) (lf 12550774955)) (node (lf 13893197963) (lf 102265185402938) (lf 13893197963) (lf 13893197963)) (node (lf 57731273498697) (lf 9298122883533751631926) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 3424597) (lf 124809468690488) (lf 5436088337)) (node (lf 3959873587) (lf 102261292744709) (lf 990896377800671264) (lf 3959873587)) (node (lf 62127843434573) (lf 810742497637990444) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 963882476215369804) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877013) (lf 3375485) (lf 846753699786391564) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 9060515924) (lf 936845484885475376) (lf 94905178115550791936065562)) (node (lf 122609976631447) (lf 1144014369366392878) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 8855419057754612645974) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 94567060062252) (lf 7305766415188206534670) (lf 11208532131)) (node (lf 1613893) (lf 1144040757645852679) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 918833285667848244) (lf 14967070935) (lf 14967070935)) (node (lf 25770836092) (lf 1022424877082640398) (lf 25770836092) (lf 25770836092))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1022438071625023508) (lf 1597573)) (node (lf 774711505958748292) (lf 1035922479140667397) (lf 6125057704176870785044) (lf 774711505958748292)) (node (lf 98531217821732469624815622) (lf 981879287370694700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967054545) (lf 8855401024664405458996) (lf 14967054545) (lf 14967054545))) (node (node (lf 2885804043) (lf 3227961) (lf 1022425978070679588) (lf 2885804043)) (node (lf 103915728511141) (lf 1080962875541815348) (lf 8117360110635189665818) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 1144027565653999694) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909387) (lf 918836585276473402) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 3195229) (lf 1022424880303865918) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 963882479503720524) (lf 7305658340891777351716) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 918828887621337132) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 9298194953222417596492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073901723) (lf 102263507337223) (lf 846753699786588172) (lf 120409073901723)) (node (lf 103916399665325) (lf 1035945570965700694) (lf 990896377800671288) (lf 103916399665325)) (node (lf 1777865) (lf 1080977167783411758) (lf 1777865) (lf 1777865)) (node (lf 16577781975) (lf 9372081016405773746266) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 565253) (lf 3211543) (lf 1130507970141470742) (lf 565253)) (node (lf 8486322021408760414342) (lf 102263507337262) (lf 8117414150532183326740) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 138549069316142) (lf 5973286981) (lf 5973286981)) (node (lf 59930430971941) (lf 7527109351664846848054) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9887797121270329483268) (lf 3490115) (lf 1130517866820010022) (lf 9887797121270329483268)) (node (lf 61027123601455) (lf 100064484294710) (lf 91263223513120) (lf 61027123601455)) (node (lf 8707854109071898083468) (lf 1080983767940464730) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 1144016568389894202) (lf 1859787) (lf 1859787))) (node (node (lf 10256777027746147745798) (lf 3178857) (lf 1022438075651555408) (lf 10256777027746147745798)) (node (lf 34638307680279) (lf 1144026464598868044) (lf 8117504231320823922724) (lf 34638307680279)) (node (lf 48933972254741) (lf 963864884968865836) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007735) (lf 9298140911126400680014) (lf 1007735) (lf 1007735))) (node (node (lf 120958896734348) (lf 112160789856261) (lf 6124994650483552600078) (lf 120958896734348)) (node (lf 69823216705583) (lf 1080983764853276677) (lf 8117450202418946539582) (lf 69823216705583)) (node (lf 122610245001371) (lf 126450683117614) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072827) (lf 1022407284762116108) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598023) (lf 3178789) (lf 1022424877887946778) (lf 598023)) (node (lf 15637749927) (lf 9060515886) (lf 990874387567869974) (lf 15637749927)) (node (lf 5302231115) (lf 927841589400289334) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 7896134305132256542774) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927820697673220230) (lf 3490125) (lf 103360737280056) (lf 927820697673220230)) (node (lf 11879686313) (lf 1144014369836744758) (lf 114354578456608) (lf 11879686313)) (node (lf 114912858267791) (lf 94563637510188) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 9298194943326812946490) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 3482023) (lf 7674512144379207122956) (lf 1677910037)) (node (lf 31339772813337) (lf 1135020364855738446) (lf 7305766428382346068006) (lf 31339772813337)) (node (lf 65427317907527) (lf 9372080991117006307372) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023603) (lf 1035947767908483156) (lf 2023603) (lf 2023603))) (node (node (lf 158331889188880) (lf 126454441484390) (lf 8117306060842591354894) (lf 158331889188880)) (node (lf 12752224432) (lf 138547525812324) (lf 8191345269503022563398) (lf 12752224432)) (node (lf 14832853197) (lf 9297978767246163886132) (lf 14832853197) (lf 14832853197)) (node (lf 8523735103) (lf 1130485979371716622) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1253509) (lf 3359023) (lf 114355853721632) (lf 1253509)) (node (lf 837764100167843978) (lf 837768495663366196) (lf 1044917583901818902) (lf 837764100167843978)) (node (lf 1679437) (lf 1144016570537721914) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 8855419040162426601526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940559) (lf 3359063) (lf 1022421581634715708) (lf 14026940559)) (node (lf 12148170899) (lf 1035930177937129530) (lf 990899676335603744) (lf 12148170899)) (node (lf 12396716465226540187664) (lf 6863008545114027376684) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735119) (lf 1080976068271833164) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738707979) (lf 3473789) (lf 972854491231813644) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 131948912214021) (lf 8117414165925346115632) (lf 9224227824150620029098)) (node (lf 9076798002144061571270) (lf 963872580610506798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 1135024762163855446) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013887651) (lf 819749699241558060) (lf 8117459183229922230286) (lf 12013887651)) (node (lf 55530505183301) (lf 1135039056553410672) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 8855355988668131672116) (lf 14967038159) (lf 14967038159)) (node (lf 3195139) (lf 1022435872199081998) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 124804502126612) (lf 155655)) (node (lf 55528894275619) (lf 927836090164428844) (lf 675621311724306452) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 1144052852743716988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587295) (lf 8855364995867386429492) (lf 17114587295) (lf 17114587295))) (node (node (lf 1646737) (lf 3309873) (lf 127558583386144) (lf 1646737)) (node (lf 33538124849165) (lf 98961684070405) (lf 8117459187627968741398) (lf 33538124849165)) (node (lf 51132727140421) (lf 112160790052940) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257865) (lf 1135007169977810998) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 3211609) (lf 1130512370738184252) (lf 1543675923)) (node (lf 12550824083) (lf 1135009369739460666) (lf 1044943972181000224) (lf 12550824083)) (node (lf 132505178595529) (lf 9371765739143089799212) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 8855401037858544992332) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550660251) (lf 3408255) (lf 7674584201973245181964) (lf 12550660251)) (node (lf 1548349) (lf 138547525812308) (lf 8117459201921619902512) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1144016568389681198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 9298239994716249522262) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3211535) (lf 1022407285433204758) (lf 1204363)) (node (lf 30239724216359) (lf 1135001672419213317) (lf 8560027921910960783380) (lf 30239724216359)) (node (lf 127008023109831) (lf 1144008873956327468) (lf 127008023109831) (lf 127008023109831)) (node (lf 14899970256) (lf 9298140896832749518900) (lf 14899970256) (lf 14899970256))) (node (node (lf 10403045515) (lf 3391803) (lf 1022413883576811558) (lf 10403045515)) (node (lf 103915460010125) (lf 1144013269854748677) (lf 7674701303260138422298) (lf 103915460010125)) (node (lf 130306155323589) (lf 131951999451220) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 927843783457488954) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 3375461) (lf 1044959920871243838) (lf 1220629)) (node (lf 1098981675319574692) (lf 112159112331340) (lf 846766893926121508) (lf 1098981675319574692)) (node (lf 6107586579) (lf 9298077842039919706156) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 981897974504915022) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684845197) (lf 138547525812229) (lf 990868890009927692) (lf 12684845197)) (node (lf 1548469) (lf 1135024762163740677) (lf 999906875724562488) (lf 1548469)) (node (lf 51133398278219) (lf 6711574574) (lf 51133398278219) (lf 51133398278219)) (node (lf 135256306680024) (lf 1144052852273938532) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1105927) (lf 3162395) (lf 1022438071759241238) (lf 1105927)) (node (lf 3288670247) (lf 113258757996590) (lf 8560172037099036901396) (lf 3288670247)) (node (lf 13490512069) (lf 927840489888661556) (lf 13490512069) (lf 13490512069)) (node (lf 107598678058756990325784612) (lf 9371783759039157452854) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112711552868493) (lf 3293509) (lf 846773493613166640) (lf 112711552868493)) (node (lf 91277957880799342247591950) (lf 981884783385329718) (lf 1044926379994693664) (lf 91277957880799342247591950)) (node (lf 61029271347279) (lf 138549069316196) (lf 61029271347279) (lf 61029271347279)) (node (lf 9224444023323630321834) (lf 9371909862027747311674) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782161559) (lf 3342697) (lf 1044959923018727518) (lf 118209782161559)) (node (lf 105015642841239) (lf 981897974504865797) (lf 8117360117232259432486) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 981879283478380588) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 9371981930616901648462) (lf 811059) (lf 811059))) (node (node (lf 122606218076303) (lf 113260301967438) (lf 747675606019473422) (lf 122606218076303)) (node (lf 12819292319) (lf 1135026961925505114) (lf 7674737355146901635140) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 1135033558256893998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566525) (lf 1022421578413490188) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 204817) (lf 3162407) (lf 1022439171539320858) (lf 204817)) (node (lf 3154485291) (lf 131948911902725) (lf 7010501420816051503126) (lf 3154485291)) (node (lf 6107521035) (lf 1080963976731164726) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394310) (lf 981884780365381686) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731791) (lf 3178833) (lf 124807723647032) (lf 2214731791)) (node (lf 16174686353) (lf 927843786880041018) (lf 882808885621522464) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 1144008871808188460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484269) (lf 927853679062138956) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 3506547) (lf 7231799293808627335180) (lf 3825410069)) (node (lf 1405154423310975000) (lf 117653516222469) (lf 7674737338654227218470) (lf 1405154423310975000)) (node (lf 103367511432038939215052822) (lf 1080962874132037678) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1728691) (lf 139646433263700) (lf 1728691) (lf 1728691))) (node (node (lf 158331889188880) (lf 131951999639664) (lf 7674638246268285353998) (lf 158331889188880)) (node (lf 13356277955) (lf 1080990363332509798) (lf 13356277955) (lf 13356277955)) (node (lf 16980353229) (lf 7896044232040197341236) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 1022413881966198798) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 124804502323220) (lf 548875)) (node (lf 55528894341157) (lf 963864887183458348) (lf 81367618813972) (lf 55528894341157)) (node (lf 109964384813188) (lf 810742501530304556) (lf 109964384813188) (lf 109964384813188)) (node (lf 140202699612319) (lf 981883680853753908) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7379454317793767374980) (lf 3473717) (lf 1022413883442593828) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 981883683873701940) (lf 8560280124589605617686) (lf 90673421238059478307651596)) (node (lf 51132458639373) (lf 1144026466142371916) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110232232) (lf 9298239977124063477814) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3422740499) (lf 3342681) (lf 972880880249536572) (lf 3422740499)) (node (lf 29140480991253) (lf 1144016568994218042) (lf 990910671452045344) (lf 29140480991253)) (node (lf 14027432137) (lf 8043618180232095678508) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 8486484170782192386124) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 3539327) (lf 7231871351402665394188) (lf 12550627467)) (node (lf 68723570810925) (lf 139647037456468) (lf 8117540266714912718896) (lf 68723570810925)) (node (lf 12691760790363645214744) (lf 981896874993221678) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089207) (lf 1135026961187111002) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1130500273559961622) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1144008872278605868) (lf 8117360107336654782484) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 113260301500462) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 1135006070466183220) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3522875) (lf 1130506871703568422) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 837769595174993974) (lf 747687700647411744) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 117658348191830) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 9371873833230728282170) (lf 2056429) (lf 2056429))) (node (node (lf 10182981044251920580612) (lf 3506533) (lf 1022438074846249028) (lf 10182981044251920580612)) (node (lf 1098981675319459988) (lf 1080976069681348684) (lf 7231970443788607258660) (lf 1098981675319459988)) (node (lf 14698569923) (lf 9371873825534146887724) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 1144027563506171982) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832279693) (lf 10604306478) (lf 8117504218126684389388) (lf 14832279693)) (node (lf 2072765) (lf 1144031962022789206) (lf 990910671452045368) (lf 2072765)) (node (lf 50033349713947) (lf 1080981565829988398) (lf 50033349713947) (lf 50033349713947)) (node (lf 16510681304) (lf 9372081028500401651824) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 581639) (lf 3211553) (lf 124804904779802) (lf 581639)) (node (lf 3825541157) (lf 117653515911173) (lf 8560280123490093989908) (lf 3825541157)) (node (lf 14027399365) (lf 98966650519604) (lf 14027399365) (lf 14027399365)) (node (lf 61029942616103) (lf 8043699250522946633782) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 936845486160740400) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 1035927978913873974) (lf 936845484885409824) (lf 26941189365801)) (node (lf 100949364644900102929465414) (lf 1144040759793533030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 9298140900131284402234) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 3457387) (lf 7674485122781442850828) (lf 118209782210711)) (node (lf 855784546461073558) (lf 113258758176846) (lf 936839987327336486) (lf 855784546461073558)) (node (lf 52232775721043) (lf 1080958476085919788) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056437) (lf 981902372551442516) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592727) (lf 117658348462166) (lf 936826793187606542) (lf 122608365592727)) (node (lf 140200551866551) (lf 126452763508836) (lf 8191291225207982391364) (lf 140200551866551)) (node (lf 68725718605901) (lf 1144052852273938478) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054703836) (lf 1022431474018287628) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79791760605869320014184452) (lf 3309863) (lf 124806381305888) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 138547391594542) (lf 7674593214670058078230) (lf 3959775267)) (node (lf 13758980235) (lf 927843788423544890) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 963870382527004726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3342673) (lf 138002668585016) (lf 3288473613)) (node (lf 3959857203) (lf 963872583764852794) (lf 1044938474622779424) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 810742496564248620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 8855365009061525962828) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 3449251) (lf 747674506507845644) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 119855827861588) (lf 8191291208715307974694) (lf 94905178124558541550665770)) (node (lf 122610110881943) (lf 1035927976698888238) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 1135039055815114836) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422855203) (lf 139648581017726) (lf 990869989521555470) (lf 3422855203)) (node (lf 14161600707) (lf 1135033558995271782) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 9297996781644673400884) (lf 69825364451407) (lf 69825364451407)) (node (lf 9408965512754617893054) (lf 1022420479036063758) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1130511268542185492) (lf 1138821)) (node (lf 99517413499043) (lf 94564711235589) (lf 936830091722489876) (lf 99517413499043)) (node (lf 56630687948871) (lf 927836091842150444) (lf 56630687948871) (lf 56630687948871)) (node (lf 9371950412022486253726) (lf 1135006070466052148) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 2885787659) (lf 3522871) (lf 1022421580024102948) (lf 2885787659)) (node (lf 103915728511147) (lf 1035926877187244037) (lf 8117315074638915878938) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 113260301680718) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 892971) (lf 918836584202731578) (lf 892971) (lf 892971))) (node (node (lf 12013707411) (lf 3473755) (lf 1130525564877914172) (lf 12013707411)) (node (lf 33538661720085) (lf 112159112200268) (lf 6936723459416915230756) (lf 33538661720085)) (node (lf 16174948553) (lf 9297996777246626889772) (lf 16174948553) (lf 16174948553)) (node (lf 7584194641) (lf 1135019264605716556) (lf 7584194641) (lf 7584194641))) (node (node (lf 120407194820755) (lf 3342721) (lf 7674638245168773726220) (lf 120407194820755)) (node (lf 12685107373) (lf 117656670470230) (lf 990895278289027128) (lf 12685107373)) (node (lf 1777879) (lf 1144026463994478638) (lf 1777879) (lf 1777879)) (node (lf 17114783975) (lf 9371981937213971415130) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 106501) (lf 3293461) (lf 1022420479572934678) (lf 106501)) (node (lf 127005875298467) (lf 98965106622510) (lf 972858889278521364) (lf 127005875298467)) (node (lf 5973286983) (lf 10604019758) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 9298239976024551850036) (lf 1892579) (lf 1892579))) (node (node (lf 9887652990688889487364) (lf 3359043) (lf 1022425978204897318) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 927841584031383557) (lf 936838887815544864) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1144031963700510806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 1035930175722389562) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 3424615) (lf 1022438074980466758) (lf 810731505810817156)) (node (lf 34638441930775) (lf 1144026463994478597) (lf 8117423166527531106340) (lf 34638441930775)) (node (lf 46734814781461) (lf 1080958476085788716) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085497268139327664) (lf 981897975176052814) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120956615032972) (lf 100066162417718) (lf 6051198666989325418510) (lf 120956615032972)) (node (lf 1564735) (lf 119855827943514) (lf 7674737350748855124028) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1080983764853276718) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1040507) (lf 1022399588180606988) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1630343) (lf 3326241) (lf 846761398985261082) (lf 1630343)) (node (lf 7046897705) (lf 119855827861550) (lf 882787994900365334) (lf 7046897705)) (node (lf 15638077641) (lf 1144013272002838580) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 9298077847537477845046) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113810124955787) (lf 3375437) (lf 1022438073504071728) (lf 113810124955787)) (node (lf 91882494582086001678942224) (lf 1135007169977434117) (lf 103358120001568) (lf 91882494582086001678942224)) (node (lf 122609573945547) (lf 819749693805674540) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315693613) (lf 1135009369001066554) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551489900678) (lf 3375473) (lf 6051198665889813790732) (lf 7896026205551489900678)) (node (lf 1107989974220062870) (lf 1080977169327194190) (lf 7231970444888118886438) (lf 1107989974220062870)) (node (lf 48934106488855) (lf 9371981911925203976236) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 1135024762163740756) (lf 2056439) (lf 2056439))) (node (node (lf 999903581552459926) (lf 10604290148) (lf 1044913185855111182) (lf 999903581552459926)) (node (lf 12819341489) (lf 131950455947364) (lf 8560280149878373056580) (lf 12819341489)) (node (lf 16980353243) (lf 819754093865517108) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 1044959917515800588) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384583) (lf 3440941) (lf 124807320944672) (lf 1384583)) (node (lf 11611234443) (lf 139647037456430) (lf 846759197344727062) (lf 11611234443)) (node (lf 14698504387) (lf 1035930179480633402) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 9371909859828724056118) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436219409) (lf 3473749) (lf 138003608223800) (lf 5436219409)) (node (lf 12282405043) (lf 102263507681338) (lf 1044939574134423584) (lf 12282405043)) (node (lf 62127843434513) (lf 8855247897879028072492) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 981896874993287244) (lf 8523735143) (lf 8523735143))) (node (node (lf 118757524684948) (lf 3391869) (lf 855760899175350284) (lf 118757524684948)) (node (lf 94905178124557991190806554) (lf 126450682986501) (lf 990888681219227696) (lf 94905178124557991190806554)) (node (lf 118211661586583) (lf 918836583665713198) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 9298140915524447191126) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476967587) (lf 810742499852582956) (lf 7305793436785970806798) (lf 11476967587)) (node (lf 55530505150531) (lf 1144040758250029158) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070927) (lf 7896125296833490157620) (lf 14967070927) (lf 14967070927)) (node (lf 25770836080) (lf 1022425976594284558) (lf 25770836080) (lf 25770836080))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1022439171136667668) (lf 1138823)) (node (lf 810740302977712260) (lf 1035922481221517356) (lf 6493992585651732906004) (lf 810740302977712260)) (node (lf 98531217821735768226848774) (lf 94568604008492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14832836817) (lf 9298122882434240004148) (lf 14832836817) (lf 14832836817))) (node (node (lf 9597722763) (lf 3277113) (lf 1022431475628900388) (lf 9597722763)) (node (lf 97318390243469) (lf 1080962875676033076) (lf 8560081968405024210970) (lf 97318390243469)) (node (lf 114912724082885) (lf 117658348077140) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 8486421110491804434490) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 3162463) (lf 1022425979815510078) (lf 14161207443)) (node (lf 103915996995733) (lf 981896874993221637) (lf 7674593222366639472676) (lf 103915996995733)) (node (lf 5839167571) (lf 7896125292435443646508) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 9371981929517390020684) (lf 7583965233) (lf 7583965233))) (node (node (lf 8043618172539877081226) (lf 9060384773) (lf 855760899175546892) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 1035945571099918422) (lf 891820483057057848) (lf 12685107381)) (node (lf 1777817) (lf 1135020364117164078) (lf 1777817) (lf 1777817)) (node (lf 16577781943) (lf 1135033558256894052) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1155205) (lf 3227927) (lf 1022424877619511318) (lf 1155205)) (node (lf 1035927981128999046) (lf 102263641554990) (lf 8191201126827155750932) (lf 1035927981128999046)) (node (lf 7047028805) (lf 139648580960302) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 8043618185729653817398) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11610988683) (lf 3178821) (lf 1022439172344627238) (lf 11610988683)) (node (lf 25841409253391) (lf 963870381587218437) (lf 882796790993436704) (lf 25841409253391)) (node (lf 1695823) (lf 1135026963469008986) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 8043744288718243676218) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546404981246148614) (lf 3211625) (lf 1044959922079203408) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 113255335444485) (lf 8560280132286187012132) (lf 34638307581975)) (node (lf 51132995510293) (lf 8486466138791496826924) (lf 51132995510293) (lf 51132995510293)) (node (lf 974947) (lf 9371927887421373104206) (lf 974947) (lf 974947))) (node (node (lf 87421577519247) (lf 112160790323276) (lf 7305586271203111387150) (lf 87421577519247)) (node (lf 69823216672815) (lf 1080983766262743130) (lf 8191237178713918963774) (lf 69823216672815)) (node (lf 9224371956933029675210) (lf 131948912345134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 1022408384273760268) (lf 2089211) (lf 2089211)))) (node (node (node (lf 139269) (lf 3195173) (lf 1022425977399590938) (lf 139269)) (node (lf 11879653541) (lf 126450682675205) (lf 1044917583901622294) (lf 11879653541)) (node (lf 6107537483) (lf 100066162016310) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777095) (lf 927841585507975222) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927828394321764486) (lf 3408207) (lf 124807186710584) (lf 927828394321764486)) (node (lf 11879686289) (lf 1144014369970962486) (lf 118753161838624) (lf 11879686289)) (node (lf 122609573945487) (lf 981879282806931500) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980517101) (lf 9371981919621785370682) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797335) (lf 3359091) (lf 8117234002149041668108) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 1144027563506122757) (lf 7674701309857208188966) (lf 11511025036863824265240)) (node (lf 52232641372183) (lf 837768490630152238) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 1080983764853276756) (lf 2056419) (lf 2056419))) (node (node (lf 158331889188880) (lf 126454441500774) (lf 6494001589552452780046) (lf 158331889188880)) (node (lf 1556656) (lf 139646433263621) (lf 8560280156475442823248) (lf 1556656)) (node (lf 16980353243) (lf 9371765743541136310324) (lf 16980353243) (lf 16980353243)) (node (lf 8523604031) (lf 124804099473422) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384581) (lf 3408175) (lf 124808529051680) (lf 1384581)) (node (lf 1417261) (lf 837768495797583924) (lf 7674692293861860409366) (lf 1417261)) (node (lf 44535388921925) (lf 927853684028194892) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282128667113555558440) (lf 9298140897932261146678) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456909) (lf 3408215) (lf 882808887701962812) (lf 11879456909)) (node (lf 12550856883) (lf 1080966174076698682) (lf 1044942872669356064) (lf 12550856883)) (node (lf 12396716465226405969936) (lf 819749695819005996) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735087) (lf 1135019264605585484) (lf 8523735087) (lf 8523735087))) (node (node (lf 1270046982567772170) (lf 3506557) (lf 990868890009731084) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 131950321729620) (lf 7305793455477668479024) (lf 9224227824150620029082)) (node (lf 8191327264458147414166) (lf 981886979388424238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 1144031961552814166) (lf 2023543) (lf 2023543))) (node (node (lf 8338730055520019054755) (lf 837764097616855084) (lf 8117504219226196017166) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1144046255673950320) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587351) (lf 9298077846437966217268) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 1022439170734014478) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p38136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144430e85090c3e2cd42068b5d170e10042f785cb27a9444e1c6838b13ed2dd63ab86b70e9e1a2c39784550f4d030e061912329e61d3c3ab87a90d1a1a2c3d5912516ea2f6c5ee94da96eb1f043df82e729fe53bc2cb8b750b9a444c30c91170bda2e645cb808ea24b448c1f040c3a24653cc3a787570f521a3434586830ce21eac3e087bf0f661adc89280c307120e2c6a88fa71f1e3e7c17094df29d21cca892c7c3224a0f82061c7610d861d3c06183290082540c5ee9500aa070e340208a9514365406a6d83e0952b0b841f040c3952a38bc549838d011e536c67a80c3056153ce3ab874f29cb167c3d55145876e0f7a891c74f0eae1ea4345868d0f56539489187bf17c62f8435b859f29de536c28c8732a2471d3c3ab87a90d161a343d587c10d6e448c399859f0b2e1874284861f0a3253f479891450b9a53caa7ecbb7176a023a798c5ed0bde3cc2891c3d70b3e1f04a7f87c3224a53f41de859716ea173489185ed17322e5ca6d54ff976e2ed4a6d4b7596ea2dcca6d54fd94ba296ca6d512595f22bdca6d5123a24a186489154fb8772370aa7cc0f305b653de44381e712462152a7ad3f3112553ce7ad85cf0a223be2a78c81312d623aa430c96b10c153be5f08be3011d53b607e808ea9cb539435b87b30f7e3e9c3e08f8f0f863b5ca6f87570e9e1eac3d486710d1a1a2c3418f9f29d20f5c39954e9a9d21e0437b863117ba2f6c2f784630fc2262c4c3895d12f224e448994c31efa166c0478f650a2a51dc78b54eb8a32023aa74c5091e85539e4c594cd298553965ee8bdb0eae1d3c3d487ab07be538e34594e18b3e536aa6fc3bd1b8153762f78f34a9b70b9c172808e86e709ac1c68372a9b30dcca6a85b8a9931f042e185c10d725322a03c187280d535e18383052901535645788b51235534e3df87970e121fa2480c96f120152ce37984f50d5252cc26748e5924a2392a68c103011d533e45a88aea99b257449c54698d5251a445554678f760eeca3354cba81a25d2a64c75b0fdd51b6318946ca98f03ec06d54c58d7a1d8c2e254c3882e195aa60c6df0fa152fe3e182ff07820e12a5ec50309d152ee23484b2a973114c04754858e061b1a9f1c7c327c60e0c9f28305060e5212423c971108d205640a806ea7c71f0c362827904f64f8aa5bc851113b25ac44e54b587325272a59c94b12f2237aa58c90d1143248c450480d901a21caa57c6e10e5d52b64a786a8a9571c143f354838f861d9c18283072906171a4bbc7c30bb2064c2e185c10d8a1d9c1c24807900e25daa54c2ff28e952760c3949ca937526c48054a58dd25292a53c2750742529606482b09223261448854a387461f0c2f054a18e0a1fb2a4fc11b02b152763e182ff079a0dfa9fdc7c3033a4fea2c2c7a1029e0d622bfc5850eb615faa4dc96f1311526623a84710065525e21384ef09ca03f406c54958c621972a3cc46928f1524e3cc87e6a92318dc31d823a929324444a485b10e8a1aa2a47c80d12921aa2a46c6a9058a252c4bc887ea9171f3448cc6a912ea26144a4480b90162462a44c0c90565521e4bc8912a90b11e4a41c47700655206237846b0065502ea058912a8ff19cc32c547da8e22622a3dc6390c7600ca9fdc5290c16171a46dc95d11b517862f093faa8f31ba4a1754778a42172c2d854758f42053c1a948a78c621aa44a5880710fe24d44c382cb0cba13343f048098c62229c4558807101221fc49a894f0596197426586a8a8e72204a38c96f126d51be13382d305894fae9f586a8a8db105c32e490392722574481545d8fc25174162546b8d52245ca34c95d129d519e17a836ea8cb09b417a8376a8c7147c2b15461922226144ba545f92ba220aa2ec88312ba262aa2dc113026d516602a8238a8af33dc67d87f119f151561b2806f113e20564aa8814a8a70154330823a865f010c12c81f5043d0c961928755065d514602a825b0471513e0b28109025a0784a26c833289725cc42754498a521702a23c0ed03b9511608c81170ed1510e17c837ca8830bdc1a9543f8e3e13f2a1ec1230b7614caa1dc1f5043950e63bd8328a86f015c1f68469085150d6a1786c70f82067aa18d43125fe10ec98652f9a5f210d421992faa5f34c0421d92f8a60f50d4983843325fd50d621c843f25f150ce27083ed085150c6221843f25f550be3e182750d8d50b61238255258d50ae0d081a7242150a602b844d011d509e38d871f2619217e4b9885ea8470154a11542584b201540fa823ca84708f400d808ea843015412d823e919725c4465541f8a1e023aa0ec6070c49506e40689750f9950663de85e5075e1de43e9541788ae023aa0ac76f0f6e1e0c28f9413a8221f344ba880d114a257c1b786a30e95504634886970e960dbca07c96312de22a2a04c3c328114fde3e085f727ed066e46e86a9101625420cbc197033600caa06c9851149502e4038986a7c34f842e354098f86501e13a839707014fbe31787750dae4fbaa02c14f0b01500e17c832ca8031ef437383b50ef21f429ffc2cd05154ff63e0846d0b894fee37287d4a7f311443d346098f8214a430493f788e616fa9fac98727e725e445353f185de0dba9f7c20f0c914fb6354898727d725e44a553e98f7214842e685b0a7cf0f9c223840e930726144c153e58b8a1d9c1c153e38b8a4f8629785310065) (ReplayFast.packedGroup 6 0x522e3ba862f059a0b8451486d704ce190c495896f10ee0a2c1c3838907b60f0458254238516506e495896f10ed448e32e868317da29bc37d867117b618bc020804328362a8c3bd8fcb064a0cac56c8387074a0e541758789045228a4582865904ce1eec1dc9122a8372f6c1078a29281f0b84886531d8cb2448ea83836ea21b010c01f910787560ad287bc6bb0e6543be13682ef28d20dba875d45f115542f6a07874aa13717f43144fcb8082010c17b832a90fb261443e465d808601147e5865d21322e147e586b50e5e426c5ed4ff99ff201ba32ecbdb0cba1dec85e50e587820d42870c5110e5d42f6551820f14520b84857503d8e0a1fa27e5d03d0cba3f2c56c87550e9a27ac85cc3c706a142ce1e383dea15f00fc02187310d760aba81ed03d00e2006c03f823aa13714442008b32a07b1c0c39785090cba1d34381866700e2007404084290b2e1eba7e5c65d0e9a01c400d807f06623f2c5f68239126d3f2e3a680c31f96301ca5590398c0e27aa7e5c77b15462f6c03d807f00fa0cc4040864b2846005c038801d008629bc7e587310e5e0b842848a2916b610ac06e84ca9f9729bc03d807f00fa0cc4040864b284600fc00b8071003a010c35d870716b610ac06e84cb14520b8415744cb84ce1b5c10784ca9297083c98b4949a99e0dba49bc7030cd11976061865d180e1e3ca5587050f4e1874397465d8cba2d6c3d9c7070a121cba32ec65d0be22ea435bc7930b2e1e9a32ec6fd0f6e2f6c317840d15b21e143d4879117da29bc1df950d0f2a1adc56c82290cb91ade3c8879317da105c5d444cb8f021bf43db83bf0452476498e84cb114d10363ca87a8819b24dc4b788e08187103401f80432246030c36180cd0e5a0abc28886830c5e1f043df87b30f861adc36a8949178a301c5828bed1452117c13586f70d52253c4ae89170a122d6c5c285ef28ed252636a86710c5e1f043df87b30f861db44a58fca8e9f257449646b78c5e2ce45958ae11666280c59086f704d61b4c3b6838d0a122c447e585ef08c61734a0d8948819b103401f804522461a0c33880c30c5e1f043df87b30d821adc3e18733096e0334369876d05c21d3c7e5caeb14162c5c5c58b7916da0e3413586f708be173ca45474f8eda010402187c10f7e1ecc3b087c30e9e252c59c8b2b15c2280c5908a410f020e342e68521077a504c177832b1501252e3b686d3008200fc02180450c5e1ecc3b0874f080217443208fcb202e426c495896f12f61f341c38287062e0cb44fb40cd859a18bc5e28c07160a2fb459987810dee0b8436a845f145229bc13583bd0d5225344a7894b12de25744bc8937131621fc81587e10592104c2f780cd09d22d6a819c6050c51034602480d0a0571bdc32b4ff192d6204c0374b7591de077c459885694ff13f4a78806e94030e9c1944757925625bc4bd440d8186448c2068a7f14021adc3998b750eae1d3ca7294da9fd718047f2c5970c5120ee4b8883a959f167c0474a018d6e1ccc34186710c5e2b3c5004fdd92f225843a54acf8d82014435b805709d2015402987c10f7e1d843ab874f0f560d545678fdd206640ac19a83d720793f7636080510d6e015c27487bf0f863f745b28ae707763f9419d83d721c93f9602a83d721653f767ee805500a23fac19d90bd098a3f927f5d0ef098a3faa7eec05700aa43ac19d90b8959f162456f8ac7159e2ae437b85ef0b2e2b0c29184171205280636080510d6e015c274805500a61a343b0875706aa280488690e11fe242bc88390390676131455c4a0180461d843e1874f05c208741938a0094ff448c5ba8fdc940327e4500838f14fd27e61c5838d13f1436e0ef950f107d3f763ab874f1fba1eaa866c0f303cd4306483883392e620ca825c45d092d410e67d838b1a3140be21e8592a00301bc05b8ff9aa0220427eec5190e5a1a342cf861d0a12165ca8f942900a601448608ff9205e412c7ee9043057213345234ff980a243347fc95252001433686080530eae1d8402a8355219a549487b952321b554962af9524a19b014c3ab876100aa0d54866952321d554963e087bf168a2ec42f78b92a183015402880531fca40ac85c90c10abe13345a2552386760ae451d54e1820e04f2206d1230d1a030c5ba87c10f7e1d5c35b874f29c21ccc3d5840d2a3d512e0b98150903b512c40e5521885a13baa8fc59f29d554761df8d84a24b39148928e92aa371e043c48e92aa330bbc17a8ddc912b25bc44a55178eea54564b789630e95222e4bc888a921325ac4845513909a20964b88824aa232424a87c96b10a15376a8794dd1eed543e2f685f11e7953863ab874f29c21eaaa86d47d0fc1542e3c086f709d613a42f484130fc251f432b55098bd218a2a83d4cd1155541602494ff80de204c4b594f390a2077aa73c3b91d25240e3c385631206195aa70cb750f7e539c60594e0a9d3172c79254e7a2461cb4341868d0ce2030c3178b750f821b0435b859f0b2e53cca7f94db0f061ecc36086b70f86014402a8057160e2fbca7484e90dee1f84a738b5caa0723a4a80c973103953fe5d694daa9e717a4a7985ed0bde2eb479a808f01f613aaa79c5e9178e3ddc04785f101f613ac79e54e98ec21d5c1db83bb077a0d446b954df877644961de8d72a2471d5c3a787a8881b2f1c2068c0aa22f0e24515440d804a)) (q (ReplayFast.packedGroup 6 0x25744b788b5124e25d44a78963131e19043e686a90e961f842e4851d0b4e14d42f485bf16d9132e26582d113e5132ea9a89b72452132c1de8add145e27bc17090b2899727fc168c2e107bd0b3e29b80c3136e266c3da8071003601fc1db82d1066208e4a9182cf146a2a4c53e8a990c5e1b4c13682f506de08a43c486fb115620244ae84cb15050b3e038807f0036030c29b89b713360b4419882392a460edc3da91070db60b3c52d8af7179e099c9f8863104521e2437d88ab101225745a684cb910624e438382c52a621962167c537018626dc4cd82d1220e0bb41db87b5041e0b3c98c8a3c859f030c29b89b713360b44883820f0c5e006c00b86db0ee201c403f83310472548c1db87b500f600fc00e8043008a020413382cf27e222944c2892710e625d4a99864905221f3435c87050e0e172424780dd085612ec5958b1109962ce2167c20f2a4614dc4cd8041007e00d40218045133a2bec1149317243a4c6c8c083d7255e4c540b280ed059e079c428896b10262bac1ff806ea20f01c403f801b066208e4a9183b7136e1ed48838a5b15ee28645e793f105c218c411487890df622ac857895d0ce224e432c5107807e010c933910713e5499e369862f05da1dc4038807f00360cc411c9523076e26dc3da803f0086499c89191d90f0a1bfc17090af055e19c413286bb0e66144428488a727e2229445588a9130a25744b7892712ea253c4b186410f9a1aa43a584810a6a2c5a453c6ff0f0a2bec5708ae504521174453545584521962933c3cb281e26aa4cdc03f00860e1c496911314fa0e3c4ff492d85c20ad2168c9b724ce0b4453c83c713610b4636d83b70f6a00d43b8892d155e2b2c4cd8a3904da0bbc9f8862f041e22944c2892710e62224321864905160c6c18e8255087e0b449aac16728a924b61db87b5125a296c57b934da7e222944c289752a9524b61db87b5041e24b451e82ef263309ac1b788a5130a550c525492d841e18bc1db83c926321dc436d87b50dfe099c99687cd12fa25d44ae8985125a21e44a788a50c86192414582910d524fc4338848315c214441668736a65b099c107862f0ee21b6c3da85c92a564ca417793f1114a261449388732a861924148848f162d4ca657085d115d5203640688a4a6332f8410794f0a4cf00fc0219267220e27da933c3b7245326dc01f8043220e47663da89f313fe28649f888a5130a25d4a9e518d8ea615ac3d5512397c228bc17090af2a0e19c48918bf2936f500c038807f0036020400e95370472548c021803f2a7254eca9a89b723b248a41c78a3515522a641df822926320a1c8c652298082010c4f98a2f13ee287c1df822926320c5c91451d980e201fc00d8239007e010c02291d926aa1e149338a3515262a6437f8267077e18bc114935b2632463431f82830cb24c86a3982c4a4cf01c403f801b04720104021926714b62f3c1df8229263248a418a934ca4cf1b6c038807f003608e403e8019041e4c840a89267077e26b2933c0432632499c19d9328a6430bb43b8878500e201fc00d823900fa0064021932d077e54fc18d8335066e49843ef81550c024c82a9fc62f0f6a223c448895d116a24b44c089690c921f343a5853514954d560218a7315522f845f9820f2a7d47664f98a2f143e0efc114839926a926de021803f2a722b2c53c8add147227ec369820f0dfe099c1c79541051626dc51c807100fe006c11c807b002e010c99682b7057647643ef80dd0c0a4c82aa0c38f041e1db4369862f0f6a21dc43d896f116a24ac4c089530c921f3435485c9090254ac559532d80860e64996553b80e201fc00d8081003a54dc021803f2a720f0ca9d954113560e3c4d85541878655044eb554b96e61b6c3b887b50f9a17242e8952b164d5506040807f003a006c0389537008600fca9c82392a460f0c4d59541136155263da87cd0b921744a958a80aa83083caa055478c5e249c32195458ce21ea2aa1c76d0da618bc3da8927111225d4324831d0a7e1f32aa0c3c3008626b44ee953f84520e6498b553d94161db436987b50f9a17242e8952b140554ee1e189b6aa4718dca91553985c209d415755378f2a0bfc1e090e506a6524411d86830e061cbc3d786670ae2142421455358f1e40f2a99c62f124e21cc321828b2a6319c41668730a64f4c9c932833b262d54be447952d92ba21e2a95c03f008a144425e552988c64fa2a93c619036d500e1cf804100861deca0155258e0e142427653f184da4fc2a91c6830f2224daa87c2cd0589543638385090e65541e34187030e6153c6369862f0ee21ed45398b0b04da0bbc1b788a5130a249c444897529cb192418e87cd0a7e2e2aa45c5230bda16ca471c95d11c5448e369862f0ee21ed401f80451616448c539826d05de0dbc22d88a5130a249c4ba86410f9a172424084bb1671448e5858a7304da0bbc1b786fb28d13f2e3bd8fcaa21b1eec13683b906dd441e1709106a1170104021894892c30c6c32ec92d12ba223a29bc65d0d060104038801b008601fc537823b224614dc5518949874e0c9229bc65d0d062fb437d8671008a2f6c317804100861dd44a48ad90f1208a4176908b2636487432c893512f225843a58537170925265ed87750cba19c4317948b221a0f841ef8a29070e0edc1e483c10dae099c6038b050c861edc17789491261) (q (ReplayFast.packedGroup 6 0x23b2468c95511a11ffe4b587fe919f25ac4a048c392d6230a435c96b10d520fe4b5883e916b25ac4674897916a225a448c8b5112121ee45a887a90b3249442c48f9924a23e246ec92511b9254e4ae94ac87cb25741f241f392ba07ca495c95d12b5216e4b7885a911b25bc44648f592de23d2459c96f12551e36459878c919322cc46449479166251a487c8b3121d23be45988ee928b22cc4cb48d591662352491c9231289221e491888690df248c4374865924621924a8c92313291ff64b987fc923b25cc48e48c192e62302458c97311611fee4b887fa923f25c448f486792e2219a3c6c96d0f191d2e4b4874a929b259c3a548bd92ca1d2a45dc95f0e951aa64a986a89173254435448b7929a1aa21f2c8bb07c9216e45c83e490b322f41f24819916e0f920f9c85b03e5205e42c81f280df20640374811902e01ba407c81100dd2016407806e802b201400a480190020052401c80300291ffe3ff80148ffb1ff400a54c188021b543b9849b01660acc1008648915f22bc45a94ab931e1f82a3fc6ef0c6251fa489c98712f2244c2dc436f8f760dba1bbc7bb06ed0dc63dd837086eb1eec1ba47cd8f6a1f323f0c7b70fc116d63dc85b48b731ee42dc45b18f7216c22d9c7b90b6516de3dc85b68c8718bc32146478c5e191a322c62f0c8919263178648a36b015c8da44d580ae1352286c6e30a19512e029944aa94f1efca9a503d8f7e40f2a50c051298d24de31b893690271b8440947bd8dd2529a061c7bd0185501e3e19406a93f1efca5054938f7a5302a48c7bf295552163df9492a8a7096ca29545b84b25162a2ac04128b55126029949e8bc31ef42f054438f825122a1dc7c3288550ce02b9432a81f0964a1d423b80aa08ea11ec0550479090602a8240885b015c216442b80ae10aa214c057085110be02b842e8fd71efc3f547e98f7e1fa23f6c7bf0fd91f9e3df87e68fdf1efc3f7423f80aa08fa10ec0430439170e3e085c28b831f042e043858f860e122e3c7c10b8d16fe3e085be8b8b1f042e247d38f7a1f4a0ffc63b03fd0fce31c83f281bb014406e40e180a20382337c6370cdd054e029815282ab014c0aa415980a605620abc05302ad037e02880de81b3014406c40db80a2036a065c03f019504de020813682a3014c0a8466d8c6e19b2335c6370cd519a631b86688ccf18dc333421b8086086a111c0430445087e021821e8443010c110440b808a102a207c045081d1046022841086fb1f0c1be437f8f860dfa1c0c7c307010e0e3e183828faf1ef43eb47d58f7a1f523e8c7bd0fa11f3e3de87cea2471ed489150af8f6a42ba43cc04310f150163e094c4a7ff0154a4853e7808a4f9a9a6c38707c102ae3df80aaa65b0e641ea47fb8ff6005298ec7bf0f1e02ae30187e68153036405480ab0d8d4c661d583e0a62b10b431c83ef0ed14abe3b481252451499e35f827b04f21da4295852d006548a635f86bd016251ea90ac1bd0372028406551d98dee196226ac4d5236b0fb421551818ea21d643d351238f721eec7675107993617c465a50b98dae083c14550af8f721edc7ce4f8380ae15fa5b6c6fb0f021f825a6c62f0c623e7a286c2e30a192cae3c087831f052b3e300940494c3051c1aa4a558f2616043a987aa8f6305142cd87b0936f1bfc37b8dc688eb00ac23a95208f631e4c2bf858108920fbc21547af8f5e1d343d8499d8f4a05da4cdc94f0c55258e23a80d70161253e2ce8ace929305cc3d549398b3e18a2453c7950d1a1ea2452d217236a131490a487980ee008c10f435980a601541ac48138e0e140c399450d8e0e143439947dd82860d4a283c7070d16141c39747db8b2e283a038c041008625240384537877a0ee456e44cb93f627cc1dc89fe859f18c437d878928a908e650f89fb13e627fc31886fb0f1208a4136931c80e3030c29b89b70f6a005c00d899b059e54d411c8a35152629f4554862f0da609b41de86ff281e09f4265897d12ea25744c2894f114a1aa41b7845b05d626c4038946714f2169e3ca90b880e301c400d807f2922521411d44cb95261db43699549151108e606182cf2a6a14dc4db899b0f6a08e42658a5b15ee2f841de934c8997030c29b89b713360b3c11c820f0c5e1b6c3b895350f6a132c51e8a7305de09ac40987dd0fb60f7c166828b10ee21ec439896f116a26144b1898112a622943a587cd0d520dd428e85a70b92116c0bc85c514a9204e51e826b0db61ed41b788a5130a0f7c43993fe8997083c29b86db018654d44cd82670996204c17783bd10f20a2c441c2cd07bd21e631787710f6a21dc43d896f116a24ac446898129c9204e133820f0c5e1b6c3b887b5007e011458586ff07be0b34145887710f625bc45a892b1302254c32487cd0d52172422d848109762b82265c5371336083c13386db0ee21ed499687cd07be25f4166895d10f20a2a11cc239281e286211cc7712a6a26dc3da803f00e2006c021807f0c5e1b4c265833105da08e4a91881313e628f45398a6105c242bc15783bb0dee19c413286bb06de1ccc45288ab130a25744938975129e144432087cd0d5212045204813936e204c1dc83bf1615204e038807f00360cc411c952305da1b4c3178771136e1ed401f8043224647643c286ff05c242bc157867104ca1aec36287330a12144445393f1114a22ac45488af130a) (ReplayFast.packedGroup 6 0xcac70844e789ce13b2443c7090fdd0b5e408888705ad5936b26885cacbf100c4648822acbb04ec008822aacb70c4c6225659889a10bab2bc6ab0d7212e2b2ac8c91071594e21c8ff0aca30bdcb1444ad8f361faa250c77d0fad0d5e25084ad0d8d0d3e1ab875d069d593ea6688bcac9b219c116562781f2589ab25c3e7081559262808428ac8f04843b4564581fa137406e5643820e04bab20c1f9043d58fe430881f016d58f6084812eac7720f4b1cc833025d21262d28848ac6f002c05c563590ca20dab19c33b03d608bab18c3e7081d58be049962e904f5404413560d825a583409e562f81a258bc4134849821a060409e883f109158bea8080b881b7027c07c80daac5b1d943ac8354ac57097c10f56298f2a0d42a5cc0452971405e01c803d202d589e04f80caab23178cac856258a521602b11c5230a3e3d82b10d0bd12d5587e086813aac3b03a407392ceac37026c068561981ea03ac8e45223807200f401d9222ac2f14ec0975615824a00caa1fc447287d584e0f58210ac230a7c10e42f18a3e22ea101c2f104060c72b07c12d2c1b20cc41e560b8dfe1f82b04c2ed2b6156ee3b795baac0f0bfc1e0837eac0b0f141cc9604aac31dbcab0560586fe0e043ae86bb0fd1576636a95d8ac07117c24d56018f2a56daaffc11b02a556362c4958c875b0eb43e850e58dfe4392afec2ff07820df2afdc70b0f3a109c33355f9841e1dd432155f7878257d61cc83daabe71d0c3f055f1871625aaaf7c2f7287157b61e095eb872a0f6aaf4c76b0f9956861cb95a0abcf1df41d487d0abcb0c0411d55e38d2e1f32af0c2f7064d577e6c1838b1acd5776107831aabb714842d955d988021922aebc8070f995756231870109a5574ea4c86c6aba30efc61d55cf98460e3c62955cd874e0f541ed55cb8b2e5702acac70b2b2956ce35085b091ff1dc436d95b291e723cc47f55c98f1e1faaae3c09f006557163c8866e9b8b1bfc6e255c38f2256daae0c7932b6d56fe07a81e6ab7b1e3cadb55bb8db21f32ad5c2f52b5556e636c9562ab6f1dec3d54f818f121e2c7c055b582e20542ad9c38f0f9956c631887892a29499e1cc87c30f261dec17c9267065206941c1545d8e025172ad7c46308be3bbaad6c38b18a556ae1768decab53148c2908f54ab4f0bd41b8415782e6055aad2c2f9065155b61d0956c85530aa436355a38a3e1502ad0c27506f9567e23685dd0b89567617c8768aa5711b4a95559b8a0256662ea8626ab2f1a243d45595884e1392a1dc3952875564e3cb87090fcd564637480c90971563e3bb9514ab1b19c43d3558b83264f8aac4c1f90435561e0c9839927c556161f38428ab071004ac0c541092655fe46d88f6aafb167434387a6aaf70974a2c55798bca1882abbc0a909d155d64c394872a6555ce405894ca9b31004a6c5571814e0362ab7c4590f5555b613a8382aad70e7c1c155698ac6240448a5567aac616d2070c0a701c152b636a94aca9b3172ca6c8940aacb261ca438940aac751843e655618db61f32aafc5e30c5555761cc837c92f3095c1248978aab71ff4413555990762012aabc0890b361a3c3d755558bca1f4aaa9c6e50f9d554605380daaa9f1ac43e7554d875e1f52aa5c50108d21392aa4c78f0fcd17861d785e0aa8f0ebc3e955418c8254fe2a0953d91f224baa9dc6e50bb61f3aa9cc0fd01bd5486231952127d154de4718916aa6b1c34a4255338a46173ca98c45f0b6154ae2ea85be81571c340555521922e238c268551f84be088aa85c7790f51541e2f287cea9e31484a72c4630b61538616f82dd011d53662a094c791ea2452a62c11b02a10b6e408888705b514b62bf857d0a5a0542a61c5f50a5216faa59c2630d1d52b62008640a92f1b4c3e6548b84da0ddaa44c78f28ef1c343f3531d8e1a4c72a37c8e11202158aa32c0fb01bd5176133895289cf1ae4273543f87ce10b2a1ed3eb1269504e30c87e69283117c4a054118eea551a11cc4cb04714fc630389b0a7cb1edca8548098e0220229f0c70b292d47663dd94d8a31b1174a5950e58f6e5172815c7b5282502a602880a88f6301d43d84475803e11d2481c63112052db628b951e959f1f049f046938d265042530c7872985265e129835e932b1104a1f49858f864f924bcc63123b125ce3db8b6c92e31e84567496f8f2629824b6c75b231925ae3dd93f092d3012ca7049678c6240aa496c6e312592596371953892bf0bfc872495d8f6e522a1b9c7bb06e5256e37a946e92ab1ba4a444943877251924a0c7b928ed15a62b4943c8cb718c432d46418c5e1902096c0390259195e3188656842700ec109421580760852108c03b0421101601e8404880700f42014407807a101a05dc037017502de01b80b6817300dc05c40bd806e02f209fc04b027d04f6025813c8283012c0a0413b809604ea067c049019d034e02480d2845b0134116422f809a08ba115c04d045504c601c8130881300f42044231809a08c2097c039025d106e027841a883b013c20e4419809e1062210c04f0841107e027841e8cb318c432c487592f221d2479c97911e524a64bc89289177261445d4819930a206240bc985102d24ce4c2893291fb261447e480192aa2002462c955118921b64aa886c90c72554431482192aa2082492c955128522164aa88849057255441548ed92aa)))) (q (q (ReplayFast.packedGroup 6 0x55c2be7c2b92e3d5f3629f944caf97009420757c98d561aec15657c790ca2152be2c0fd01b9505e1319416815b02bc05686c68cbf040c131872d05d1136e32f84db08555f0e018821caf831c1c23486e10d8d5efe36c845f0b9e124aa7ac2f5068a53d41b756cd887614e424396cd08055ef63cc903cab3b1f0cace57bb8d4e1a7c47194cd099e1c6432b57b98bce1282a17d56d285e5ede0c7818b28f502a607d80a8ab471744ad157b588ba124abd9c7530eb61eaa4b6c57f0f2625b42be57b18c7218dc3b187590afa5ebe224842aaf5b32dc64e85eb19815eae07394f285931bd4164473d8e7e1cf435457a98ef21f4abd3c2f9072a50e2bd2c6830f5d5e8e17f83c12b4112d6b1884b4af431d541a9570d820e5c32baac43b07c6130cbaa564382ba590abcfc70b2af55e7621497470859591e0919646af37024c07280b8aedb130cbb65799887e2052bcbc03d08762052bcac44b011d5cfe04d973eaf270254bc8c81d01710ad622782b4af1f112426e8428af1b2054bc5c90b0b215e2646a806eaf0f214c0ef5785812a03c47fc9770af070c541b342b58952102a155c2ab0d660ad2bc0d66108395b36b66858eaeff199411e577da1b625a2bbdc84d03cd5de6226842caeef04b44199758aeeb0f9c223840aaee7211c0c0577181e2122405c576f812a02e2babc1652ead5db621a8418aed7057c86d813caed32284421570d82ba58ecb8657678f361fa2bb2c6b109dd5d8e049976181ca0342b3cd67902a55d7e0ee975da96e0d92badc44b08515d6642781e6aeaf041ca2657558abe1062ba9c1130396054a4f8c261285127be4f889ef011d594e0279652aea30064010808eae9f005c00f808eae8710d426184faacbf070cba140138026002c247965f01715d3624780b887d30fa4205574b9fba24d4a4a450b8a16253aba4c3e7287e10a4ba3c70b0cd15d162548410814b0594b1e40a38146029436357438ade54d2a58c59329620d9aba0c4c901a15b26229840e8ba71f2c2e9425984b25b22b9fc4c501a15cf6042808d019600ac2055639807258e2b9dc3e30caa106ab9cc1c52ae10b8e37182e2aa6b05ccaff46118c2254d2a74d4e91f395cde084966f8a7e59bab9ac1c32bfd0a4e084831502590a2614486970525544629d81df2a22163ab99c1730ade054ab98c04d2e5f2044450835eae5b0224046840f005e04dab95c031005a103c0458136ae53057c08690db0275430608481690a7604bc860858eae4f046ca255725848a07ac10a400391a220540018418ae4703cca7f410f821a043cab985b6a89b077ca26812e89c7111c2719584a82f040ca0b5721807a10f440a571f8136033a1d6c6e70ea20eb2b8ec6432e3724a449a5719814e51eab8bc05300aa58b2b8ad0132122437c18b900eae27039c7fd57119196106ab87c15d2e1b041c09d56ffadfe44cc21d913eac270c5cb09570b906a04bab84c0f9013e0362b83c043007e0acab82c0ed2e07025405b57018c7658aa809d70120260c44804570186260c5484a56ff888610fc89556fd81da03d47e756fb813e037216bc71d05ad15b6225856cadf3210409e56f78b4a411ab7ac0ed012a5bce05b881d903a077ab78d40d11115bbe26e842aaddb18fc83c56eb82be04f2b74c04f00964102b73c7590ec618dc31c85830b02136421556e58c765b8e130821eaa831b54200954085c70b8c39956e18c72103ab6fc923102115b631b86390ada10b216bc2b905ad5b7619d9024adab0104b6a4371930e4fcc1b856db8c6e01e403b868eadb341c48358315200d5b5e12d823aadab0454050947aada718dcb68c08b01121a3a0c6c191031a00cab67c1730ae20552b66c8c512155b2e2bb857b0ed151560b89454ad9307d410d557b8cde55ec33353fb82a24fec0aa56b38dd20acaa41c78f2d654f8e0c985dd27c52b3e23685d50b8509ee3b3948284f31b1413c827b159d5b1e0bc96c58a4616e2b61c08f0d1a1ebab60c4012d355afe2cb87930c52145c3d587af0ea61a0c26a857cad7b05442bf56bb8e061a0c39756b98f2a0d4aadcd5330b9e56e2b5bd6b70f5e16742cf8737a9b61cd639b86ab0e695ade30e87aea1c31b848704a618c622982a49c77929255ad638c84cead670f143f456b185da1e2c45d56af878a5722a41c5c708f2520ab56c5290af95aae213879d0af95aa62fa9442ad4f11cc27256a58bea54aa1b6c6a306da3f72b51c70529095a864a988bcad3f180cac9569d8e9e245ab4dc64109265a6646e892ea7f3104422993f8ad2f17e43f3569584c2088ab49c45308215a46229840aad1f262cb46c8e3099d5a2e17b8768ad1309ac1b754bb8a0252eab43c2610d1d5a163ae832685fb0bf40998328a88304e41a9493b8f2a510244bc2cf045224ec44b8344868f5a040b98153289615ac1a3967ead0718e42189139081e10cc8985681823a047cb3f5649ac92102ab3fc7a50f461da2b3ec315042159ee0aa9679823e04743b4482f91aa20bab3bc6ab0d7212dab3ad5c50d1d12f625e86b109692dd607a8b7509f50c161828279070559ce096967186be228441b566f88660f8c0979655080559b632a822cacd720ec09d5669806e03c440244a7894e102ab1cd639101d599e35986c50971599639387230d8d598ea8080bb04fe088ab30c8d5108913b609383150a7a) (q (ReplayFast.packedGroup 6 0x85e1d882f904ea50bc4aa821729ad635e2278410ac1f041c0ae960eaab3556409e58d5b0b612eac69c2f7026a0ca2bdac7090ccd066e0cd97b4b1a3061c1bf58cf87a2501aa6cc52129b1633620b94b0a5cf45d4975848925cd632e31886f908c6254ac64c1d928aa589c0da58c78ba2173478a58c58972614ec2984bab13b1af43b4587985ea1dbcc4e419d833a61e2c61c1890bb217ecc4381d903ae5154b7081b6b1831c2c33358bf8ede1ed4c5d58bd8ede1ed47858f1f3177147cc2e46a38d461d1c1b7589d8a3e6272c5cc7fb103558962cb87932c4962de2a99514b16b17aca9458b38c7e1012c58c03f008206dac57c5cd2bb562b62cf859702a960a62e69828b157054c1a9556b85f255aac54c4012f6960760ce981cb14f1e4433358838802620ac52c5eb29e1628e22e8952b14321ac117589f8e02254ac4ec78b205521b64368852b137015402b866e845708ac4368840af8f5f1c10a58998b9a32f2c2fc52130bd126622f8498b12f08a44ad5895aa0613eac49c1f506a962461cf97fcb11f17640c996a8b11b0344a89d51303bd5e4604a80ed2f21622e084812cac1f583c09d577782120594bbb5889807200f42a4491f8be6247c473585d8c626172c43c4730bee170ac42c4f52f6954f6a9e8648b1071524b018127016606d2c40c4010ee618bc22f85cb0d9e1d3c46d8953295a1c4424955e18ef65782c3fc53d261d5a66b4c9602929b150447c894cb0fb06242fd85c0b0f717d4b5656038b96580ac3cc5fb159d61de300814f03ad61d61818032b0e71a9c1ba5821881e12f243ac875304161c68d18487234161be2fd986d83122b3ac35d4d5275d61a6b1381b6b0bb1e1ca8a5473858a51cc32c54c98312532291bc5e3019248dcc2e58178bc6605ac33c8651005619629086f504da1eec36793af30821cfc3a39860b0c71c243cb8668b0c31eec48a891b2a2a533c3518376b07f114420553af8b9660fa91bc3b1026a4de291ad237246a4ebac2fc4630b6d61062e5845f3081617637486bb2cae5accb8382190a25616e35886c5056553262fc85d92991607ec0f819eb0b3010c01f82aab0af067c08a81bcb0ab17e456758538a1e103ac28c6cf0d963c5ac27c501309b11a425c584b805e067ac24d647033d611e9d68489234d60ee2e5983aafc318c4bf0584588ba126ac21c0ff01956106a35983ea7471b744a95237a75e14ec29f93a2a46b48d429c9236a6f3178c06481bca5334a649bc85a526ed12c66668c69045230f2251c4a309621b1abf0c2292fc160ee3b98401307660fe290983ea9831d3c46d94c0b07f117c2db583d9176249ac1dd69d0c9160e635586b9096560de228840eb06b1e443345833837a03fc90a583180de23bc27d582f82ea04dac16c6731f5955de35d86bf0d8a55dac15c17302a54e268f584cd27114ebe9d792390a7a4e92c14c5210b6d609e029805103b50fc61f88532b04b17ac7c458239f2e3e142f58f46b0431b44147581f805614ca13dc7b90a423f7213cc19d0bf609e413d8384a71f4e3c917853d2705607617f83cd0709606e17086e30e655a163a69684b033044c0a95817819206eac0ac671059a1cd2c09c6d30eda190ac08c5fb301f1764297818d301b17042e18531301711e4019452f8a5e11dc2df43ef80620fbcba4541f85f255b2289c513283d602638385f709d5601e371827505594c8611493212fe96016182956d0439600e13390b8b0031e3c3f449718b2e14a44b857ff889a10a2ac8c50108d25642bfec5d92b155a9629496a4ac571ba4b59962b0561559e22f85cf2acd5fee37a86ff1ee15fe63db86ff04da0ef44a988ab122e0ddc3a485b6ae3b1b2c339971d2fe95fde85c898190f62602a75c51729d55fd633982ceae970bbc1c49688a96318c4ba5416f82de52c2087c527021d5fb62288410a7cb18c49f246c18d825fb2be6c1652f995fce22a9744afe305b4a884003809e000aa26c165289959262249648ace7059cb39531580ae4c528c6c6cf23195f5e22297d6afa710dcbe955a38ede568abb5c10d2ed51a960af81de86db1a941b648978f12225ab25c44f2c9553663b994d8aaaf022caab544f8072513abf7c2f52fe15d2638497ee8527059c149573f81d65cfaba0c0eb2e815cee21f973a888f111cba45613848a584ab7ac15f2de95f8e0b2812eac5f0394b17566d849659b2b3ec24f2cf958c62299630aafb1e44abe559b8bee566a40cc633103107ce31a81f2902f18d440b43e58c660f9242cc63310b1216e319885a932b03dc4ca57df82e65f8abeec4df2fbd5ee622697dc894f115c25344db889a136abbfc3b32f715d4e0b89752adf70974bbf4a618df22982b08c25f2c215876075961cac3303dcb0c49798f0225e24b4c15d12d1259e3c0896692bf1e544af49438f76250a2b4c3eb0ad15b8607c96faab0b1144b7048878f2e221a357c4472b09135622484d481871abc061545b83ea516aa07c043281d5fc613583bb06dd5fbe3cb957aafdb591c057819ea9af5204a6b818b07055fae1da87d4afd31e3ca4857e78f365242a6ad4d506e95f96a0587e08437097c10d57e38ae60552bf0cfdd11260d0abefc1cd2a715f76332842aafb703f426f81c7838e5542becc5970afd585e08481692c2d5f5e12b816f1fe15f5629c902eafa715442c857d181f6) (ReplayFast.packedGroup 6 0x12b2283c6072fd10ccec6e8ec115f62bf43c18eb70a3e0ccc76585cd0fe23b6c6c08e9f0a221b842838ea9314a638440583b712fe0b44689990311fe37aa283c6050a0e543449c94da9b03637476083331d9617b475b87830ede56e41c38d810dfe55941db83da86673adc3b798dd1d82147c3c187b515f62bf42fd87f11db6652c74f85d127aa674c31485090a2e146475496c30be211743d780890e5a3b4c20890b30802661c720823f274e0ccc9b259d395f62bf42c4861f0b3a167c39b86712a823b4a9eac5fb32963a7c75b98dd1d8214bc31299710b3a3aa420585f127aa100476959d18f2a1eaace7c5fb2a5567361df98e0b39724444a058dd8f266374ce4c5970f556376a0c98dd0c022bec57e87530b2e15f42c081450c52112428c96c2b38f0bb43bb8fdcb1bb636476f8edb0fe23b72a3bc7990b2e51dcc6e565d84b607eca2c483f907e21acb2e59c58126033ace1d4ad08025a62ce0c5110c5566162c4853d330950f6a1e82ceb37f2004425817eb37b064cc43593391fe0e3c107993312f566ee29185eb29c966e649588aab36f17acadc599b8dc2666acdac1072c7166ce22f8952ac9b0914b2658b3887e62cac04c509301161f62ec987cb2c31e0ccb055d98ee65762c68c3c331a158962fa9624a95b1dcca5658518d9a6142afcc6d72bf166c636f95e6ae6300ecb9849618dae57e41078960b35f1004ad159adb1be03ec0ed434385ea0d0c88648958bf2175ccd687cf112a1d3435c9696b35b17e435586b12d2e1d6c2df546984da51a488654858bfe5212cd5c607292166a62e89878b34f17342e88f10b34b443461f59a38bb2668635c85be8b8317940c485fb0b81667e3008624afd71b9cbf546918a421734ad987cd0d221a54a8a891527d15ed63cb97b4a1c3144425c84bd2cae11acb6490e0b33b0eac6ae599b8a221ccacccc3b9187d665e1c48d5c8107022c04159958e0a606acc9c25f07c11df61d9877caaff55fc24d59918bca6442cc7c5210a3e3de2b55c3b9187556562fa852908e61824b55861f2b29066e22e819a8107020c28d598d877235aacc3c62f0daa545446c9986b317533c1ba48039246200ac6cc79907966362cc4c5e52a99661e4a684010b126616249998389e218a283ec4f520f9443617a910cb30350341ba597f83120752b51c5ff2d455836083960cb2fb09b41b758dd8c521e642bf844931b965ee38384e8b2f31b3c69355d38e0e574ac33c03b30ce5c92c51c6d9314565d631786d532e965de35c84bab2eb1eec37f826d12a565ce3dd826b0da2254acb8c50932df1814313596d839206e2ab2d5650fc16386aa785ef31c165ae1ea82d0b2d31424cae5967a90e16d2cb2c5fd0c411df63be9554931f533c4c788ad1016148c2f687e10d3a16e2caec5d932b959360f5964d04296186c3085b6a95f1c1ca57596389125e42aa7c6fd0bde1f822e0c5c10b861d4caa759618dfa17c43f0595d8bee189acadc6ff32b5652e2ea994a8b2b17d42ec995d0b29657e35886b90e610a5614a82a10d8d2036406828eb2bb040c3134595ad4a17d42ec86090c4a189c2ca851ab2b71bf46cf595987aa0f72cabd45107c1655608a982eb2a7144439a59518c62593c167594fa99a0b3aca6c5e332971444313494d8c5e10044a658f38bb263ca0a5c1830296075aca4c0c108de12e2ca3c17102a9602e2ec81890bf6602aca2c26d2995650e36994cab283099c169828cb27f50344b54895912a1f3ac9ec2f506ed64c60109930b2771b8c39854cb86de532c3e6593985c24c62c9bc1370112087ac9ac179128564ce446831ab26301d409b592f83265812c20c08305d1108e36e984087e7108c1f9592d80a601440e941e382f605f40f1592b850e580a44ac7530b7d0d0e11488a9112a0d0ac94c9890fc164461d7991083c720040f155b392f625d4a8a89112b65078e42981e183c2019c0f154af8a0652baaf1d3f3100e578c1b759278f7609ac9d1c45d27456496c1e94acb247097411f592185c2204ac8fd40f06a9647636582d32bf2506ea0d90b8b1831e7cc60591b85de0c72c8cc20f2bf2197418e45db8dbe176c3ea56f185de09ac10783752de20c72a3ac3c728e912861d984a0b22f545448a85b08a8b1514a6385b0b22b1edc31886f72d41644ec858926b2231b7c3ea590fa81a249ac86c2f706a1642e380845d291d6426107954286e70e341b99560b13f118cc4f59078d760ac223bc76730ea11dc2e3580b83761834b7081d888f314bcc0585be8323064423c85c6b20b1b8c15858d187326342c81c3a707b5581e0c983992c0d6406177826d06e963fe3658952b1fb0424b3958fbb17e25eac7cc1b9037a02840cf58f784b60ba2c7ac79b079240f2be7c0e92f9d61d61809874b1e7062430558f181ce077ab83c6c508ee11e4b8380328c1b11cc30654438dbe1f3a306c60d0b85182e305944286e7532c1b958ef8c621be448c58eda7e61a8c9f558eb8b7e06ac2e3581982e26062bcfc4270f3a5e7aa46c6310df608a4a4658e982f24ebac73c229292963962f794f0b1c7521cad954d78f764fcca6b49378f3e24dac70d40b29c9637e0ed81d7014e037205dc09301ca02eac6ec5810afe14ac21558dbadc20752c6cc6130fd55dfe372977ea7c70e7c9f1584d8ea21f42a6bc6a31fb950be37085033099))) (q (ReplayFast.packedGroup 6 0x428c18a9672b4bf1e1c32c4a018eca1d445005a5d8076093ca7f5a1d8d7a1ab4d0e5a5b8ea210324f8c9f10ea25154d27840cb4b30c4462b49f18ea21d941d38327026a1d6435a840d0f5654ecd26826113e2695e22c9674831b18ec31c818cb4ab0734b995a4fb49e58b2a83c6ad0ea2541ad29c2ef07160c6ad28d00d0a7a4322d27c25d27fd693631b9a4b810e021434757198c6e54943ac87512e3106360c69404853b18ec14e9a4984be0872d23c20f1ab56176c2e88a8b48b0bbc3ba826b041e42e4a97831ab47f002cbf1591d85fa02fca3d57658c6e1d643a883e12e331eac22c94b2aadf046cb8c553b8eb218dc3a8825d2a75554e22c868eaa7755bc34755258eb21d443d454ed86260c5499854a984ce6472a21c16503b92be622a94ec95db00c411b842a912b03540ed43cd879a52a2335c68b0d1a023a2ebd525347e01cc02b805100f216242cb85e10ef254ec5768af115c62b9ca2188950bae2bcca6c8af88baf175c33548958be217ac587889515e5510e28d861f288554ee3bc84e70c3e1f3c3559764aa4b165cd238af32a4a1724aa9552580a2015cd1f9525348a2b9cd238af315e217ac58380553492105c19995932a4654ec5875a49b47e015c2f193dcb48f5494c3789bab48b14042735525960e54945809a3f0fe22c3cae483cb137554965719a3f00ae0154012805100f2549457397e9161e165ca918aed08162bc419985f1082e2be420093caa97b1c1c02b805108d252f2d1fda3f15e617ec4dd553b8fe22c02335caed00ae0154012807700f21de4a9d87cf15c6102c57c86ab0dbe1004580967509ea19ac9e38417066568fed1f86192aa5626e38487973135554e57685cd0b962c1c57187792aa568fed229a3f15cd691630c861d0bd201542c49a451376181c30085fb161e2bc457987830a465394c7089151202158cd2384c526da0b0451f5a47876e0154028805323ca0cfc1a78ab0b48b015c0288053250e4a2c26291c2b47f18144dd44d78e0e1ac426b872eb01b14bc0cb980cb14f1a0cc5359e18db667824f8c04313e1623e22596cf0ae200bc214460d8bb21832a64cb5716aa00ca4bbc977311e68fa4bbc977299268fc0c98cd33486621e2ec9886b48732cc2f88c98b483175428084bc92ef68fc2f483c312ed556eaad80d0b47f1764a648ee3347e3aac2f88c7931e63b0ad1fd887031231e2a64d4c9079631e41e294c8b47b17642e154c9a99217a44bb54c9a99231e2d1dc093311968e619d822eab6b044cada579580ae5e521bfc2f906fd68de0e09726b46b18ec12090beb4671bec162498f8f06263ad18c3bb30f11f761e387dcb45f17fc3f55a2d88c666eca9b84d2b457178c25d59f3b3e6262ad14c4490859689e1778771299568963c3946cb13b503488647c18f8262742e35a238f021f821a1c78906856886ba59a1fa7ea6582ac7c5212b1d63fe31798feb43b030425d5a1b876e0b4239ec73d2a9d12763a287390e7e1d1c8154495893a1a5424a44998db2173c24c54b7a96e079ad0cc97d0e9e57e2d0bc38d2fdd5ffe36a876d0b9e1f32875c62f0daa117445c43ed8cde19a41f697fe858b0ee4886822921d60b12d0ac26104395ad61079096a8db1be4a3654078786501a457c0a100651d263a48741077a22bca4553eb8df2105c31888b727d651c446f96b514c1684e3bd804300820caaab5c1872ad551d617b9474b4230f242565a0f9d4e66ec75858d58dd26352d06c7032af567c631799f0b41712cc0d984b68bbb11b42ee5a09a46e3302d03c6c50965681623686e10a221772d01c5d9298568061e494d2b3ff32842f68c9eb3fb104ccfdc70709c967e614880ef051567de07b80f1051d67a61de99e8b3eb0f1c1ed59f38e9e52b2cf8c6d728b967be0b581e7296e0d7ac04c473301167b622e9974b3d70ef461e59e984da4392cf3c6f10dfe36a2cf2c1a90965678e284862885031a9c14059e184ce4faacc2d9850a81677e200819ab3bb25d43e6589f84da627acedd5290b9a558aaafc5112abd67663c287e0b3af148420085cb0a91675637197c90e65674e30284e68bbb177425955f38f6e1bf422e89531156262caf9836e9d3f117c2e585210daa10043db862f1c822504a6c8917122a1d3c46d895311ea52b424d84930dee1524128844301e205a474f569988025a64aec50bd8f6e0bd485e9466b397176431359a382f26372cc3c2d30591652e3398a60b20b040c28d53f78bb24fdac6ed3af122e1d3c46d97e4b14b1744a5687570f99620e2909882b0931094abd57e5880252b438c97beadbf1814b4bc5010bc6189a76fc3cb1dbd560623985c6842f1ba410b54a58e521b1a9eac3a707c148de1e39902842f48dc10b53a7807200f42a5437f872a0dfa9b2c7530e9a17e4cd1969692bb17b4bf2895c87a30f4476fc6070fd53b7630389389db717dca954ecb8de61bd46d04ec18e0a3ade3c796969d53260ccb042818502126a74fd6df0d0139064a0969d2bb137ae2728d13889610b263bc3ab05c25292373c2e1320917060569848866731dc19999891d6e170476583330dca3a7c22f86e71a263b4c36498dd1d82148c2e58773080217943be8deb041e576472089270bd2672a720c6270c4a13c42c495808b8317041994d818c2a5222199cedd06663b7c57ec60715f70f2cae4493987a6) (q (ReplayFast.packedGroup 6 0x1af43b186ad0c72165c30e861f1cda5b2473b97790b7e62947408e590b9a52ec89b84171cc540ee1718e89075a0ea4683820f1bbd28060cb82e315ba2b7c3ac87510f521eaca719718858b0b8c56e8adf0eb21d9431d87510f521eacb8c82630d160b84173808f043a05d419397151bbd065ea838a012e320b141c381970eb218e43a887a90e5a5b2482c903b1b85416635e86ad341540ee3ac87510f5219c46e78d9727fe36b211ec6370c76096c11e4b09961241c281bc0410c7618e405381150065404e36686d31f49280616283ab14013fbe17a8bf584d6532a500c19719ce370c16286b50d5a0e641d38d871ad65edc33887318e6269aa3d6cdc3041e339a1aec6370c76097411e42c5832e0b145fa90fd21be280417187650ea21eb481b835d34260ca4ada8113039651ec83a8fef012205ac0739513019d0d761ae8d6a8f5b437c17187590c6e18ec3a8833b215a08f412e87a886bb0b8c31b863b06ba0904856435da1be0d7418582e30c760cec81b87ad207602240b8821f20251eb618590df0eb218ec3a8811320265b9410f911b011a19548829a610f5940ee0a881c10396416483a8fef01ce544cb8f4a0180a601545004bf597ea065cb4186bf0eca373c6b5838b1b0e42541c14e35a0863b94ccb8e3a97eb065c53b8bf49b9340a4826865520812fd65fa87510eca0c9cb0a83e097eb1d443b2832734261afc3568219161a0ac43b29a130ea26472586c7590ea20b7c4a787aa96135b7483642c58c6e37240cbc197058a140e1cc83e0858b065c171863716125bb41148bf3058a0f5c2814b098c6e18ec171824121620f0c1eb90ad21521d643b287510f525d941709615064e69648444197832e18dc31d82e304821d643b286ad0ea269b48588b0907ae1f448568ee50f525d941709615064e410a584c2e30c6e18ec1209a6d214e41b431b863b05c60904d3690a902d6094c1998ed90eb21ab43a887a90ce20b3c49a892916123b941d695e71a3257e46f84b09961a2c243b686d30c825c8c1ff8ebc940340dc19d90ac858b18dc7d086bf0eca18eca1d95a11c6a355c11096b4832f69c417a86370c760b8c12082c5070e65f4455874f299a0b3c5f88bf51f4228047d6876d0da6604c0cb8641215242c4836816b1eda093c1eb83ff2e46429a500c6ad075a579cd3941978c6e2fcc7d08bf70eb21d443d5826d05ea0da417186bd0ec618ec31c876d0da6532c2e48a010b7e50140cb965f07aa40ec19d90e294030b8c31b8f970b9a6132162c3e10ea21ab43e887590f521eac22c9a7104da0da431b863b05c609043b282cd29660b84b0a832734e61bec11482c514024222d39c6371f42355cbdb8e34b4e31d643a89544b4df0ee4d36c3330452361ad35c6371b9237343398dc2b4d31804ada5087a0f641b432a9086b4cf10fc222912cb4a310ac8945a49a25218fc84e56ed95be2fdc1148a7683335bb48434195832a0664a3d53ff8ee64ffa86ada5121a9691e7d29a471c71140e35f87650a056636cc68df0b33b3a4c6ef838b1c8d61367b682291cd960b643d8290af6f57e4c87974aac2b18ecd2455399f92123489542e3aa0e0b8a500d043140238ea821d043071e0e346f853ff8da6629284aca7314ee5eda847cfbb20de0a0c83549f1857241b2453c25d04750abe3b186bf0eca1ab431d8639055e06b405f81a72c2918b612d93fe8a075edc1c142e385c660b44538503333a699c4f89095070e5c5c35a86ad07320f7c1db83c7309a1cccd27834b0c5a3b646c3820f211e422415c8fe10a1254e2316c7710db61ed431686ad05de09acba594cb115617243a795f917c2370c0c68f912a1a627c7a25a67b33a27c445390950a0660b47d395f9124e50341cc8ee5228a5d2a84ac7590eca0f5c84a8350b33b667445359ef849e094c84750958c6e18ec84a599d93e21d643b286370c7667bc1d383c718ad140e453850307560e9c67d4503914e0e64cce89f10eb21d9431b863b0a060edccf7c35107be4256172823a8a07229c1d587710f6a229c1c39717305a27c435e862d0d5a18dc6a98a2f1aae34643698ce70df657c413688ab344e1d3c4a985c90c8206341fa84811a9a34a423184b30a0634ba453c2e313e21d943a8832707c258b417088a7212a33ea453c76507c258b435f95fd0ea20b8c19388a7212b5154b8a48a78ea20b8c3b28327305a27c41988e3b1be20e3488d909520ea437c396824f221603d4cf742e3914e27c43ac87510f52010cb8b87590d6a1ab431d87510d161a34d0a82e30e66023c4a4962c914f229cd32c7590ea21eaa453c9f100865c5c3a888a716d9698e1d283e0b4c318dc31c85710859696e844863f2169613635a86ad0e6160b63389a5aac5b18dc31d96d72c595bb6b76906aae6360b47d356d38eca684c35f86ad0c761d441d3832705fa6854a3d80bf05615a0e356984c94033e9c1078d5c93e3696c4f88a012dca693cd2696d30c6e0cc43ac86b50d7a1d9431c87510f5654ec22c85a70d1e52cc12197310b2e5de40a99535004e5d9406c83ab019606dc30c85d909de5eb4b4157318c7227c4b6486370eca1d64a9d87510f56116434782430b4e2804b729a4f2da60cc42cb9a60ad075a0c80f90f52146436485f8fd502ce0c540779730b4c31d8c35681532a6a178ca5d81052b3e185cbd6901f21ea) (ReplayFast.packedGroup 6 0x128641d8393909a078216bd12d20f205b485a913320ba0b5c81f87ad021a42b409e8845121e164216bd133000e405425081ad2d06440483c905d21521d8c35e85c5225a05b4897804100a6044ca2a947b0616030404f90c31fea039c0ef884f11620b5c0e7911d0f960dac1c942d7a0f2039c899905d225a05b40ef884d104a586c25f90b522625ec426682d6894344cc83c8007202a01047e480ed29f640fc0898731000e405489990a90ec641e47e480ed29f640fca2a86bd0d5a12ec2e284a1225e538c31254fba266417485a9079225a42b4bb554e3839a430a899d12d20f205b4003901505b6068c0d08ff522023f24073801101265bca861d0c3219232a42e78ca0a193172c2e88cbea187323464285cd190142d6854862aa15b15342ab82d6a153001c80a81a5036206bc82e910120f23f2400897052a02426642781e0a0530144ae3500d822651ea7f3c11334a90b6e028903685af44a416ac6370c7268a2142d5012e05004613f8287050a4264b0a90c8800f001c873812704a6093c8648b0d2131001e16a90e702ce001c81f810705ae3f2416d812d2152004216dd0e70c760c2c18a831321324404153822085af001c81f810700960b5489590e702ce049c01c863b01e20044096830b062a426458696e50442432489996ff04fe1c7416d4011820e012c89590e702ce00e431b8639106220d441d881508625bfc21a9129085a153409f833106760d7485a400785aa44ac87381670072014c7f3900d106a42540038ff50092203ca80885f05ae426418a8293025a41740828011042222bc7e4979b050e54e48569100915f18ec31c803f115d0b5e16a912b212a00e47f390e702ce001c7fa8049101e5404806883500a6049c3b2863b0c721d4402182d706160ca40968105021200cc82e80a11f92430cbcd42d7824e2c34864804921ce059c01c863b065e5b9411090b5226609fc16b400785aa44ac84a900d106a3f9c02990e702ce00e431d90292192001c84c80432ade4174084812d06160c4c19796e50442440485a913304fe0a9c81d8fc92a0253da003d00d106a40a486482d5225642547f3805321ce059c01c8315052604b482e8007002255bc407803f10be3f241418210a053439c0938b0d21320a4c82e81bf2fa1403616a90a900720b548958fe721ce059c40a804d216a001c8738167201a0cbc84c94232051403609387650c6e1d44185832b2ce60cc4a124fe78862110421a8fe722590b5683c82d520ba0424873900d0616049c3b287510656059c0968833109e2c3486690c8a01b0b5482e810921ce059c806812d106e2284a718366a9ef025407780b6a01b0b5482e90e729c6059c09380390eb21d8c3b2875f0c6e18ec31c8751062a0c4c84c910100862c3410f96e510f2088419782a721920234899827f216a3f24077804d2e06207c7f89653201a44a4b7792ae85ab41e48738167024e0b5407980ed01ce43247e48ff5161a00fc0d380512fb655bcb8a9131207e4224b0654e38c6e090c12b82532266432439684570d1d0b56873816703ce439c0b3812710a2214c44e88852846426458690c904a60b54185836685ab439c0938b0d2192094c0b380390c6e18ec31c96e504420cbc10f913304fe42d4046965305aa44a415c842b09ba3fd2a11c851113a059c1279782a45318742df51058daa5a6a87ec4bf083143e604980b6a1c70c5c09650df8d7a1ab415181b30966589a861d539215b06ac89750a9a12a44aa3d6c4310eb21d943af86370ea244b421b96e70f59429e07299c4a12b03d483c50898a9a18dc31c85550abe44b46899128a0770134125880ea053079c83c500d8862699c21c8fe7b4c244a2586c7650ea20a7419497009403024c31b86392e825d8489584bf099a5ebc89447ada62a44a2398c05324510eb60c2947a87531f7c0ca439b81e653dc16a42e381ce03cc7f342c58eb21d44a9d87a8832f40b4089900c832b18ec1cd83a904420b140cb82e30c6e09040ca908914020da41dc87ad3319065631d839b075208841628197066a42441d6863705c65bb439882c5032e0edc35f876534de08a41c28bf30329280658686370c760b8c120839b07520884162819721120e64cc68a01041e3462586c6370c760b8c12083a90736541c1628197076e1afc3b2837d1c6a69b485643a987520b84b8c4a01a9f63b62398c197058a1cc4ccc8c7c8e63065c1db86bf0eca55721d6c7ad1ad50e6e31b863b05c609040cb82c507360cd419b90290eca684c1d680530e620ea21cdc3ad0c6e18ec17182410eca684c85496ed07361cc612f8b0d2c290e6e31b86bf032e0edca1d82c50c760b8c12090a934de1ad43568a010e620e6a500c63705c618ec12090a92dda5b4a1d6c7650ea20e9c193439ba1f20cd486142c585c63a2416283ad1a0e1b5cd3883a9059a1ab43a887d12bce0e1c1cd903b1bbe391cafc826b28450b1617183a9058a28041d38dde94030b8c6ba83a91d2628041708d0704ce0b141c382cd1d121d643a8820f217221dc459954530252806b8c83a9a28a065e17181971d121d643a88a010f5219c41f09095075a0ea41cd8d071bbe5edc7235095832e0b8c74982e3032e3a243b686d314020f841c387590ea21ea43d586710d7a1ab431c90951cda5b24c529a0b1cb142561718e890eda1b4c33886371d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1fa863b007e5844008905d21be427c028809f0c5a442c85d87c10942418409d900d20360c5ca2744a18c76584484f800707ea1af435696d52036584c13f99e5019504ee07a8011208a128409d44ed84c6027c01f87590ec618dc31c80d9207e0744bbc942902ea160209dc0f50022001c31d81972c22427c276863f227e4174028803f013e51ec082862d2176019c07186370c7204f409d854d067e5de481f91208f8303d400880070c76065cb08909f20ba18b485d8051007e027ca3d810507ea437c033885d10c620d43e090452cd60cec87647c1a21600fc80690e3203513b600880f5032e417431690bb000e0fd486f910b0c76584484f806700d21d9431b875121da0c9c1888e2b2e4a217c44d835f04523592008c011032e10267e091808023039c00884091fee001c0cb8fc1200618ecb088fe10c7e18dc2768fdb047a3f8c32a962d1fd20cec74144ed88aa13b400380e7002210247fb83e3032e3f04801863b2c223f8431f803f00d6038c3ac863700a605cc047825b1fc619547a085c5118e62cc23e851b0c3a52444698fff032a17c420e45c580d601a4491867e89db004420486b50d7a13bc30e803f002218ec0cb961101ce3f8420485c500a612fc7fb80071f82400c31f806b01c61d943a88ffd0a0a1f047f1825b011e3fa40b884ed1fb11f0600383e30c7e5cec466885f11825c94203830b0a7a51547ec45c5897e039c7fb80e7032e3f0480180e71fb6001c0cb8069047a3f8cb9d865511a621bcb198fe8847b58b411e4409800e065c7e080e70022400c31d96111fc218fc02b83a909b210240cb8fc1089269848c044099fb658b47f4823d1fc60cec63181d5030622ba008c01105c713741d440118d5a065c17181a70ea206a43eb800700a25b543b186bd2fb616fc0088179007e027ca3d81050c5a3f0431d961101ce019c3ac86370b0e1f0425f8d6f0b8a1024802901f2012402c80c863f0caa157c7bd45c58b8a411a204c06700d6001c29f812f106220d446588c51b923d6c7b285cf0811372600383f534925cecd2d4d6fa09a42948349021223644ec2af83172c191f060cb8051007e027ca3d818329410b8e04f80e305c603721d4c6370c725eba171c2e300a200fc04f947b020a065c7e0863b2c22038c3ac86b5097e137c26e8ed30f8241347e487ef0752449a3e0c63b032e584404f82e3097e137c26e80e30f8218b400387590d6a1afc3b2863720a64144811905f2e7607ac7e4865511a61fbc1c2905b066621bc0ca83bd2cd91f0631d81972c223f0404f8051007e51ec08282e3097e137c26e8ed30eca1d443ac87630f8218b40718dc91f9235bc06c4fc9839603626e4c0070ec61d9431b8125204e37240d7863f2dee3e326b7c63b032e58447e0809f00a200fca3d810505c612fc26f84dd1da61d943a887590ec61f0435a86bf0fde075c1c28195029235bc3ef911e9adf014401f809f28f604140cb862d0c76584402c8d6f0fbe42c26b7c00707c618dc32a973b066623347e49097077a0eec6b74fc9800e00f431b81eb0c7e1ff40be8f8c9da71d943a887590ec61f040cb862d00b2001c01e86bf0c6e42fc8519067209244e48a381eb07c618fc32a973b19863e3446681cb0ffa0e140be8ed29f83115c7e442e3832e027c028803f28f60414316806700d6038c00380dd097e137c26e8fc1217e42dc1f1855f05c604f27e0c10500ce1284b75813b067643d42af90e890830f8c20c4403801e100a115c22b0275171609c806700d6001c25f84df09ba171489b813d07c60b8e42088d10831065e0798fc105c603d486880e3032e014401f809f28f6041481690d909be0372816c1e1109a20ecb75854d0abe0b54865419780a200fc04f947b032e40b4008905521aa02944199098a1ab014401f809f28f6065c093800707ea14fc86a861f21ad41a683490032fb6451a85ad501106668fc05c50ad82125132854c4351029425607d9738a1130424b1c500d80a6403240ec81d01793f0607980ed1f8141e6027804d216d417607a9712a07f1ad435e96e101b20744272503786465b9280ac3bb03290eb60c183ac9feb0574cda4fe790de20b27e4c6370e5a52ca003c0072b0a460431c96c894030e343e648278a3e15223e7cde31c120e3467647ad8f9641d22e2d143226e157c82342d7877a0652008c053023622ba003d0790f5a44c416b905d0b8a3fd4003901501ce068c0d091011f9200440498a01104e02da3d6c007202a0b5c82e81a10f590b5e2e28ff505ae1f3c30e856d20f244ac89480e72e7e209442681df02d6439a3e7c5c51fea0b5c31b8639226241e43e784551fce12fc2669a509fcf039cb0d882507251f3e85486268f5b3f242e28ff505ae42a4897861d0ada44aca9c91290e631314b1745c5a15244bc003901500a240dc82e87310f5a40fc83c815f0b8a3f24a9c97908b8b1cc47f3913100a2001c80a90370d5a42a43a887cf0d7a12cc3b185c5225e430c30296e09fcf1cc489590950f5a40fc8448051000e405481b905d2ed641e23d6c73122560144003901505ae42a4897804102263f9ca3d91310122027c7e4953901e202e441188ef2e8644a42259a608e63001c80a82d70eb21ad430e87e7226206543ef911d0e6240fc2cb97528e630b5c83c8051000e405481b905d0c3a44c408690892dd6) (ReplayFast.packedGroup 6 0x5e8c3748aff04da0ef4af8838b344e22ac2e4895308b612ea178c2f11f8a17647db89e2941f010401f85d903790bc67e28a3d077e0bc450782f5172f09b43b787c500e21b2437086e3153265f4a65940d0ba2280c7e39909164d2a660208043070e0c948894a0f80fe006c1989459008a548cd028af706662b8499484011f910bc601f804312ca500c7e2807f00360cc4a2c87c500fa006403886b10dc24fec1788a191f7e2c9c54996250ba20bb45cb98fb11fd0bc63e280710dc23f143c2876f0f6e18bc5078a0315020e3cb1282ed041e2c6c1789542941f3f1451e86ff0f0a1edc20085d100fe006c19894592a461dbc022962515320bb47698a0f143e147c11494b1129a155c9354a998802174403f801b066251640228a991f9308a42ec9362947b1dbc3e2804500e2681452d86c90dc6290420089f30ba23b4c7a08a35280628f27e3c7c500e21b848458a8094071b843718a029f8b422c3e2807d00f601fc0408fc5177e2a3403894fd0dc21b8c5908fb514253f16845807f00360cc4a2c87c5008a3f1417682f5146a2a7453e83bf2a4601c45498a990dc208a4540840113620f0c9ad4fc58a42422c3c2876f0f8a1edc7e28a35153a1bfc0388a930d921b84371862f150227dc22f82672d413f162e685210f0a1dbc3db8041007e3f1447f8fc714d2288c1df98e117aa2d543698a830f9a24541c39591165e63a40da4fc78b9a23fc290807f00360cc4a2c87850ede1f143db8041008a01c436486e10dc61f3450189f3143e286420083bf04525f84189922a9f8b01fc00d833128b21e143db897b2b6656c454185ef0bda3efc00d8b5517465e7c5f34fbfaa462f3a7dec2ed15053ee62e6876f0db2558c4a04fb7831262c27dac4010ba23b4a7d9c6e100e13d6e3bd87a89e830eec1c68fee9e0b0bd4a654ed391fe1d5c9f74df58ee63a7a1eec39907b937260258ff49adf1e4434187a6943f288ca918a1e9acb1e1485e4bf58bca010401f83af03792c262f695b8950718bca8b48af8db2559a42ec4892f352126959831725ad1fbe33897b68faf4bf4c3f92188f831de4aa347ad841e0e3c0bc819316160bbc13599812a85195620b94628b0f1b6c5fa457d972e17b45da44ed8c5e523c43990b889431dccaa04409950617bc54643adabf20e24a0d43a9807e0114d20436b8ba20dca196c40127dd0b8e4e885f1138d0b6ebdc8665006208ea16bd79b098a6252149c0fb31ed08f607e844909ba146a0ccd6350525065e33881818f1265420a4c3c9345d04ee36a96c080cf019c9e784c52795019e26684c9278d0166008902500b20044071800707ea1af435f87650d5a18ec3a88149034206bc0d6904f21061f5c83a838303025844033907f096603ac2438fdf0f5a3a8c78b836b033213b483b41339bf217346fa4067802201640a4863b030258440d0904f035a41d43568751035e1f5c841800707ea3f040cc81331fbe026c03387cb0c6e18ec7cf96d7210d019e008806705aa0ea426c854d10924212099c63b2c22001c1fa8fc103321d940d086bf035a0e0c83a86ad0ea206bc3eb86370c5a04ec171908702660ccc715838b1f3d060602c8149002206b40d7906f01d23f7c09d813303025b94a9241818d5a001c1fa86bf055a589ca5d96e08293016401f801100ce01ac0038197034e06a48039083020e14fc09788311196052483780e901ee3f7c83f805105c65f6c1d6907b210a036c1f1855f21f905260089075200e016400383f50eca18ec3a89611029241ac19681811fbd065e02c801100ce001c1fa87630eca18ec092813b200e3f7c08380eb01d241fc83796111f8208f4835819920da065c0d99075062e04b4b1a9724832f08f40089007000e420c29f8b092e19060618b80eb1c2241fc7e081988293016401f80e30ec61d94028813b024a0eb4ab8413b807e18ec31c902880b3016407780e501e2004400383f50d7a1ab431b8149030204ec16a861f0c3a4094837907b210642147e0862d0abe123c84384bb1e09060683f87590ec618747ef82e30b0d052602c80ef00220524204906e8293016409dc0f1002241fa02ccfbb002301ac00380ed01ce065c00896fd1f663f043168fd71f7e0b8c7e683e30caa01647db813b1f7204340a4841d2cc25baa0a4c2e31f9a157c2ab8fd50c3a3f4209dc00705c63f341f182db2fb63ed47ea855f013f5e044b4405981da00440cb96fd1f823f5c0738fb30c5a3efc1718fcd0caa027c028956f00b1027e0038637008604ec5e74059802203b40cb80e71f6618b47df96fd1f823f5c1718fcd0caa014400387590ec61afc3b286371f7201640208171013e3f141c1833306d63f1c0e597532fba15f457c825f198604ee31f8fbc813f0044076819701ce3ecc3168fbf2dfa3f047eb82e31f9a19540038637053a3ef431f809f0396330a04fc7590d6a1afc3b286371f8e0e141998cc3039a1fbc16b8dbc80b303b40088fb9032e039c7d9862d1f7e5bf47e08fd705c63f3432a805101c6001c3ac86b50d7e1d9431b81b5053a3ef431f8059179e3f24a3d8fc7070a0ccc66181cd02921fbc80a8e8280b30044076819701ce3ecc3168fbf1f7a07ac00396fd1f823f5c31f8fb502120b8c7e6865507c60164035803d0c6e024400a88011986235442581cd2e7610740c085eb1fa900460cb80f501c6)) (q (ReplayFast.packedGroup 6 0x2fd4603807d00f6010401f807f01022e2ca778a0f036a668c5e442f1807e010c17844838e1a180c3f643cd862a4ac2055c03515521e3c76f89b080331e3c0558081003a08e42158edf00fa00640a485ff0b2e5af211cc01b003a0204d0084832e9101c65fa803500fa01ec03f8081143201c437086e3047263d46038a2f142653ba11ccbf500e21b8c50c8239070e0e641e68a2913e627ec2658a0b13fe0bb45cb43cd80fe006ca2c952317ea01c437186e10d922e145758a4b16f22dcc58b87b50fb60f32364c07f00365164a918bf500e21b840228043146a529c1db86c914de2b645ed8bed1666083c114840126351b265fa80710dc61b843648a3d0fb6689c2e882ef172e290251ecaf71f6a2b8251acbf5006a29cc6038add16160bb429b8b968027004cb1c4a19806a286211cc0350472286655493f12fd108e65fa80710dc21aac01f8043125a00d450c8239143e301c514948307122c1250fc03515320e3c4ff9483145d286601f8043125a2fd401a98f5180e28bc5f08a1396723ed45c5423997ea01c4370803f008624b400d807f28b2548c11c8ad9147227ec5658ab3159a252e3da8267079b1bec1e6423980fe006ca2c9523007e010c4968bf5047229bc5148bdb17da08a44a5423985da01fc00d94592a462fd403886ab008a00fc021892d0e1e00d43da8a13145e27cc50f8a19290608a411c93170c7e4d5a509c07f003651645fa80710d5600d403e807b007e010c0408a1329de3efc52d948304522bdc8c59317050627da509c07f00365164a9180350086083c98b8a1314e608a45f94a13808601fc00d9459041e01f400c878f335605449934a0797ea00d460385cd141e2f22501c79b07921fa24fbc26d346525963ba95dc8fb709b413589f28fa3019c8fc91fb098647da276c035167210045c54483ab2617fc21444238dae13b201acbf5006a2e143e88bf5006a120c599845d16b6117c5e2842332d22fea3e8c03517ea108c5fd87db09062ccc53786ff0f6e00fc02189f70daa280c514892d12ca1f441c383a5160a43bc5514a03806a2fd42418b3313ee100436a87db14de1bfc3db8267116e22cc9f7908b154527de01a8bf517b5269638385090bee5a9a3edc62f17b5120e01a8bf508463ecc5fd43b5876a524a211c0350846506453744238e1e01ec03f941908460ba41d580350fb62c1401a848313d51f6e01a807b0e1e01fc21182e917b61f6c599908b15461dd43e88041007e283c0da8b85178a05e4c3247db80f601fc174803f0086011437483ab30b668aa211c03508462ccc01a8041007e006400b80452116178c4cc8aa3316206f425e8a29073214045828b5b077a68845d485972d4a1894300819e884700d437887b7008200fc021908b15462e144cc8a2904ce0b4c4d28a0f036a2f140bc8423218e1f6c84649a585a6099c01a908b15460e1c1cc8b05077a5d2c455952d21722f6a4ccc3ab30b124f63bc95548fb7010401f8287062e45623e8c035077e2b641de97a316091cae37484b68d5312349c0457d862a467a242c7790fa100d63f880348907010401f81870369120601f804304ea0e5cb5942f1872e0aaa01ac03516fe422c17843cd871e1b6431783cc85e30bc436c80350f8a1edc5258a890dfe01c45b986e30c5e282c133838f079b083c20493ef090223fc4be952d079a254a240c481091e60b43544409871e1b6449389311166523c43d897b0522121447f43cd89060a421b5c703314d0bc601a87c516fe01c43708b16806b422c01a4203873257f201ac20305e21f1403886e30d66006c03f893d0ba20f343ca803506d62ed450c8a5b152623fc4ba940d165e2bdc17f895f0afa08ec2cb97a486d701143e280710dc624f41e685d10082010c2008409146a27dc54696070bb229f499d93a5248a0ef41b5820b31f9102620087950ba21f1403886e30d921acc3b78fb513e6284c20487cd314a25ec4ba867111ea503420687af0eaa16242cb95a30afa2cbc577457d80fa00641e0981d315510261c38a0e879b2b2c4fd8fb514f100d62d082f1040624f42e887c500e21b8c36480351432296c5498267071e3ee43ef857d344e275c1e68af6806b16841788203127a1f1403886e30ede00d44d2872b146a266420489f704ce3a7a395c7c500e21b8c36486b31f6a1f6c503872b269a0bca4d2c4010c5e117c29085d104061f1403886e30d921acc3b787b7006a14243ed8a35133227dc37f8267116e22e474f88f511ba17a4cc285488fb73ed43ed8fb9070e0e2cafe89fe8fb717a42f687db0c5124f63e280710dc21b24358876f15662c9c5018a411502099c1c7820f127a2c44284996916421734ab0897d0e9e54b43219815051524f6540838f05e62c84520960734062b8458d83bd34410bce3b785ef33b5080e51e8975281a25ec446897d2a5a1d3c53486ff05e22b4c4d2876f0f6e00d400d807f1f962a745978aff2f46288c36d8267071e2f54317820f2bf24fbc85c8953052267e412a83ff07f202644af823b0c961a0449e894700de04ac18e820305e61fea597c3bd2be128f61788ad30ede3f2c54e8a3d0ba21b6447f87cd14460e2cbd18afe947b0bc45698fcb153a01ec03f8bd5165e18bc3698a3d14460ba41c795610b9a2efc1ef959b2d4a581c1db8b551746688457f4a3d94d21bfc3db803f008a) (q (ReplayFast.packedGroup 6 0x1b5c7b98b8d071209ac177820f0eea2e24d29831d04ae059c084812f106a20dc450832911561d3ca9693ef33f25e62194c38906520d921cec38904d60bbc10787750dae25f44bd89750e9e54b4446940d27de0a2ccfc9a53063a0dd421f825302ce422218cc671071209ac17787bb1ece083c36b8779081a39b418c877f0f261e447ac8f6d1b5a44341dc984d0df622ac45494f5299a2a0c2ad9494865344346d64319a82262746d642f18ef60e74193423982c604f20fbc54b0e76150a0cdc2ab056207dc10f40ab802e023c13187a88103005ca0b87a880ff068c0e9407da5ba472c26292da80f75b5c1aa407181d613140694067866e5c3a022d3c5235212249de4041a3fe0b049b6403f8ede1734ab19828806b00ac2379853329100763bd83250652097c0fc821c803309ac406910c802f422c00c8017006a1e3c76f89be8033006401f803480371dc400d4019808200d41e583c5076e00741788239003226b405582ed17ea01141998b7917da2e743dd95f10a3e1e2c4548a83179d01165fa89eb04521e2437a80ab05da0bc43da877100862b945758aef0a3e6332021c38b2be227dc455871b329d010601a83c507920edc17880ab17ea2b6451c8aaf05de57c4454823900322af456698bf158100fe01f80452b92600435586b92cee186c25d401d80e200d43c78edf13c5006e1c59944802f005c17880350f1e3b7c4e2401780f6020403882f108fa146c00b8a6909ea006c52d84011495006e05580410086011499c9243062a4e8200bc0350036005c3c78edf1355005e033807b00e201fc00d82e901020bc423e851b006a005c06e80ab003a0114133959308561f440cd831900fa0ea49c684cd27090c6601f8043229e476c14191e683371b7422e80ab00e22fd427a848717f62f9c3da8771071e63bc3e640678036019c01a80ab00e22fd427a8bfb14461dc41c785ff0bf22e8ccdb8bbe80cf17a403d807100fe006c174870101020bc423e851b0156010c022806700fa066c13383a921a64c8c86793a312fa4e04143804300f6020403882f108fa146c99180ab008248b418c803517ea124424787cd20710ea601a807100860aec169828313c60f2c99a419b806a181c4d5407d808200fc021915d230e0c548d1406780f601c403f801b05d21c0422e808105e211f428d801701ba02ac5fa8041007e010c02291f9229e476c8dc807d23ce13442488283062e0c6446f95d71451006e03d808100e20bc423e851b002e037405580410086066c00d91db23720c548f6401b833601ec040807105e211f428d8035003a011400d83a92b2610ac033846d15fa00d2236c9d7080227221d4c07b010201c4178847d0a3600d400e807f08da17fc11c8429139e275c1d489dc88db181c01a43a98d1e105c33993d88037066c03d808100e20bc423e851b006a02ac5fa8bfb13c61dc400d85e90c26183c5d18bbf2b720e2cc678afe803701c44f1803505e2006c00e807f010224e4ac9945915a610ac5f3822926ce13349b7419b806a0bc4038801b003a01fc04084f50336132426289e30c0e24e4ac9945915a610ac5f3822926d5066e1d4807117ea13d45fd86d901561dc43da8701002e01ec17880dd008a066c57f82ef071609b4af894cb1156121c7f998a2875313d40388bf517f61c0401a83b70752534c2368be70bd217fc2fc8ba3177e105c2e79a2c88db01ec040807105e211f428d8035002e037401f801d008a221c21587d10912454c261914c87530edc01a82f100e2006c00e807f0102132426282c113c6181c443823b08564daa0cdc035002e01ec17880dd078a00fc02291f30912452a03ec03f008a47e4247914e806b00d45fa8c071716066c2e8807d1671066e01a807117fe0bc45b0819b12fa2e2c46d8bf5180e1b3403e8b3909ea62a45f0407d806a2fd4603807117fe066c4be952d05e22d8453980ab00fa01ec01f804500fe0204a7783a9179211b42ea84bb0d561ba450f8a2f09030b4cc0143a98c5e00d45ff8bf5180e1b343da8a7308c6627ccf88b0b090228ba0cdc03501562fd4603807117fe1b3453986f505e22d8400b807b01ba006c03f808117160ea458584cb145e1204bd183971672146ca2c8a0709ea2f8401a8b3917ea301c3da8a73008a18bc276819b23f20afc9b044cb97ea00d460388ff0732281a1d4c03517ea301c366877100fa01ec03f808107161f342e485cd140e2f241d598b1145e1eb4a7742f181562fd401a931d180e132c51782f111fe2e2c2e885cd16720ea45e442f1806a4c74055807117fe29cc2658a2f05a60bc4585826d17ea301c1c5897d2a5a42e45f044cb89960b344cc44cb806a4c741788b0b015601c45ff803514e62fd460386cd0716132c59c86c912f623d44be892b0dea01f403d807f010214dc27887210ce253bc3d78b8b09da16242cb95a3175d1b265fa8035180e1dc4020803f0f9a17241d581bc8a6f00d42658b3914e609b45fa8c0707160bbc03e807b00fe02044bd897511ea5034af88375076e14dc0bc89ef0c0a61dc5d786290b122e2ccd794ee899700fc022850108d21caa178c03500e24c745ff84cb006a29cc16682d305e228ba265cbf5006a4c746038a73015601f403d803f008a01fc04084cb1672140424084bd145e17241c7826711fe5fdca7744cb873200d4038931d17fe) (ReplayFast.packedGroup 6 0x297e01d803d0eea192250ec6d51799268e4ed80c717d6287413a83a3006e00f401c89a3165203242f3915f235a5cacb154a1d807a28744ed8a9716ee14843bb988911ee1d3c9f78bcc93b7031c5f5977f1652268e01b803b179a282c5bb48138a4262223abc5230f0663822edc31d2a5e0a4214bc75716f1031e0638be50fe22fc43c78edf13b5031e14b8b5116b6031c3e5881316222ca45b689a3179a118c5dc8aff0bb6606c50e49a3852e2d445888b2914be1c043da8bcd0c5e2de44938911291e268c1328b54962300dc01e984493470a5c5a889a3071a0e3c1998a972b962c445cd99bb1771204e5ad8b8a818f2d6c4098b73006e00ec0638a1d0522099c52f4b73970a21da063c5c9052e2d444d186e305c22f345bc892f11ba2dcc3468b6d30361ae45bf8b290972031c4cd4b7f8ba22dda5b6c037007a13c42888b6c96e700dc01e873532a613c45b6d04b16512d6e3698bcc90272e8c4be874f16fd0a5e01b803d052e2ca436c88131772173c5cb481396ee0a5c59486d916da00ec01e876f16e61f344be874f0c922f3214bc297143a1b6c5b68b5b17ca00dc01d803d295e204c33882cd051221dc459864517990a5e2348b6d16b62f94383803d000e00dc01d881301865f0414a8299052e460a5d1ca8117992db65ad8be516da64e450e4b9d8ede1734290988911ee236c01b803d0db2580a5b6cb770ede2db45dc85cd0a42622447b952d11b62d6c5f2803d000e00dc01d86db071a580c1998b290f86204cbe082cd04ca0a325cbc45f09362e2e46c8b8591662dfe5e68b79807600f43b6864896e717245ad8be50ba22ca4a17980930de5c225b6cb7316da28725b9cb5b17ca1b8c1708b5b2a1a2f925b6c38713460e34575833296c300dc01d994096b71fc498e8bf095ff268c57f45db8d7600ec01e862f0da61db43248927126221ec2ed8b5598ee28722edc7050e062fc43db870716a2297c4d186ed006e00ec1338291291e642c1c3846316522ee42ed8beb15ff0e3c1c68a9715fe0cca4ffc2bb13fd2ce619d960e966703bc1238ff929ed2c9e3c384170df217ac231852328de133a00bc01720192be600b8af8855f005c157418d802e0632335c0170cd52c8600b97949637005cc064b17802e562a39bc0170e6d2c4600b9890842f005c10b4b0b802e574a23cc01708f111de00b8476960b005cc074aff802e4f8a13cc01704f12bde00b98328a27005c2894aef802e6042575c0172ff92b9600b94ea8a17005c2854ae1802e561a56ec017282d2b6600b96c295a7005cb5b4acd802e499a565c01724292b0600b92ae957b005ca70499b802e266a4a7c017129d2ace00b8b6c955f005ca6d4aa9802e5262551c01729012a7600b947a8067005c019408f802e023a54cc6ff12b91aa654c86a9271612249c146a9891e1aa254cd199232e121c8ca4a93891245aa546c75d0f552a261148a7c88f7091c129934e815f02bc23d4a818eda525a53eda2528fa658253cc23f04ba1eba539c62f0eea0bb47ee4a6f802e1154a6846918f6a1a42395c04f0e5529a63dc958e94b703b485a4a4b8db63d0200dc2ef0035290607686a4947b0e2cd134a398f6a678251ac6d531510a0634b828092bb1e0c4ae4a2f8bfe51da514c7b9313d26c63b899328f331dbcced41eb809a07aa361c6c313610ca627a832882931e640a443ad84d60eb2511c3893489287e3b89a5294031b6c50043ed8d720fb250cc63734691d2637f874894271dccceb4a0f8daa670a505c6d52d310d0e1dc834293330e244cc4a078daa60ea415c15d10552106219884085e30be417843d18f1e0f424ffc0e72e3d14ae3cc9a2e87e714ac1f949fb8de23b2a4f9c5d9337927ae3bd98d293c71decad249dd8ef656724ebc77b2e590bf63bd82fc864f1dec19349cf8ef65b8a4e4c2e1072e601a4a6c773129907ae0f59866938b1b8487049bf8f0264524d8c6b32aed26b63779320821f1ee408749ab8f6a628a4ccc7752de12616358970692c31ee4c4046c18d7a1b0249cc3e72c91221e3679884906f094cb91482b820e04b2406c7ad0fb7199498a47ad8ef60cba395c0f52151003e0ae81070abe003cb7c419383262612389c6ab0d6213a2364d17f2612122497e452980ae014c29487930b05184e02b80512616475426293048c1f2504b4e94ac82a7073c0a9432b8ef60caa2eac56f02ad16163bd94548a97005cc3a85848a87157cbb545378a421e1437883bb04f61d2cb508987299e1f842d6837689db039c856441982ce508ca23400f90562344068800f083113460b3831506bd132e1f18433080d033632b80cd099d12461a795e506a511be2f88cac88db05ac0f3440981da5dba1d4c43b08864f321cec039006e4552194c45d0de6133a18cc24906760d94bb48140857b1b4413382d30515004e7b3820f0eea1b5c317830b04fe2e343dd82ef04d60e2400995f9075a64644b097b7124e24c40b38253281a21ec1ba99f905220424b1e9639106a10c444288212ede11f41fe841106320ebc7b98409057a1c4c16c4319a65e5a549da401386320e2413582ef1ece083c3ba86d7171a3dcc1ce88ff0752694c18e832904ae059c1ba88ab0e9e54b49f799f9052210fc00943a98dae2e341ce88ff0ce20e24135820f111e1d3ca9693ef05160a44166871b091e3dc4ca98f008653)))) (q (q (ReplayFast.packedGroup 6 0xcf601e80390b12165c5ca851f0a8e23c44c188fd11761f8419e856484f31ed401e80390f2a2dc43b782790b12165c5ca851f0a8e23c44c188fd11761f842b282eb076e510213ccb71134258045488279176617dc31042798ede2e7447d85cd0fe22c9447a8bd3324225ec47f8a16829326842f4814915922dc43b782790c43275424bc7950f561d543d790b30fba2b74314427996e2268401d803d007216242cf859d0b2e2e5428f854713aa23dc1e390b32a5a0f6c55e8aaf070e296450b82bd17a505264d087810f6a18c401e8039029216242cb8b71172a1dbc28f85ed0a8e2ecc4ea88f100c222ec17a8af4829317a431485090fe22f4a032c003018e01942f885ef172a2754c798bb280cb125c0328ac90dee1e040a48bb30c8e26245b887810ede09e4310464793421f841dd89d500c22bd2310c6f70f0251c432b85518ce21eba0a4c14916e1125e0328ac90f0218c42098417172a165cae5805f15222ecc3b882ed0bde2dc424ac7b50a4255cca94406596e21dbc24b84950826105c5ca859700be01945d944978be217bc5ca89d512e22eca24acb710ede1bdc3c082790f5e58043388a910cae24d4a43888b2a521f045d9960715e909e601e80390b12165c5ca851f28c623cc2a34219877e2a220cec1e5128e215a0a4c76f00cb23eca63952880c30f0c13c405f8f2661ea001c19d018e08640a484970daa2de449788dd0c8e23e449389330eda00dc01e855109361254588845b0d3a000c5b39a0316d5000e02f806100ca018c01e8039274e15242c88741121623b400184fd0ce6195a2a8c5c90ba22d9c5b585970f26530c2fa96ad09aa188224bc6d516f224bc47c88dd124e24cc3b680c7006e00f4372855108ba2c44ca58a61092e172433884f10c56167c2ce899f0e6e2df22a8c76d0daa2de449788f90dca154455d4647806e00f422f85cf093515463b686d516f224bc47c86e514921db436a8b79125e23e437280c70c8e1e1c4938933130600ec37d82292e3a5254209855117122df41df89a50fc217b45b546e5807a00e441345518df61e1c01e8b5f077e1f842a895a3167d191e36a8b79125e23744938933263a2bf44e18b11344a174452482291575052636a821916f224bc46e892712662444323931d31ea0f240a495c90bd217e4a998b4732962ef2323c2190eda1b545bc892f11ba23e432389311122249c499847d007a00e4372887b104f1744413487b8a9a1db44cf8b890dee21ec2cf859d2fda257c112947f0cb251b45be8671167e142439b495f8f2a00f4003895f15d21f04543877b05ee594420683550b4e0d1cc0c901690f7580443d46e58c8e1b945c48b670dee165cae5887b8f5e2a1c33887c10cb22ba4112895e8dcb017c030806500c600dc01e85d109362c449d3869d0b1216443d7890b0ce2000c32b46478e821e043c3814917121744c444149807a4c74c7a814916862e845b385d1110d0866a0c82190f021e1c3c48c05174e052456b4219a832191c56b82190ee62e0a10cc6d5007600f4324892f11f21b9410c8b828dcb1b5401e803b0c92249c49987af0ce20b3c5364647a83200dc01d8b83141657643b98bc3124e24bc49988f90432191c60285f93421191e3d786710f2a1eac3aa94190dee196411285a713d1086601e80390b12165c2a3851f174d0676063941904322cc4536819d0bd2191c602878110f62fe436586e5124e260c49989732fea51fc1de8ad7044a257c581487b94da06743238c050bd2269c4f486010c0a2e9c5ac887b1346298243dc93528e224a44c4887b12e5191e30389e8833b06746028afd13d10676536803b033a2e9c2cb95cb15421dd43238ad72e3a2fe428886288c8f29540a789e8833b29b40ce8bc30bda191c4c5874f299a27a443d89cd078e2b5c11482cf2fea29f43388bf9295e2d624e6c037007a46ac9df84af0952189a43dc03d077a0efc5818ad72bda5e8c55093ef144d191e4b989e9077a0efc58194b515ad0676b528ba710f630144f4819d0bf62c0cacd8647077a65845ac49a38ce22b4a323c98911ea262c3a7803b007a00e4a958b830ea614743ad87730a8e5634323487b807617e4ae497e907922e0c5fc8ad70ee65c7210cc03d00721b4c3b68b79125e23e44d1821911f621ec2c485970a8e147428f8b91339e273243dc6d30eda2de449788f90bc623ec493893310f6031cce087af2f6652cc347825d04c2276c5338a532d4a3b6c527994b1489276e3d786712f660b3c4ed8ad1158a5a9476d8abf32962ada4edc037007600e43ca96010f561d542d3835528aa455c90e921f2e120ae48db487b8a1e18aa10cc6d30eda2de449385e31262224443d8933018e29244ed8b7d16c25fd45048abb0f2a5e8c57487c1150e1dec1d295b72bc210342ce82190d1d276e4cf89c5137b1444062955f129e167c2ce868d0e6d268e3698b79125e23e43b689a3162a23ec2ec8b1e93471b4c5bc892f11f21db401e8039137a2c5447d8b1f0bf618942c485470a3a61f247dc5cd10251f0601d80390716646a372c03b007a19cc32240c7818e2fac3728bb90bbe1f02372c0c717d61b945bb85cb0bc22ca2372cb7713b62a5c5e68775018e2fac50e8b290bce1b944d1833305de00ec01c8521311223ec448831d070e1f5250ec9db152e00dc01e845f143a126c46c88b3179a) (q (ReplayFast.packedGroup 6 0x2b40194e71887653fa184c309033d38fe7f88093103e5d326e9c04f009a49b26e4c04d009246f26e2d32b04a24eca6cdc85f04292efe0258bbe97ab015412d808e888f10ec2218435248e111c924484997aa498c18b9276862721241898315256935b66b6923b04a248826b6c24f04ae489a6a9d42b241e0c449044bd586260c5493249cd939a1d74adb4bbf809246ea5dac25104964c7a462c0a7038a067a201c0932e810a8615086ea873b33d41ce8bbf0806480c90b920f2426482c0b0833b08760924b97440382ba04c441a88c508064b0492c92dd04922f52462d25725b22ce495f4403918a208421d979708062ed20aec16702ca057492a4d518876101a5a8c05116a1100e24484032ee1353eba780ca9a8f457438c916095a32b446ba4d3d86760d8a699c25f0649348e8f3871923d534468cd8719232d340668080ed01ea465a680d17101e24b3a67accf51a0203c407591489a0345ec07291ce99eb03b407a80e7229d3386280996e99af1e547ad4c77a42e1c6490d4c2982d6057c90340f980a203e40474c07ac3a58648f34c05a59e1c6496a4bffa4661c649164bfba5aa48cc8f584ed253d2fe65af87e097eb1b343688a2a97e703a48e74bd586762f525f8c4a92d212fb637580a297d7009c0aa4be7809246fa5f2c67318412f4e8eb80e917a52f8608d815497bf0704a244bdb8e3e46c25ecc71f24992f560b3967102612f4e90d8dc924bd2f3e1dd83bd1ad92f362439736979310ecbc24bc58ef60c843b44bc3853e610a5dfc04d0092471a5decbbd26ee09349954bbd849e094c9924bb997722ef412a824726a52ef65dc934104964dea5dcc24904ae094c9a54bb5a2de09248b944cbacaa132a5d9c16b34b92ebe22486669753316c1df8c2c9747220c1d6400b8572002a007c4cd001d2e860b0831893d309b44f44b9bb12e0cca5cbc75d0eaa1ea25cac0e723e12e46291956933752a1e5438ab305ca0f7a5c5c5972135258e3c88962970b1734c5794612ac12be60288af89707111412b978c96ff1af435a84e896fb0574b374b7982061cb422b851a954707d4a29805508a6503c14a8aa307d12ddea2d825d133d2dce044984096e318bc17787bb0f0e60f45134b6daf764faa536c5ed12810c26014830894a7294c5364b6ba5f6123c8bd4abba62a2aec2164b679e46365c6948e0129523c625b0c2ef05ea377a5afc7850f021e0c7384b5b9ba60bd46f04b59a54a4a9c244916c96ab0ee41de8e5894db29b468c4b5181f6023a5a5c4690e1613a25a3c3bd18612d0e0298055069d0c260138308967f015412e808e96630bb40c04b2982d620da592c2d3003114de17a8536963f5a543d74b1583f20882588c26b32791bbe37a86f30dde366a585c6b10d56014402b84ee96071dcc3bb8e3092cb095c0b594b706cd190e3b986428cbb259432e93ee95ff26846e84af5810e02341744ae995d21c7c38d92ac95d34a6c38c929e8027386469d80131d792b5e62083bf185129b666c83bf19f9294e5298a6c95a30eec61f4ac9877a0ee46354ac58ce65eda55fc5512f6d15f62be9184957700bc018830881bb03740ea4ab78a6659fa550ce3d05da378254bcde905da38fa548ce4705da37c2536cd070772339a529c3bd0776335a527da15064d286e50d8d1114a60f0c60f4a1ba832307c52983b7149e354c50d8d511a661fc46a783c71a0229b41c3838b19ea4f5400e82e705ca04d44a7866b0f5d294e52995f51a21294ea0c8d511522293c6a98a1b32060f7c67a87f11a9e0b9c1728ce1129e0ef400d955f14a52916b28940f14892a46a0c8d51149e354c50d87f11a9e0f7c69982e705ca17444a7955f1a450bee17d821c951329a448a4a878f5e1cb41ef4a6db322354453685e90ede0bd45278d530f0a653469185d1335240ac69e85212d7e680c6a34a6d8ede0bd45278d530f0a1a446a38a6d130e25c46704a6d8ede0bd45278d530f0a4fccaf194d72b4e17242e8851d02f24ff46914a538db2348a527ca53149e5722533c25329fd296622f85b894a7181c60f4a4f8796307a524d68d122d291617b832a944f19ccafc4a1db326087250bc6fb31cd282691f8315266527a637a948e93b71004a9f95d884ef17dc58241858e261cca05fc0bf04ee06124eac3b9003527361d3943893870bbc54148fb91f642ca4d3c6f70de237124d2c45307d6103a4d0d98d07760efc6af499fabc20c9c17d945892e70e0c1828765060e2c2a41fc631082e463234cc4f12af1132634e8699322d08ae307958d29b1003601c816501e62012005c247107e20a4067800b001a08aa069c4c901a525c61de960a92c71a0ca85495f8dee688a186c62f062e0c34c1e8648926f1734231803f30be1a5ca6a47e78d561f9a36fc6df0e5d24c616983ac8147028c06548fd846a1a1449b4185830a258a47dc7dd155d23ce3319424912350fc274488b8f7266ca43dc33b2e51209e1e294a68f831e3c3d546e58202146a32bc0830c45191e28c862a852f1b4c14b8a808c4300dc01e85cb08be1b3cabf88128a1b1b8c286866b0f650196b8d896680075064001806517b10cf637b84170be2240a0a4c0ff05d101960018065029109e6a22982e82932f7c57e89d480cb000c063806516962dc431887810dee052413c8ac90f6a1dbc19e87f117a627542a3c5092065) (ReplayFast.packedGroup 6 0x549c30380410b3a167c06280452e66055c08e83c907be2f54b1440458c3206e41c396052a4e010406283a7019203042cf859d0f1e180c30380db016618742fc847d0f7e1f642c4870f00ce0edc3f283c907ae0d1c02287a5024a2cfc0fe8bd91b9219bc251800320961a3c12183cd06463f2c0f0885512a21fd421785cd193e32445938ca4885f30746268c7319722b1465d43cd82ba1c7c1e68dd320c253fa022c04520a230140f0885512a21fd436685cd183a31cc61a8b2518c1019e2cf859d0f1e1c3ca6982a900062f9c0ae83df059a2f54174834f0486098c60883370e3210bc07a81e129fe213421a844710764f0c9d580672511128eac284a2879b0f3459c4ab79a0230145749793023109f662a8c0f071a310a0fec27d006200b40fe8ab69673494c96492bb16724832348c76f0d212fb694d9345259e4dd443d927297b71c7c9484bd99642565c55d4ac18ea21d943b18ac093e327c47ef4125adb60492354c6ab32ed0d1e6038bf280f7477c2629342808301043df870f283217e4303861d0c3216742cf81b903760d1c03d86a901fe0b741ed97190fca2fb21a3c78f0f4a0f841ed87e5068d1aa6a0c870f00f603fc174894f053e64c45cb832689db47048f6833b23c50ece1249358870b0e34199434781fe2f5405587a900ee015cb3a4323a08a4e2a055c0ff01550466688871b17b5045e7e3930880f7430c828404595d23014022871b17fe13b46914045980a301c5748bfb215a2f62020c7bf0f1e0d1c1d983a7068e06c408c86073032187430185f90bd20f5c0ba81370f1e045cc288027294200b438781ad0b3a104416683873002534c35d94b321860e1403d9421008201141d58c11066e3f2438c928e8083430c82a8c2d00824f1208cc61d068e181cc0c878f0bd21efc2fc86030d520ecc0d68175023204dc19190c3235e4e2c984928b25564cf414196f48233046408b90c320a244f4b3f46a98b3a1e3c3df86a90767541c1d946a9835a1044354838730a241568348c7f191a1e6464246a98e3e1aa2828d05d20a10ece3bc83b304f13f1e38f92d0868f50641a34d4f980a5a5438f83cc868f167c2ce86190c3a180c2fc86070f1e0d1c1668ff3036e589c07f98431a9e2f540158029003e009c121826304be5cf4bad80ab3056618c9118be70eaa1dec0ae807b07ae581460890c3066e38fc92e8fc725e9414e67a917f23a64c0c97e92f909120b5a1a3c6190c3a180c2fc860720aa5ccc3df90c3068e414489e9680868f1efc833871f21ae0d1c82950678f7e600435a968120b941560db80db20ce430c9c5930924964aac9458c072eee5ca49d6904506624152833d06920ce1c7cb0c922f24ea4b4494e97772e524ddc198833b062a4d1ca2d9324a0cf43248338c84a0d3324427a8c80a0cf43242e68c8ca0c310d49bf505d8e3e414a82dc3ab05d12f261248bc8a0ab516c18a933ca0a71c649c95051a7161c6c9ef4ff7a67a3fdc925504d81f602aa825d6950f51411e344808e980b509c6025045a5164eb49b691ff00170584005503f838254d281ccc9b1922324cc3c8c6ea0675614811502d897a00ac207421da88a0c8410e8769006214ca814c30103f658a2813c04b250d296e52d9758a0471ab435e84b289771ab435e84ba85f750e417d8324824b1d943b18124a043044cca3400b8676002a5f3c04b17cd406e71f8ffd29fd0fa622883e88a5f14bc7384cc382e62f8233bc6770cf2330a80bc26316a10c662af831896ff097c5a8456d8ada2dfa152c25b133d0a6614c82a50d8d40561e581d685631ab435f82b098531aacc83415d98520572217d2f71f8e497a154c44b085d0a6e14d82a8a01b18bc3188fa0a0175d44ba7819ea0131dd4320993f124d4016609838b1849400e0b294fe9ffb10fc21c93c69ff34e249ca431386264824907831124213fde18a93ac9feb0eac55e83d89fe706dc15181b8879b48341e692c89fdf4c2c8e784cd26013fa636686d132f1371e6cf8db11b8e2c9c6dc4fe386663b147568b271d9d3f860b5975e9f7f00a47df4fd1807200f401b915a9a0334047e84fdba7b210cc9e84fd982be05ac93e4be7809e2f9a0aec15d240605849074fd7809e012c9424fd5848608fc5dc471d9f66057c0b592710e3a49f2680c0f31a013f4668080f701de45ea7e6c039007600dc8ab4e718056612a6e2d2e506764b1a632c4e7089639c25dfcbbf25910ea621a83a8988337141278257267d30466208c6518b23044631867307592df6980921725f649645be93089f97485c97d930925264c040ae9736866f0cdc9cd928106764d7a19bc33724f20cd49374337866e0cfc9a74fc9866e0cfc9a84fc7866e0cfc95e41eba5f6473c92c92dd25264bac98692b726024b0404d810d062218fc1f181ea9f8b09f47dfc02d033d3ede3599a069f67057c0b59278953b026cc464125824a2a72424c1a7034221227a0d295269216949a34edb81ea012c0af97972f0d04c6b2181309b93012c6e44e718e1a10b627584e708e210b271fc0f503be21444298ff10e560ea26e9c03d01ea39c26a9c04b1ba5150e95193b724fe150c9dc4c0781e6301a5cac0f517292fce5f98c0690930c4c6a94131909204c2614c16518512fce07b8bf2977f45c4965925325aa4b445df91c9006e058421f8e3e9d9710fc21c937e9d3f))) (q (ReplayFast.packedGroup 6 0x53fc42a80e712a20b243fa887f071e21d2158cc5118962c9c62342af92b2255c9f9887d16222e6a152c0a1008257241eb81b8844f5c24632421d843a30ba0cfcc1b1842305c5938c1c8143003c05081a707c1028602095c90b12048ca44800f2dc2564c154822709e21154080870f0a36187c064859f07920f142f083b701662b3c0dc9123070e0e9c217819f193632442e680a0833f067c15282d318362c9c61042a588c6304494c82a51ff22cfc7a082290676329466685cd24e90a9638a831f04ce0064a468332844f0104007862703660f82110c38f2009037e06f9310843b30d40cfcc39164e30ca098c455320901f607e851a808b0104313400f8082003c3bd80450f1e564c38783250f520984aa94067b3721c82022c3a7001f0104007954900fa57241e583c50d721aac02284a500ce06da070c5d7137227b44d789df008626d203ec6b90d561aa430f84b680cf14bcc6240458082003caa485e32cad003e02280412b920f141e497ed1fa21c3c033800f024640fc0ae959328420f5ca0c90952912187c67a85c905522f9c16681790dde0edc03d807d03ba213c419859d0b3e17647df80e11fd2086ca59842f088e35b4098985f122e24ac0cf8bb50e41067e27a821c81c30b7c16e900a80fb22947f7807d01c213d4b2d412d957a21e4159412588be00fa091c04115f5038697c8cf525ce0882022c0412b920114007c067001e06ac1f0400f80825724033903f2b26522415483cb01c20f241e294190a5e60fc0de83ab2912564c387859d0c4e146c04280e3047e1a3c00740db987a30b42e88c30801f05747e8878f0f522ee4007822326ca036c86191b3249e4ecc20c933e81bf4c0c26691d2801f4c1c007942d0e362f4c97f93130a7e486a007d2d3259a4724906800f24a5036e5f3871b1d9653fc5df40678082572403383d70369019e03397ed1fa201043d287792b26522415495c9076e0f141e483cb02ae05740db85c90c3e34046028ab700f613d47eb8fd5088d019e02095c9036a0f5c033407b98fe30bc6238c6f19361b3c00d4067836e187c2f280412b26000c2cf859d036a0e1c2e495490d6a522415495c9076e1e3c3df870f1a020f141e483cb2cf61ea49fc9a4b02ba2cfc06f8d5301421f440338fef17da11eca7f843325524ea4942887b26cd019e3e8806709ea374c38f8c2d18b6089c03d40a1a0723172033cbdb0e3e4aec964917117924b2a020c0410142068403380410142069408a8175026e1e3c2fc86070c3a167425e902d206615a44ee819e80cf010405081a10c06036c31d80a1008204540ba81370f1e068c03387650ef6293c3d440db814201043df878f025a07242fc80670fca04540ba81370ef6068c091870f0f52049419387670dd6036a14dc48d090e45e2110d1cd22ea0b5c974421d982a430c8348c6d06e63232092c77b04c20872033c0a10082068c38780672e320ac2033c041025a028438787bf0f1e07242ce85f90fca04540ba81370ef6068c3d48067024a39c43b4975b015a0aac152866f2965019e3c7877b0f52019cb4382f0825b028402081a307b5048e0d281a32f51036e3b4837b0b8102b619082612c810286020965f0f7e1f642fc86030c0e187430c859d0b3e02b405080db053639c40cf81a72eb600b4082812302425ea45f3983702ba0bf4157847d206603149bc967f201608841219223025a02bc18487cb0fea251442b81e0825b488c0ae8be7034e50c463b884916fa04b441a881509ee03ac3e791cc86132e54a7f83a91ffa4eea157c59d0b3e02840cf8021034e0f8455e8af6853702b402081a7022f0f141ed40af815e03d407391fe815f2f9c22340ad8b3a186430e86070c0617e43c780412cbe1c3c05686ab0e121f94b2b82a901c202bc73881bd307e0f7cc8183ab29665534166800302ba1ea43aa951f06a650845f38cf5218630446208337088e414a057c619073206f2056c619037a045c3bc87513002186430e86070c0617e402087bf0e1e0de47389837097a02bc1d586eb015a3f1436341178c3206f43c787a930020104b2f815d0b3e167430c861d0c0e180c2fc87bf0e1e0de4738975b05363f341848765000e5614b748059349a5c6416296db055e695c195955104860f3408b907f200e353c29f839c879b001ca7f8dd3086644d2184d80100820de43c787a90c0e17e43df9647024a59fc1e4830885371b04130900b349a0a6ca079a56863f2f9460f4309874e0c22092c5bb303d04661d58b7280cf1e3c3d287bf2c8e0dec1e7967f07de14ca022c3d70379010602085f90c06181c30e8619008a019c3f187bf0b3a40cc08c80db079a1e9418f8278823304643df90330b3a05d4c4d81250f4a1a2413c894f018a0c7a092d7b5085200bc7ad813682331efc819870f0552046438e87a504c609e418f80ff02491c76166981917ce000c2ce81750e1e0f3407f81ad01922f5417487a90486097c3aa877b13ae0d547db8383182207ac25184ed9c7e111c07384ec89473f6438c8fb2888f38fca7f901b1fb507ae0f587191b8a497a1e6c4bd068f103c7ad802f305d04663df903302321e949ea8278863f511425e81bb063e1da4191c3eb0a650466c0c847d023207f60d683e08233301457481190e3a5e42033c04500ce0102092c0c905d1019e30c861d3002595c0d683da808b) (q (ReplayFast.packedGroup 6 0x5592236c84d08d92f0ea6f86ea977f076c5f081d897731dbc5254bb5874a2af41f04b7d877a2df2160c2c12ba92e6e47d90b3078e167c2ce8b43155d2e563dd82ef0eee58825bec3bb1ae12dae200845d09ea44125aac5fb2b312d2e8868dba967305e44a24b258ef6570cabe83e10b3e2af2588c51f0f9d2bee317848495ef148c0c04ae98796527a568c26715952b3e38598349597118ca3599ba915f1dc44574ac59312261cc718a68956f1dcc09d4a9d882e033247dc795078e1eac3d78b430eaa1a2c47d4a978a3e593a1bfc3c306fd2a463c582f52a2911ae1de846b12d5286624e89aa928b25c49fa8944941328249cc44efa1ea3ffc86c90491432002e074800a85ab1ad416a84ee8d631ac435c872e94b31d4c3ad87a889af135ccbd49d785c264ea248d2e124320c5495c423f892208fa13ec9d704f908ce3ad87670465293e3ca87ab0eaa0d5210dcbc3053e00a410d49d7a00a0e241c78c7a938709d437349ad826a1a2c557439b84a60e6a23ac475152d12d62918a5887b30f1c1ec4041896a0102050c2950141255e8e580e522e525161de948a926f24dc66943ed8f220fb249bcc67077631e2489cd15071e37b2452c795092122462758cd28133026404b895290fb1decb45487595a230aa42bc76f0eda1dc470847e7871a0e3c6f244298db610a2110c7e70442310a424c72d07c11f9e1c5838d181d1f8ecf58c7a8fab0e2c1c68cea8fa718bc3dd82ef307a4fba3e8d25d2606155c98747cf8f76270a3cec2f72bc21e54c8f471f826e2b2a38ec0e715391c5608080a28ddf118c489954e873b1a2c1ce448d8d161232375cdcf29ce3b92364c79d34191b066cb8b551d491aa61e181d6891f001c24784871f9d1a167df8e7102363a7a33bc7030d0a199a2e0c43508764f222ddc70709dd15b62b692d101de45fa2b6c0f301da46622b4cc4104b22ee22a2c45908aa1cd22a1c4890e6114be1a38af90e651456028805709cd08de11b803289ef14842a244ed997231347da8c1c89d731e41de8c3a89a31ac435c873289730bbc49b44b785da1a42246c6e10cd614540628336890b2a043698a2912f911ee74b8de51a163ad4199894b1af511de6388c49190230c436c801a88eb0bd41778dd888e33a6c6878ec91f6a37a2237cfb918fe321c369879888d74fd44b844478b0e10a4a65442f85ea650a214c6d314350fce6cb93ff1b850fbe37e86dd04d65d2caf994cf0e7e52aa1d4cc8f1f6a33221ced7cb0cd50dee76683bb1cf90de677083bb1d1d0dce1778690866f0cdc25c434780a2413219bc46b3041027e21a809e864b232c20e4321909a213c41d95012c6e04f218fc10d2dd506460c8847681830b4c68c4035818200d200ec3d70039010e1dc804285af059416b42178762085a18cc7b931950a8639482a086272d8454840d381d6034a188c5ef08dd0c2612784d085b7098c16d4245848a58ca14dc56d0535017e2cb805e85f711c41f942f18daa620a066c6f901990b5e0769a3a859320ec4b4423384660d52158c04f009247f2154c3a728a90a96027902685371af435a84ea8483094c7f04227888619fa111c6390c6e1af435a8dea83d707ac364421db0e2123424793a083fb0964ac4835083d70a6c5b5419f82d6057c93d404196960102050c25f014104c691e923906224892096c1652471048e01c935481c31b2c3688a1a81430bec111404188d2595c44884bc801f0104a44800e80fb1f4c3ea874d0fcd01ee22a807c801f003c03d81af00825724387800f0246028403d95932a921aac0d083c507920f5c24282cd0d720edc2c485c301c21dac3bd982f005e60dc09680c9307213c4891842f182208740cf82b104ce1b441768131291a26b42318c9682630ccc66681310712532a098cca50b9a3332096c70f00820a9405040e1ab26038203dc04102460284a3282cd001e6064aa486b90d761aacae483b72b260aa40ba87d90b121c3c0fe85c9034a06c424285e3026233d41e483c5284209043a9877b0f4a171cbf6807b0b3a04b4a8f842f182207ac0f0885512a21fd411384f5033e0ac41c78542844f089c60a42418082564c050870f01c31e3c070422798b630b46448c6d191a0e344fb41fd81420104ae4878f001e05d4ac9870f07ae06ec08a81370ef603862ce94b30f51028600781fd001e02840d883e08143003c05081a307c1028600780412a921ad435c86ab0f1e1efc0dd80a109721aa422a83470f4a0e9c13c40a180825524007878f03761ae42e186ab2a9a048cc0c95c92b260aa42c4870f01c23d6cc17862707920eac01684f1048202840cf82d30439028686180a081c311643139a4b0a35028693a92d1270e4e449bb934702be0c62022cff33085003e00780412b922bf41e48156801f01142f180450246003c02095930142187c11340a1808257241db812301425194ac982a917ce1c3c00780450c3e03fc0d482cd0b3e16740018bd5283258141eb83c902ba038417482431a66098c12f973d182213b40f540e1853e2af419280e0855f589c23a80ca854b04c431340458082564c387804501425224001800f026213c43c796e105522f9c37795c9076e03fc166812301661f642c482a502f2069c1e283c902ba0324174865f048634cc12f87a926ca10bc608821d033e1b4413382af0e4219dc158831303c2) (ReplayFast.packedGroup 6 0xe6a1cbc2e1072e0f8225dcee71be636247248ee91dda147c1a2447f8db21ed48068f971f2238a46a68dbb1842083c7698a810df6099c98f847f1231125622f9966891f2db448b43cd9d5e13d475243b1993613d4646439b85de50521aec75515190c9676c93ff1d790c3676b8ebb16d63ab216acc8f05aa32aa178cc8b0fe2323216accc927fe3352019c43b00650b1626b84e683231dd43e9408d8ece0642043c08d010d01fe0b0807e855f1e0c60f42a3872e270a14ec77305e10a6e3ba830c849b1dd45b842418f8625ca111c69b099106b63b78494832b1134406418d81e60902043c08720b5054e0b5839a816317ac5c8407f849234f202cc77313b500ce24480f12ee2540c27f4017864a2012008cebb1eca2e8c69c4009871a161a003c009002218ec3b28007064e584435f97190dce5852003c01734ca0084c1780112e020024b8a801700221d643a887a91f826994028829b150a18dc54d970100a635ec02b8047000e165c545841721d244d484e907b049e374a00bc0110eb21d443d49a6508b25c642cf8aae80230f84004c00707ea088c02c801134ca01640ba80090eb21d4400b8fc101023d6cc984017b4ca088c02c81750eb21d44004859d068e00cc0d186bf0d7a02c400b94050d5a55346bd8e1121860f5c03f40598012088cd3287590ea201648198fc10f5101663ac87510f5201643879a65001200cc111859f0eb21d442ce83470c6e18e42cb8d130c5a0a74003803d1f821cc467a82c503ce0f34427885300da540447685bb091e13fc7e7979b1ff50166b8c8008806716742cf87590ea20a8c055801f308500460d684ba80131d643a887a934ca00240d186370c72165c6898007007a40dc12681ad1bd60e9ca2a8d7b2dd2693c1ae801120de41ec8278fbb211e41b42198b3280235ba4003803d29fe10cc82090e920be21ec85b40098eb21d443d486b534ca002430e9549032a088c35686bd0ec616fc2ce859f0b2e1d643a883b10b760044ccd868d0a5e543455980532e2e372427785f10bda2d22008c3b1049a1d94195861d0c6e18e4689800707ea18ecb6d9a4d2a7641e40a98501343a00ccbe281050022401cb6c89f10a7e3582008c011058a01620a9c24d0eca0cac35e87630b7e18dc31c8d13000e1ad428d83df07320eac16a82af036e37ac81f88c502ba041402c90072db2423c29f8cee80b3001c01e94ff03ce10cc4279019106614fcbf140098eb21d443d482230c4e1ad4356873334ca167c31b86390b2e344c1d896db349a54ec126818d00121f643039801001e0f240ab8058801318dc31c8d1320f209346f2800707ea00f42dd83df0756054cb2f81a7039205742478617079a12fc97c907f211e00220a9c00707ea408c01e81b70196009c0a9815d079a41fc803904f179a41ea2ddd08321e64074850812d0022508c0f342238362699430f87590ea2088c3d442c582ca05ac8074223b4ca0b140d58222858b1ad43568637161a098439995528447088cd32971908b20e1c00383f50eb21ad435e87630c6e18e43a885970b3e1864a098d13068e41642e385bb032a06cc2f283d7155e076402982e30ebd088e35a86ad0e6609346f282c534ca1d6435a86bd0ec618dc31c85970c32504c68985c70446065483c8e3f000e00f484290f5203e059c1e64e3f982e17943f894dc8c5b18b483c4e11800e420c89e906532c63f4a6f5c01120de03bc7dd4de5802241fc07b906e9b93001c58e8b6908022e626e2c1d513a1364e22e80cc8e63001c1fa907f1f7607ac83d87311fbd2b06d349020849b364ccf7824d21210ec631d96e5076268523afc7590ebe2b044e589ed13a63ee44e040599af65ba402c8007007a371442a88110866079483d4dc592a21fda5e1d125178654726c9d9ef218935ee6bd907102c240926bdc15f02d640c26b6c70709be02a43994d538e4a52926a7c77b0eba0bdcb3d4d3398ce5aac63c421f843e0aaa691c33b25890d0e61d8ccb068631e211dc3d504761e841aa4d159d423c8c1de8d9295db2bb46714d1189525dd2060c0c11b0d27c64f8906e8b071e4cbd985829a1f1acc87b4ceb899a586a1d9c2570765338e33288a6825b338c0b5812c99c74b840b39218993f327c9504ca58e9a1d4c2c04c9fa4a2471494e800b252d23ae219843727a5218612c84fba3a64b1492e92e100164b420edc14f078e076a109c2830425002627d983111d60134025800910c24984902967d24d116662cd8599011d31de3439046865354dc1944c65888216420cdc6e90335153e2a798b6989768847304c418eee147cc2e46558f0e1952544ca8929e130ce73689d51b5930be18a915e97b70bbc5ed4b4b9da22d2c7404c219b763e5c1148e80982f305c2f785ed1e65305e79d85f11ee9224e31886fb11150d1611483bf0dee18c41768783182e3f74a5888930abe0d1260fc7870f163a32212c78b1f7908de3cf98c12e8e109411b4b6d882e2db260dc26708c61ee460d87410e8a4fb4aa74c1b88c61ee4a7298e1122e1cfca2e4c178dfe0efc17695b13251305613389aa98231b6ca2e4c0f84524d72603c65f0f5d301637f8bc897ff0efc5e44bfb8de22f225f9c62f17292fb6231845f1d292f9e36882d304ce0a3a5f2c26b04da338a5edc26b33150dc61b8996097b31e0c2354bd38c5e677a5e4c7830bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17642f283b102ee32fa296c671156e3e3a0bbc177180e0ec429685d9197914b61d881770bb232842f186cd0b9214b46568c610a3e1dbc3da95bd189a30d44ea8c73078a534c2a88cba876305dc5178c070bca33442f185e50b922d8c2968cb5191a4c7464d83b10bd653c448b88db146a331a5b1c5e5195128be0bb85e30b924c74ade8c070a5a2d8cad78c672b5228bc6458d330db2307c3b78c99196631e462985eb18430e2cadc4c1f9b52385400d8eb8945f1ee42e483c52c0a534c0bc85b7194e314c66589150ede5822296d31d0f1e17fcac98629145e020c0a8852d005e5eba603c7af34020f241ed83df010e52ca5b1c6cd02ee56f42f185c916c6045c5ffcc6d18b631144ea8c2c97bf347c47f8df696c705dcade931d0bc617942e48bdf0c525524ae484f1078a2dac27c8bff11b2236c459897d2b760e1c13e97c9040257645b14bff8ede1264bdf80b308022ffc13e8caf336e325a5ffc3ab18512f7eade85e30b9217a408b84f912823ee448b874f11b65f94ade8b6398ea0e2c62744f998e2317c23b83b91861045e1cc811682ef17942ec817709f232fa598ce7f2b86389c2128f8e89f305dc2ec8cbd0fe205dc27c469bac021ebc714867107164ffc7c845518aa22cc227cc5d9198105de2ec85e30bca17240bb84f90d36323434d8b63195258043d78c550ce21ddc35f8cc696c7334465485210de231a463d878507766384ab28c9b09ae14146668cc70ee619cc35f469b8d361fc4645469b8d361dbc3f887af0ce21afc6624ad78ede1fc44a0891b2c021ebca6786710d7e36fc76a8b2f1c5913e62f284f919a927c67928f732c021b9671d87af0eee19c435f8fa689f313e40bb85e30bca31f4b008c570f5e0e2c33882d48d7f117c200860f1722441227cc5e3191e179427c8cd48d7b1e4411544f982ee17642f285c90db242bc63e8cab18d613e42f48629026a315c4ea8c3e89f31dbc29082f512823ee448a838b2b62315cae18cce826b0e9c4e683e10f5e04d456e42f18ce62cc2150c60f1f4d087e27a8a351f4d05de1cc817707820f6a0bbc5d90bc617942e482a102ee087c17885210732117c27c86bd0bd217bc35f8c6718a6334464c82ed0eee1b644f8842704ca26fc66546bf8d7a117c29086cf0d7e1ddc37287f118d11b962f482ed0fe2276c4f8842704ca26fc66646bf8fe2315235ec5210d7e319c629878505da1ddc35e46bf8de21fc46348c3d0f0a18861df956489f313e431085ed0d7e135a310c7770a421884633878505da1af611195d12ac9188637887f118d232d45ff8c3c89f32b5c6298bfb0fe2387a10fc1770bca1a6c65441778bc6323c2e485e50bc60a840bb8cab07321af413a89f119a6315c3c9854d09f217a4314808319aa14b422499050dca146c042821f060a05e4c6e8cc889f31ddc31086cf08be250448b891511b623d466484011c82183ca6c8a130926221c106867902d213e45b1978c93e317f42138a5513e20d741c146bd8bca0a84655839918ae301c2e485e91282202c4bf8c2711fe3352282c5fd084f109c4b641778bc6323c2f285d9215e0a8465586bd0732172460f862909e2315c61097ad0a0a0d741ed83e12ada2af40d28bdf02ed30862908941122a30846338f89084a3e92610c941122e236c22f86cf092610046644c1f8bca176485782a1195614842f48cd31282245c48a874f11b6315c6108c1f1d265f947444c219282245c46d874f1f165f947bf4c1f884a332235ec5e50bc60a8465583990bb242bc35e8c078c522b3660383e08d7b17242f48cd3159a3c947008f0b1cb234a41c786bc959b2504405897f122e1d3c48a8521183e30847498acd1a0d308661088ff065a3e9a610cd45084a286a60fc941122e236c3a78e3b2fca38c25f5d6091172099c6834acd871e3ee2150c3990f8617642f290af0bc62b3417c89cd2b6e57acae183e1034a04d43bf9685076e1ebc166941f07060a843388add04ca1aec36280a90c5217a430b8beb134e4f9460f95651e3a1fc478d4c1f9ed61fc47b44beb8bd2334c7f48bcd191e117c4a0880b187e22e46674bcd9e0236b47368f6d08be52325b6c3cb177e2db4be28beb20292f1629198e0974714841119564972317a4cc14b718bd217bc314850918fd22e631886fb11712db605397c496d72de43d74b339c2e38bc719806580ca52b2586c78715392b6656c97a50f612a8e1709a6295370c4464a4a8da7fe320a4f8d55729892776318826d2879276e2f78c9a800f001c6b649c3800e59924b9c0071aa524960038d4e923f001c5e24299800e0a6238ac0070e2921f6003887c8143001c0504685800e1a1248cc0072cf12316003967a90f7001c55140a3800e028a13cc00704f10a560038294901b001ca3c40a9800e02a23e9c00713b91da600396ca8ecb001cb404763800e59fa1abc00706ad1d7e00394348d8f001c3634759800e1da23a8c7f1182d1cc62f786d918351cbe36d86d91a511b9e65b86bf8fe232ca35ec78b096d1ad662e82ed188d1ab62a882ce8d371fc4653463b8fe23d7a31cc7f1197918de37096ba87c70f8c20e462d923e13f22e3c6b30d761cba2ddc6dd1835161e492978a8a5f0e2c9ff44ff8dfe2fe2277ca39130d090637182750481135e65a85ed197d13267b594ad1f3d0e6e6478c2d188a31b46408c83077a) (ReplayFast.packedGroup 6 0x26342968bf912be1a7c5318df51b7914b64a0891711b6370c6738505880264ac72043798c3617a41cc83730bb2178c2e483790c2e572c1cb83db076e320436c8c310a0a1bfc2968f29183634d2296c6ff08be18c44af898b130e533451c86ad19fd14167b68f671c32252c69d43798bd21c1c2fe981b07b60edc1bc8f011b16392c77d8d1d16be08a413390e5059a0f82213c7550eba1e9a1bccc3119561bfc5fc898b130e5334a4395331cca1ab47a9437382ee004476e830d8bc6065a11ec26d1e09076e13685eb27d5065e30383cb31b218a4241808316d900460bb85d90bca065c1b980111f3a3e6476781db0bb217946108f771b721e0c1e3849733ea640c2f4838708d6389a0edc5d90bca3e7476790af0bca176473f83bb0bc63c4c36786f11ec217240ed8db9043f3fac27882f504da087c79e8bd31f1d087e30085050f5e295434d8f9483b717942ec85e31e263d842e48db91eee147c73f83bb05ea09b40ed8f3d29ba658441f898916623e520edc51f0f0a181431487af09e204d43388e270eee14b435099251f1d00460ed8177184217940cb80111ede0dcc77085e31e423ebc7c385ed14da1e0c405898d12e2372a0edc5e50022065c2e48faf06e60de47b785211d1e1e14c708f490bc63c842ec90af02ee372c37f8ad717923e1a008c177084e178c008860103b6053c2bf823d0c5100460bb8427043e0dcc0cb85e30bca17241e384970f5e0f6c3ca99030bd218143d58671070e0eac3b58011061a3a8c6ca8f0917b237fa186c9410d7e0c3448d8dc11c5e0ef4a67896a8023004470b44f58bde0fbe1c483ee884f087c1b981970bb2179485781770bc617245e184f50c021b9429089bf1cae36543c295cb31c237fc77884270eee154478e49bf8b9217942f18177032e0dcc10f8bc30bb213d437286f1215e1b3c44bc45f0a42572c44b8d731bba39143bb82ef04da26fc74585051cc26394c7089170e7e222a44bd5cb08be14843c298e1112e2b5c7568e0904da54643bb96a10c5e3d0a56bd5cb0f26148430085050f5e25b43d5867108261dac35f8b330aa23e7a44bd5cb1ad21ddc6e087af0ce21afa372ceff1cd636ac75d86cf0f0a0bd43728f2d31c2553c3a28a2913151b96300850514aa1ebc7b5869b827219c444b44f597861bc427a85210d36395c7518f090f0a0bd42f698e10fc23bc4562860516c637fa34dc4f517861bc485786cf17f61a6c73a8ec51b62387c13687770a6e18bc7be469bb206570c09a83b716be18a42f4956489eb3bfc7358dab1eae3aec3c285230bda54c4a058970843f065c0bb85e50bc617247b98f25043e18a409a86e486e70ec40bb421f8bd218144a08f4d122e236c10f419789ea0dcc2ec81771f360ec476685e31e221b647af85e5215e17240cb83c71b6e1b641de801b320638920cbcecd0ede39f417a8db713aa3894ae595c31eea1ebc7c9851f032d13d61b984f515ae1fc42ec85e31da23c5434d8f6295af2df427ac37302ee0ec436687f1079b17642f290af0b923b447b18e810ede36ec4ea83cd1c52572ccc743cd85ea275471495c30f5e065c7cb437382ee178c2e483cd179a13d45f68ad71dfa3a841e3837318423c1a1b9c5ed0f060f6cc81838706e637f2584c38b16112b5e6038c1f15ad301e1e38c071843180424b4c078db256a47aa85ed2a620f6c3ca880b0f560e1c4bf95e897db3c8c91b8bec89eb1fc45e683cd02ee178c1e386cd246e301c5f68f01092e17a430284f497db0f1c6038bed1f72307e2f4849697db125c2f4860117d9301e1c383da97db3af470c8f590ee230825e6c3cd16fb52d40bb46a9830e1aa41cc83c328120dfcc644a359f7213d63cc8ef2891f4084a1c43cd8bb217940bb85e30b920f3427a876f0a420ec4857848f146a34547508e550f0a0bd481598e107163bbc5e68dfc946b14841d886d9146a2fb45be8c071ae21bfc00d8bc91bb6572c7394c078ede14843c282f5174640acc708c17071657047034bed9c86360c7558785339928d636c876f0762181431487af026a19c435f8ed516fa24ac6b8801b1bb524ae3b785210f0a0bd4815838b1c59123e7718f231d22373422f86d9077227541368e392b860e9c2478faa89eb0ec42ec85e5215e178c2e48f711cd23bf475c845f0db20eec75c8da9183e09b4ae183a71ed2123e1f082cd29190f360bb85d90bca178c2e48c070d9a0ec48578c2913f60f3424787f11b2e3bcc656826d2b96570c7858f1f0c622b2a247c7f1076230a41e689fb0d9a123c49584f5146a66746ba8afb1d1128d68578a3504da27545e98e30946b35ac1c595bb12fa236c51a8dc29257368473189d51c15123e4fd95c3026a4f5431487af059a17a43388941122e5334495872109ea368473182cf1e8d0f3663087f117da1dbc29086cd215e3abc1e6848f1be23b642008a3511b2236c45988f512fa19242a483172b75123e36695cb2b6e570c763877f066662d42f5848e98531b3430286290f5e04d46148c730fe232b63608d9700363802639cc290ce21dbc36686bf0fe2370c74489d51c6130a66148c618fe23a92614c6710ede1afc3f88ed8980f05dc2ec85e5215e178c2e486cd07621fc455b4bcd8c0a2d8e09a8628956f3af47368dad145e0ee413695c327aa0b345e64a2f9cda36b44ea8e1887630e641e183da82ef)) (q (ReplayFast.packedGroup 6 0x1f344ba8911130650341cd8abb33f6087c0098b5f079a399c75997ef1a610f36d07954f1cb65fbc695421f8852215c3e2821f079a13fc7dc87990f4d0f3642b821f0a4210a43e6897b0f6a0f34192982306260024ad88d06879b14843da8b5f05e617b47988e5d1f7a3812188d7ad062217b4649439bafd2030c5cd847710ae10a43e68975281a0f3438384e508264c54175839b08e265f42a8439b90ae10a43e6897d299a0e6c27a84bb064913d64b385ed19610e6e3e2839a879b10a442b87c5079a5eb427f87cd12fa533427a93ff1c463b2400d8db489eb3bac7878a611e0504d611087950bb2178cb0085c931ea04d45cd87af2bee18a4c9c87ab0ce21a2c346884909e2142428c8a87011e0e1c0d883b7133a051c1e68013070a33021e6c477079a2a6c79885ed15190f363e284f4826b08841b985e30b920f345cd81352bee64e423d8013168e11da1e6c22106e617642f185e509f218042fe83cc8a0b1bf460d44bb987e006c62b43cd8bd204d4afb993909760f3227cc61b04420dcc2ec85e30bca172427c44ff8e5e38d451a44f98bd22e6c09a86170e0e606cafb84f5879a0e6e13e8fb9073513b6ada943884430dcc09a822106e6001c2ec85e30bca5fa42f4878f33562b4c3388ca9197e32343078cc6897709f423743cd89da3212110c373000e17642f185e50b925fa430d8857294e0edcbf485e90f1e66ac4138ad3332a19c427c8429043e08845ff421f88ea11c4004869a800f1794003821f19aa17942ec8007043e3e742f190af06e6172425d877b1e4a3dcc6b785471e9a13d44a099bb0bd23e2c1e6862889eb1dec6b78fad1ee614847498f25122e245446d88f509ea3b940c3839f053a3e9a27ac91505ea56c43b98fa689771794003821f1c760dcc2f28007043e0ec4c9c8ee50dd6357455f8fa6879b1adc28c87b10cd5087e00385e5043e32a42f28e6b0bc63bfc2ec8f6106e617241d885471d763cb4c9c83bb0dfa17bc6d585bb1a71087e00385e5043e31a42f285e306e6001c10f83cd08fe323461e84858f0a1bfc310447f8bd2678c4ed43cd843e001c2ec83918bca32fa10fc3730a8e178c1d880070bb2179485785c932722f0c10f8135826a14b4314421f843e39147308ddd1cfe395c27a8d04843f656c3c2821f0a4263847788d2d2aca1b7444b94dc843f656c7898f3d1b723b3c6a58e2734421b7410f8f76800f0dccc9c8006864b0c947524385870a3a947798d971e32127424243858db256ec4be88db2f7e100476c8dc31e8a1274514400789fe0dcc00385470bb2178c2e4838507220f3423f85050c5204d425d45058b92178c2ec8373000e151c27f838507220f3423f852d097711d43b783910afd11fe77b8e671d6634c47938da5077e685c135838d0dfa2864455438589fe0dcc00385470bb2179485785e30b9211fc34f876f0a0a18a428c8517150e0de409a8ad9076e0e1c21497a50f5e0bcc33884bb070a1afc7984505800e13fc2e485e50bc617641b9847f0d3e1dbc2a386010a5a14143d398e5101625fc4c6842917be1f3437299608f4f346c74a8a4b1c9114162f4870f173a3ee437285050d062b4a372ca53071a0e3c57f469f86e6151c2f185c90dca18a428c851706f204d456c83872f4a11ec3d986d90f4e17bc34f46e586e6151c2f185c90bd2180429686e50f4e3a5c3d9cd8b1df22bec77347a790ae1b6434f95b90f9a3ac47a88da333da25f2372c7e71a160e2c677469f9d4e366472d89d51c0514b61d3852c88ff151c857872f156e14843b7869f0c52146428b8379026a2b641c383132f4a1f3423f897b304662fcad88e768d3f1cbc2f48a35070e14b471a44ff8762001e1b985d90bc6172400384ff0d2b5734cb586948d37348450d852f19e51a56660839108ea32843b7857f88e215445e7801b001233ca1c2c76f0d7e0e143c287811d050e163b78fb90d7e559450d86f7070913fe003837307aa13fc543862889ff17642f185e50b9213fa282cb5f0db23ee4ab286ff0afd13fe1ea82d132065e942f490af08fe13e4290876f09fe08845d4850489ff17a42fe8221175230b437f8bf9130e521c9f4869517fd08861108fb888ff410c3978ab70a421dbc7dc84ff1b2d0e4636d86d91a41001e1b985d90bc617241cc83790c525e940038a790a5a0e5c1ed8b1f076e2b4c3388ca10aa232142f4847f0dfe0e444c5895f0fc21e1473d43918e9e53341c8447f9c5211fc1c78d4c8aa3363c6da8cdf1f6a358a1c8c391295a39e41678f8c8a5b27341f089ad15a50e466da89a329590de62848b6b07c1001e1cc836906e617642f290af0e1e178c2e485e906f214843b780070c2e572c1cb83db076e0e4461684ff0a0b32243c0895f31c2262472496091be513fe72c8f1f0aa238021c8c76f08be1b644a08fb9122e202c4c684ff07221bfc4af95650e7e1e144a982671a0513fe4a0880b131a14b44af8c38800f0de43b785210c3617a4001839906d20dcc06185d90bca42bc38785e30e0e17f41ed981b076e13fc6168c8f16be1bfc5fc8989130e521c9f498af08b61a840bc9515060a0bac50e83830d66001c3d98671064e4f946fd82ed1ca513fe3b786d912823ee4405898d0afe13fc1c8c941122e236c405891508be14843fb899111620e446ab85051f410e4645c8beb04ce0e422bfc9411016) (q (ReplayFast.packedGroup 6 0x1844301892a912f0f2c1e483c5112e3162495c00f1171225e3f383d707960f241e2892b127a225c216894b110231e24a5cacd0c55225ea0c8896927b24f449594190f1e1f9c1eb83c9078a0b3416f82dd263a253c11088b90f561ebc4cd85e90fca17e42ff876b0ce213c45b58add08ae5b444a589831b0a3b5c75d8def1d8a3b3c37a862f0d960bb43c5827b12b21c824c1c8b12e9219bc139945b12a9252e7708ec31bda56ac75c8eab1daa3b343c5862f0b9a2a2249ed5bd12560f2c1e295cb001e31e227bc76f09ed24ae3f383d70792246e17088df85ce0b944a78221159a266a45cc2210c4916f6c7c85bd037122c638495930f7e1364c8285ff057a50dc357829985320a54c6a469f84b61a7a44bc3c5079631ea3f3c3cb078a26ec1eb83cb0792225c3f3941915b60e2c1c68a7b13fa56f45518ad51103165c00747e7a83227b44d7838b0f1e09b4458878904521bec3f3888128e2196433887a90ef626d2458d89b13bd225e1e582cd1162225c4d748b187920f2c4dc4897b13627dc4ef48919292246243ac1070a7e04ba424c2210c4520fe3da8c108fcf0f6c1f083b72a1d1ece0298f8289ef118c2e684f68f4f003cade472f874e1dec20689eb0d162abc1f042c18f0e0b02195c1b1065516be2d798fe8dcb0f1c361c3ab07b51b063dd94688d7f664477e4237b182015c11b43a3874624f235bc4ed28323c22277c6b7190513b664186b71e161b042f485fb0c0a3c0c77484630dfa13b474c83990d7e061c1e194b5281237dc7268d8d1a3e0e3c3c283bf0fc243ec27744ed8d6e3c2c2768b9b0d6e3c2c36086051dd21bf42fd8f030bd239343c283bb0fc2261ca4395291de91b0635b8f0b163a1b043618e4d0f0a1aa474c82bd0c4a189ccb8859d0b3e14647748d8d155e19ac1f093d514b20e1c6fb987d08d617bc78146c397361b0635b8f0b09db1fc4783411d82b2047427646bf830e0dfa35bc6070d265fa41e98f07001e0c36186941c8d27181cae4460d83121832160c4170c621eec29184631fba52c4b5088df05821a4a359c6310f0e2a5c530469fa8b6267a34dcfe7214d18862238cd28b771bcca47459b8fe2361a2bfc5010d761acc2f1984f297603149f3954b0c0a1b0a296c77b0f2656dc3d4859b0cd5058e0b1810712d214ecb1d4517874e57ba27fc3db212a0f82223c44719650af624e839b06e6167c2ce8619057a0f1c85983db157a12ec27ac1ab03b112ee3ca834705261d542d342bd87360dcc24e86193422165c2f185d92bee13d4655839b06e618642cb849d3422178c2ec95f709ea31f43b785c907360dcc2ce859f093a1864d0885e30bb257dc2cb84f519a61b343da8c3f1982323c37a826d08be0af425d8c57076e0e2c1ef8ff5059a309c2118cc8857b30fc1d38bb52bc2309c100838d057a280227ac7f11122329c65e8cb318763014645449d893a0ec4216449d87360dcc2cb85d908ee003c21685890f6a172424e84f50bc633046478cb7195614843c584ff18ae0bb44a68cc889ff0e6417c83e12f4e0c9c0d2825f30090af64c082bc89eb127423b839b06e6165c0078c6a893b1fc423bc42d076217641cd83730c3210b4b57859718ce178c6538cd31966111c65e8c8b090a30ea223c5ed197910b62238afd0b920e6c1b985e30bb210b423b86cd0b3e16743f884f51ec63af47808a2f1b5a117c5da86f5077234ec1c6910d093a65cc45544f58b920e6c1b985970bc6176421684770fe216243da998f09ea3a94763878b09fe0edcc81851689ff17241cd83730bc61764223842d08ee165c3f884f51d8e1e2c752998f0d9a16243da84ff0a2f0c4c4a68ed889ff176476885e31d4a117c30c8d870b3e16742cb877b074e640c5da83e11a32030417e8267291a05541998791068e007427cc1a503a913d62cb859d0b3e10b43f8998f0ede1b3417a84f51b660ee44ea80091c422ed46a244f585ea167c2ce85890f6a1e2c27a83b90d8225346e144f58f160bd43b786cd001261e427a8d29176a32b227ac38b05ea1dbc00485890f6a253450d8bb51c6111de3f88e591d02117c736876f1c8e1b342cf859d0f8a35d41368477076e640ccce87cd12fa258474444778dea1b3400d8ddf176a341c1c68a01093a65cc4be442d8b3e16742cb858908ee10b477185971f123dc42cf859d09ea0ee46e644f58ede0bd4c3c80090716356c5da8e38885b11dc3c2842d1ebe3ae47aa8efd2b520eec2f6953110162634cf387e0885b13d4ad4842d1d423b0c2f684851b0510b63b787850f6a0bd41dd8a4b20560e2c27c894d174617b4216892a89f334945da8dfc89eb1dbc7668f75149668c46a4838b176a389223bce911cd239cc72a8e7d0bda536474244478bb20e6c1b985970c3216242e48447263a564c0078c671f0232f46598c990162332a223c39b06e6167c2ce85970b9211dc27a87f1184e32ac6358c7d196e0e34223987889eb0e6c669839b18ce0dcc2ce859f08ee17246538c791772308a23bc3ab157a6562223c875159231f2216cbb51a810f3617a84468067024c019439b826a1a0c3d781350d06187c2ce859f0e6d0d46383842c86231d541a840b1882e02c210fd7ad06222a6a09ac1350c32167c2ce85970c3e2abc39b86710f4a1e8c1f0838707be0edc26897e9018617242f185d927aa0e641d588570852) (ReplayFast.packedGroup 6 0x22c630289ee89cf015c02885e909ce179e2f497e916ca01745a282e30bda1ae45a445df8bce177c5898941169120765dd85cf16590d6617f8358901b0624c9647d780ae01540288b0f14ee2b7cb768b6507721ef68f0935d098a4d7a3d9cbcb15e60ef452b47b18732064c30b875f8786061cc9646e1882e2fba35cc05100a665fa34ac5e908d51a3e4fc91171549192e3c48a168c8f06eccaa81bc8c6f0e9caf040cb8202032a311cee11c6e0e246ac432b86560c9a2e9c777317516163d68758858309b4160458399d20e346ee45298a42117cac144cb85ea1e144a244c986e6188a25ec8910f390e561ca82f9064d049636c812488ff269448f446f899604ba215c6b133f50fee2c281b4873b2d0c4dc431facc20c7a1c8c33b060f057cb0f416d82da1114a7f41e988ae2cfa053c0a72c8902f626c86ae81770c1c014827507420c140c3818b0dd20e443af880d0f7a5f444aa81f503f207a412f80c908fa09fc2f1937928aa04dcb95982f0116056c25e85110f5e1a3c2f083ed12de192c2a6839d017603b440e40bb81764b8496c91cb12ae4b7cbea80932cc6241a05dc0bb017a474492d92c32f360cec12498a1103d02f62c8806d00d610f405e92bf24ae207c19d98a081772434483886f2a0202f405d8069238e68e48dd439d873a0fec8ba917922c645f48b791730f9614e419d8e6a87f711bc1fd91a1234a10ac8ce446fa322463c8c5842b8a721f2c65443fb83c22e84427916922ce459448e85390ba50e768b591931742469a1c8c3070062032437486b90bc66312183c3a1019209d4b15418b860e062cab642a18c32088209ac72d0c5501962e895ba80bf250448a88f51c820c5c509405d8b2e1ebc341868b00be01740628065026a66447894135873a017406280651e1a19c43c98597073618acadb8df9018a0de41cc8a8707563a6c1db97b71a410196cc8813500ba14a41ce8597018a01946468b7119020e6c237862b070e0de211dc1470b0504d602e85292d460314647405db3220e44294839d0d061a2c34696a30b2e031406195cb00ba0fec323862b0e4e1c8c1bc8a8706ba0eac1cc80a30c6e160c2158031047501761ce839100ba14a434186712d46165c06285c9026a001c4f895f708fe1f8c150894119510a8648b874f0992202c4c682a08c6f515434281b6854317744af82a08c231b6442b87cc8bbb3dcc4af8f6a8af3165c31245298c0217721fdc50932c90e46345868300bf017c03291b5340501962848b8a80bb1844300839d0d06165c02e862b026a0e4202ec6110bfa17a4294868b0d0619c4b518597018613c430d9911215e01742c18413236a270c13283fb00ca3e5c7ce8f911e7e1be436c8bd280cb15e479b80651e7115e622e86fd099e2384472947121d6259c7c643fb9eba3d8c79387811b2501761ce868d15ca05c430885790c02186cc88815b0e5a14a4062868b08221a0c00185970a9a18dc3eb938f246a03cc0f3825310a20fec484804f00ba16449ed4637873a1a3457281470b2e5a8c0628f610d2a0e641bc43fb8fae4e3c07994ff11d60fec9e44611873a1a342cb8611194a18a445c814715c918463c999c88bbb0e7434686830b2e151c31487b115c914a62e499110b2e0314312860121850e763388597018a1ecc29485e90c020e72259cbb717762dbccf9895e891b1e24458439d9382272c4e9860f13b1060659e8b8f1796183c5f140c58a2217747f580c30bc2144431b86110ce21a3434585bd11be246c2ee955f0b3e162437080c90bc60314c37848d32e25d441ce994d004a14cc25985e90ec6116c17590af0f2e260c0c08b4f15722d4c5a48b41168a1dcc57b418188521c040c08b9f16f62f445dd8a210b9a18bc568418193222e4c5cc8ac316d21dcc2908180932318c43808a61082e24d44818a390a3e28324c1ca5d14ca291c5288a4d0ee61aca2eec5e33382237c30885110dc2167c4c185dd018a0e724c1c8df0c221a344c180c5129d260e48d85e10c22165c28886370186009401094bd13da14cc10f876305d6271c4ef89cb13a627443188787035924f610c89ae92371e3c81e87050532666a2dec5bd11bf178c4e245bd8f2a184428886e1018626f40298025004201542f1955f329a1e94c1b8b4306aa60e425982ff05ee666c13c83d732da16f244bc5e31335184628886b10bc61b84259862b0c220094c1b4797975a29c46058b5d17de086456d4611b2a614442f1862b0b3e1674557450f91be0f821abc53b0b1d0a661e487e70c220b7c16e82990b320ace2ff88b885330edc1e587e7112e0d5c30882dd05be0b8414c8ca7187632cc3c5851f129e506466895bd18a6143c662429987920f5c3f38611263a0b7417087bf001e1ebc45c82210fca18ac5b582b308ae59d4a19963105310ace3df942128b65974384879705665a7cc828b79175d22c637d822928e518464588357112e1f9c1eb83cb07920f141db86110442252a308d4190b3e003c2ce8aaf1966308c6538cd10c220e34c4c987891631f9c1e485ff0b2e22e2308c78f085a3adc2fc86b91172189c2df859f0ea60202287c38b17e50ace37482b286af24f43f383d707960f241e287bf1236319c3088881085a22e43d7862b12961f941318b6b0a1e1ba434788b12cea516cb2e82b386ae0aca49ec3cb079224aea0c8c688c23)))) (q (q (ReplayFast.packedGroup 6 0x2fd41e583cf87a6302a1dcc181030a078442a895104060d647f5805700a2674c3af83b9070e0e9c1d58bf5079e609c40685e907961fd41e9cb8f16ca1e645e543cf86b23fac02b805133a60edc1e383cb0fea2e3c5d88b0f15be61e4cd485cd167a2d545e543cb8fe22eb45ae8b0714e21e0c2f884e68773080c1ac8feb00ae0144ce9875f00e6007c02999f5065217242f185d9215e0f6c1db89fb0772037431481790bae0f2c3f88bad12ba2f1a1e5c3b714ee1fd45c78b3d17961dbcc3243b9876e17242f48619035a29dc3fa8bb1167a2d94587826d0d9a28f422e93eb155a570c5fb41ad8fe20c340d683bb160d0e760e483da86b301d4039807700f20b144f74329840618ac2cb85890c4e01cc03b807907b60f841db82e9065203243748336865317a403a807300ee01e418689ef171e2cf45f185fb29b22f2a186c5e90fe21bc44f68b35175a2e1c2fd87832aca2f1a162c7f113d9080e03a807300420ebc2f2877d0bc25fac38f4185830206120d6d41915b506160c288df0042007c01180250326080ca64800f035a271a101c18504060f2c4f34203830a064c101800f035a626c4ef84170c5218ac2f485f90b92178c4e999bb06522702101cba513a2003c0d6c3d30619064e02b80530bfe5f620c2c693135e14ac46f81ad0326626c02b8051040606144f389bb137227444ef87bb04da12b420b85e923ea4f04260871727d506b60c9989b035a0f141e888df135e080e4e3868f0452277a0d6c1ad07a226e20d6c79b079e0d620c9c193076e1e3c1ac87e90d760f44a1d870d2b9217a4c4d89df138e26d431889b90f120bb4a0c992f13da274c0d689ca83270edc0c98693135d064e0c983b707720e741db869283270edcae486071375061646f89c6830306040c984d3058a13b4a53805700a2185428a997b0d8a06143af84b3135e0efc10189b8830b014402b861532f611cc3d98185161e28fc2eb83bf156223ec4dd418580a2015c30a8707030a14542f484b3077a26bc1709903325a28dc4fc8179115d13b6162819309da177c30acb65148e179e1de89c70ebe2b9a2efd4bd167a290c1de89c10ebe2b8a276c181294d0b160c094a703260b145b28515096701d4039807700f222c2162c4d3032613b438385150bd2015c1b588e500a265ec23982c50ce212cc2fe889289a7064c0c084d289db2d942f385de89a7134ccc88b5d14e2145438394bd30362cd451586dd04ce13b4605861513d913b6028805732f611cc5e387b90e261c1c39982cd08b60efc1b5948d17dd134ecc886c8832706040c984d3332213b4364cb4315b513b6cc88a710d1e015c011833109da08a43648bee8d1f015c02a80510f7913b6198999109da12fc02b836b0f2d13b6538805700aa626cbde98f517de2eb456d8417181d134ecc88a71055a302cc7a8adb0772134a156c3bd09a508ae5878aad14660eb45f1419383020174a5384bf00ea01cc02b807700f20dac0c989ef0ebe2e6c3eb4193a94e064c156805706d612fc03980530dfa17c42768655101a08acc6f465593be24f41ce422b8852015c1b587010f6a12fc30b875f173664b452987b302f2118cb62891712a620fc1358a3e83270ab44e88bb114a21d7c57883bd0325060632a989b045606041db97e90bd2031402e85071d821c04cca87e7078a0f2421487350ce226bc4dd873117761a3c5634731945227044e889172a651ac64dd86b113a11c06317863117a11ac64e0826d0e0226ac45589172be254cc547468f84da1be43da878904522774404845d221a0e345024655845606041db868f09db064c156d81b0d760ab20c9c05d018a015c1b581930caa1ac431887310b92189c31585e90b1213b2398c6fd0eae1adc508873117251d5e37e99611316261ca4399bb1646305450a46b1903a2e7c3ab8bba8cab015c1b580c500ba064cce585d90bd217ec315858913be13b637e863112be262c4c489010d62099c4d584ed0caa2c62358ca110caa28320c9c6fd1486299452889f50c6217c4cb0898b130e53344d59927290e29841328a3f2a6619c41cc8a570d6217640c9468f8456060453b805706d62fdc37c8631018a017459e8bb108ba1a3c39a8d0f0ce2298449a8a3914660ab637182ac8d1f1b6422e87b5076e0b341708a3304ce1a3ca468ade8d1f01d4039807700f20f1c4f744e7954a1a3c23544d3960e0afe3af89ec855b0b841d582ad27aa21e2115c22b00ae0dac0c083b733222fbc60586f9018a017459a8bad08ba105c2f88a7d32c2262c47184d3018a2cd460587b700ae0dac5f7863114e20afc4a986d517b908ae115941917b908ae115878f336266ac4f6422b8e0a0edca0c88270fce606c5528b070e6a1fbc5154181830208aca0c8b5c845706041db84e70bbe2d9448d8b13169e1e3c5a08ec1169208ac7dc805f0ef62a122efc05706d62d4c4af8989130e23d4a4385df16ba031402e8b13168a54cc5a485d9168218ac2c499af169d177ec8885df1681060628a99910c0a27b4273805100ae0b14338997b08e6237ca5e818100ba139c0288057058a19c4383997b08e60dac1db88e5112612ca472c05100ae65ec22d94bd0e0e2cb431886f712be606c4c38a4314722812449c6d911ca2e7cc0d895f14a228444c5826711252396a998783101626343f0895f0dfe299246fc6030a29) (q (ReplayFast.packedGroup 6 0xb1a010ca592451007e0238025003e008c28480210fe2279a023c025003e008c28480210c0a1ae402387f11781011e0118605304e0f1c1db805100a607540bc875f003e140406f8021131e011c5218ae312862ad2023c0230c0a609c1db805100a607540bc8025003e142406f80210fe2173c54c8a6a804b007c01185010042037c3c1820300ea01440298a71166a1bfc15687e1130e521c01286050d7207545e381790969009610189ec8047080c010802314e2656c15f8203004a2ff403c801f00e6146c06f8b5d00420ab4cb0898b160e09b44f6820316ba00843db986f178e118cc7f8bdc804b037c1018b5d00420ab4cb0898b11c601d400f84f10a222cd422e8047099d008e02a801f004a144401080df0f0601d40118a47138e2c4c37f85e70bf61f84aba8b488047015400f80250a22008406f878300462704521875f0bf62b8c59183bd0a4601f4c704023803e015430e80250042037c3c1807500ae0dac03b809d004665844b883b7077e19543af8ab08047117401086fd01be01d400f84f11316261c4719487099e54cc20b80230bf6277a04ec02101be1e0c4d78a3b0ebe17ec51f8a570776173c5e24055803e009428880df00ea0084278805706d601541db809d148e290c53286fd32c2117420b968e813b015c1b5801f0a22008406f878300ea1bfc3f0898b130e238ca43809d032627045968b9b04322ad20c9c0df00ea007c278845d2a66133c20b80230d72277a04ec0df00ea271c58986b92a662d2202ac05706d6609c06f80210caa271a012c19314d6009400f861d16ae01e4039851b0bc6037c0d680210fb2015403b8ad504320efc5f499612b8602741f68987153e1aec9f987b1165e2c0203bc05500a6293a012c079003e01cc28d819316ae178c06f84f10c4a16240128be9164e2f0435c89e6804b2d5c03c801f00e6146c2f180df035a008402a802500ee02741f686ab318a0324512814927aa0f7c1f08a9f076e0e64d1085d683271fc401040df835a274410181ad175a294400f80df0c3a06b43af8af100ea00840288053077a064c0bc81d3078e2b0c3c289711316261ca6693f30d5a57c45cf95c31515064e0d6875f15e209b401083bd01be17ec5c98605168a118c03a874909964764561838733e9037e0d6875f15e201d40108193304e05e41e38ac30996294203ac1ad0042007c2f480df0bda01d42848b0b174a66243f88bac81bf17a4010801f03b617c406f8b490a122c2c5e099890fe22f1a06fc5e9035a008400f86b901be142458589e733120b120edc5e9035a2e4c35c89d0835b015c02997d90c0200843ec820306b201744f3419380a2014c6e2410f819606da06fc0210bd21ae4171404780ae01741b580471759027602b80552b8901d62f685ef1689011e3708b5c80430084023801f00ea144476094a72fd2209c2f4861d2b7a2bf41db989b0e02064c98e89ed138e1ac44d7407595fa4c7400f807300f2146c2f1809d00ea520c1e296af07321aec30e835d06f901d603a807300ee01e480585f90c4a22044f3409d80f2007c98e80730a36626c0c98afd008e6154b02912313da271c4ef89d3135e279c4e889bb0d9a118c0ed407d8b9e173458c4047b322007c0398079008e178428d40478bca180c1d7807c8043080c00f80750042302c04e85e901be14442808c030d9a011c5d885f52b960f3c5568137070e0e3c9bc8a32808f007c06f85111806302c2808b65013a187430d8b8f00ea01cc03b80790a9a043c5fb80470b9a2f2c2fd89ee808f105c3c3801f0c3a186c2f489a909e201d4039805700aa011c028805300ee01e43e893db23fa4da42c5858d01ce53fc4f7824b0bf62a742318bca821f015c02a80252b861e441f68a770cda19bc33886ab0d7663143d880c914660b4c11540df803e027430d8c0b171e01d4039802500ee01e42058b3d0ba2037c4f78605167a01cc02b807916ca146c1b58bf717c6105c20093c881bf027403a807300ee01e41868bb0813b015c029809d2fb22ec204ecc0b00ea01cc03b807907722e3c0d68c030ede007c03a807300a2014c03b8079013a140459e89ef03aa0ec4c138179161e0edcc328a76813b17340d68c030d9a1dbc3da89a9003e13c4039805700aa011c028805300f22d9428d86f308c617aca9485e32a42245c06f9371251a4f748a0895302be039c0ef8561082a02740f8884f021e1ff20d6c01f065206b45e5432980ea01cc03b807906510ee65e583298d7227ba186c60113dd06b629184f100ae1424288836b16ca2cf45fb85eb08c6173c20b86f9149216c20c2c38b2055060636a852880472eec20b8b48803f06140c080570042007c011802500a206b460187b704062ff418683b713ce1d7cce983c71602532456a82f50f0a3fac5c08ba50ede658428f89871fba18bc5eb430d835a06041018bfd32062e0454f89e700ae008400f8023004a01443af99d3325a203458094c902f22f041c584b8835b06140c0805700a20ee410183590ebe674c7f583290b92178c2ec830d304e64b4c8185e9035667d40d68c0b171e2d945878bcb155a1b341c58798861b42bc02b805106b2674c1db89fb061a29dc6058bb116ca2c3c5e58b3d04da1b3483e8aca861b1fc418694dd0c262d72194c20306b23fac02b805133a61d7c31383290bd217ec1c383a70756) (ReplayFast.packedGroup 6 0x249c497893311ba12646d684f1059e606c3818f6c8423173c0878d3b07560b8436a87750f9a25f44ba874f281a604c10089c91d7a36b48868cab07b239b20f7c05b03db0e8ca00801280b7016c79181ed01223c942e6810f1a5207bc1cb8ea483df024479285cd021e34a437186d30eea0da41c587cd12fa1d3c321820105c20eac16899d52a1a0edc278838483db6644791410fb43223fa02dc091295a24bc47c8a130252283c4938911275e025420085cb0a421dd40b488b312f6183c250845f027613c422085890bd203c401b86d50c5e1ee402d81ef11fe55e4604810f14fe212c0f641efa95a24bc47c8a130252283c4938911275e02542e585210eea05a4250845f0276110407880372e06207c40d8ff1108e300451883b5181214bc0bf405b812252b449788f9142604a4507892712224ebc04a84010b96148430784a108be1dd409d844101e200dc36a862f0f72016c087884b03de5c0c40f882311de13f426384c302fe523c42c826f0ffd07be3dc862f0a42117c20086d5141e183c04887750b9604eca568927125e128422088f912224ebc04a8a130252016c0878993116625ec47f87f283db24449d7845f0f7207b2087c0f1006e23b441084fd016e131c261948f10b209a440040918c5e1ee47008e1908be172c36a8b030a420c642f48091141e52b4250813b01e2249c4978589088213c448888f9275e284c0b480950212622c4188835108e23b441080b7021e13f40f6c4c702fe09aca47410f8e1e007a048ce01063217a470c852116061b542e5840108be2a9c555862f0f7207b447b8917142615040b493af024e04242c4844502f2622c41888351072218c48785110926236445995d904a2144c38785912fa6153c42d81ef0ff608440488011003e09fc08745139c0238642e58401160614840f688f70a82162418c85e91c72144ccf18e0a8a2738640f68917275e23dc5098b0302d2622c41c890f080214842e58541088a66ec2c8451189e238647008401160614842e581ed11ee15042c49509063107b63388e190daa172c200845f0e9e236caec84932c06094407884430a22025c140963f03d9144670c84010daa236cb01845f0b96124c07884f10e9e576418c8b03154e2aac317888b12c21bb42638e3909fa29fc36f88e91c7654040b488f111ea24444bd98290f9a0a1cb8141698a42172c2008a1302d2150218cc6d51c32172c200845f154e2aac4a0860f29b2390448b891504a2111446d88f50926580c50980f102d2203c037885f128e07b44b08a7f06321a020f6c1ed05020842287c5cb0c4a189c2c484f103011436290826b05de26641ba88ab115a1d3c40593ef0a7e16da285cc7b0a0e3b82277c14907c1132626494191b0913262778d870a1613246af8771185613bc2888d871afa1e0c15e850f1af203146bb81931afe66dc29185cf071e6384d0d8cd883272e6c2fd987d03260624ce586250a6200a428c98ad01b913261d3850d1b062a8c2644511857a30ac2cb999e8a1f30ac2778d87057a65c4285450d89de166a285c7f11b0513be3c78edf185513b63a697a089cf1c2cc2444d38ee654f42a044cbabb616d422f819687f7615c0dd4285850a241a194c32907f512e63d0887c832f0ee4780819709de63646404197832e320225ac2bd0c55065e1cd83b91e021534007870f1dba065a1dcc39b0fe2506477f439b8d7e3bfc77e82bd00ba3bd41cd8efb1902141c5cd99711e02392c77382191b150e7e1cf822a87373bf41cd8f010a0e32021cdc3b9073657dc74b43b987363a5c4b18eff0d060ee424e830d0786320224ec7350c560b9c17280548737258c77f8ef90eda18bca9182250d061c0c4eb8d1d04d60e3402e839b1dea12d472583bb093a362a25ac68311fa1ebc03b80530c4d127637f8783221a3594a7a94cf0ab252aa1e7c3cf09723d8c24e8f5f110256f21e7c4c109723d8ca0c83cf096a399a25cd4191ec218ec24ed41902be13042658f63093a399c1d383ce896b3b74650415f896a057c7b144b5897212d454a8f5e896b506425a44b9a832127425c8f608997141c65044c987da11da260c3b1194112e623b863a896b1fc47b044b39dba2204303840a8407080c05d449d9ec232845cd863a879f3d847078eb307160cc40af8f630f0a1fc47af805d1e9e0f3c6d2846b33fe17c4cb88f2682bf2bf4650414182be436c0a0449782e60afa23cc38908d5007e00f84c888ef007c287442d803e225a150c01f0541105600f88488817007c45c43ed803e1cba159c01f0565001e00f800687a7007c29643cf803e10b21e5c01f08ed05de00f817686e7007c1b94011803e00421cdc01f0735088600f82208773007c24e42bd803e0af2120c01f04810ebe00f8c7686fb007c2cc4359803e2c92194c01f0d09023600f808c8157007c055430d803e2a1a030c01f00c109de00f827685c7007c28642c7803e125a162c01f0a950afe00f8a6e8103007c04042ad803e19aa125c01f163508ae00f8b16842f007c39b4203803e085a0f8c01f1309076e00f847883a7007c58241ad803e144a0c9c01f15dd037e00f8aea813b007c572408f803e142a03ec01f15c101e600f8adc80ef007c5694075803e52e2039c01f1579015e00f899a80ab007c4a74053803e2aca028c01f1551011e00f93e0804b007c0474023844a))) (q (ReplayFast.packedGroup 6 0x5440795012e0602dc04b986a802b50046044011803e017c31f8091040e18f401d804704fe244400a845f00222e3402d80bf0b9e0e2c0f688af2a6225f40bd817d0a4a04ba02dc011171a024400f804700be0054a06863f040e18f401d82ef04fe1dd431787b900b6042c45d85250a4e16ac2d180bf08be0bbc1c581ed06ea25f4138812f91b61ffc249849b103e03c405b410b971a117c4888741017e173c0f685b712fa05ec0be88db0926126c22180f102165c0a02dc011171a024400f804700be005422f89110c7e081c31e803b05de09fc3ba862f0f72148c05f88bb0b9e07b42ae85b712fa20640bd817d11b61ffc249849b103e03c4b8140118122007c023805f002a117c488863f040e18f401d82ef04fe1dd431787b90a42172c4a093af117605ec0be805b002215742a988190302150447b88f511b625ecb0181ed01e25c0c60498b88023016c048801f008e017c00a8911275e05f40bd82ef0eea18bc3dc8521117625042e5845f0c7e081c31e803b04fe00440c08541088623dc47a88db12f6580c0f680f12e063024085c81f116a1ffc40c84c30ca2107a008c091003e017c31e863f008e005448889410eea016c2f485cb08be1624085849311b625f40f68f8b00ba0044287410b8b122e4202dd401008d0056a0082ef0eea18bc3dc8f010a4222ec59d863f040e18f401d85a11e4a631c1c587cd191e25ec47a85490a8204ac0948589088a016c231846508ce3bcc00a890f0b221e2c72c8605058d016e17787b90a4222ec2d098c707161f344bd89110ce24fa42a78f0b0216523c3268f1f2bf63bcc379805a821709b46cb405f80be09b46cb81911222017c13782710d4e1a5c04882ef008e09fc3ba812f171a2e2405f85cf071607b44be897b0e9e2234324831d06360fdc0b381ef021604242db41ef90025c2a097c62f0f72148420085cb140e57645058e411176134c497855311ba23e4249816901e20a14632405f8122017c2908197025e25d40f7412f80be14840cb86d508be2e245c685270a4a0244177801f0eea18bc3dc940d291e02fc2e7838b147a1f341ba897b02fa223450f831d04ae059c097883110ce1fec40b864f066a0b0c118405f81220bbc3ba862f0f72064402f88ba8323011c048892712ea0644aec81ef817e07b62e7838b0c21064678080b528023c9205ac2ef0716550a02fc09105de011ca0680b528023c941c5805f06dd02d63bf801f0c5e1ee422f86d5291e193405a80bf0802172caec8a0b1c82016449784450aa6237424980f10e22131c31640bf83da3dca05ac6d50f7218bc22f948f0dda024448882ef003e19c43ba85cf071618442db829712fa25ec0bd817d0e9e2234aec8649063a0c6c5c68f6d07ee059c0978669106208940f987fa80bf0edc3614047803e02443ba862f0f72017c0098521008e2cec59b8d291d4a1b5c10782ef071209ac05f8191217267e41488255024a02d405c812b103e0c744cc886b111e22240bd874f281a22ec324974b07f21ffc40b8341056e07ba0c8c38905de083c36b85210ce21dd443b952d116622343e7897d0c920c743bf853f11fe542c792412584d60e24177820f0dae14843ba8ff1103e04940c8829110ee21cc44687cf281a0c6cba582118672048a0f7c6530461064605a80b8824b09ac1c482ef041e1b5c3ba89990bb605f405c40bf8a42111421f86750cf2134c78f8f230b9a258c79240b587120254233850c808f017c0098521003e02443ba845f0daa10042e58047041e3ed41968a0b1c8201644978037016a17a42c488dd11f2124c0b486991c6a3b9460482ef032219742a98b82808f017c00985cb08021b5422f801f01221dd45168a31017e38d40238d5c817f017c048801f00261dd43bc85e53322356c339850f1aae17a435e405f817e0e64a0c80910eea07bc69d8d5d024a017c2f486a9184d04962e586d50f9a04944be897b02f2236c47a829c83df02fc1cc9419012208447b9838f03dd084610785cb065a281c497817911ba23e414e41ef8122083c05f83990b9e0a5c7da8ed3171a0ff415e933125da547c9be8b29272d02fe0488f011a52083ca0c83991e4a17341c78c8f293a63443548b1505424cc202dc05d1e45011e3e6812512fa25ec3a788db11ea576424d97bf02d2083404a844301e2400200fc01f1e02016c36580910eea011c49389752bf234a4a008f250b9a1f341c5813b1d49011e00f809100b602fc75281ef08c63bcc22d89111e02148438787750c5e1ee41348e5905da5ac445d8f0b0f123c7c108940107423c94bcf8029060a05e40c398af0bd2011a134c70f2f4608466948b67071e506479240bf83de118c779846708ca1a74353940d12663c042908b3716761b2c3ba862f0f720bbc45d94191e4a1734087838b147a34a43e68375076e323c05f897d02f61d3cc098641040e1ff400a88cd04221e2c3728e5884230fd47798f0b10820bec10887890cb6396411282c484231e344ea8d9683df3c04365862f0f7207bc75289e91b2d07be1d18f250b9a043c694813ba80e323a00fc1ef0b9602443ba845f027613c402d870f0a4212842c4860f0bd2007a0f7c05b012207b47b985cf021e34ec1d586cb1956501ccfa8c331d79016e048805b1ee2065c0f78f730b9e043c69d821107163af44e482a32f4608040598e6d3026) (q (ReplayFast.packedGroup 6 0x8bc43383928183030483940c98ae2440c0278043012e10e4bc440c182e602fc86e83311fc102fe07a80f32212431c12d82be816f3ec4124824f2156424c1a4834d0b09025e31986310a9a15c488184390839016e04b805b20e5025e86e81731f62090c129824904ae093c86390ab2232424c15f8349069a515423f8459123e442487f802516a215ac07f8fed032a3f0c2a1910280b7016ca2a405f80d6077202dd0dd0662010c185835f113a21440f04047ab7e4422021d07302d6437201fd7f9077a1d1439c873f0e8e618200ac0151ecd00d602a837300ad008e3d5859f00e60f8200fc01f018a004200fc035003e008c01f80c11dc500fe01182cd0a05008e02d80230086083c36b801f002a2c0c023838f11fe25f44bd952d111a42e414482650d4e099c059803f099205e4a5f8d7505da0c7409383990369011ea0c801f008d016ea0c801f002a1734023cee507623352021c01f1a32356c00894a31aba007c01187c5002a173402183b1184d010e6c38d191c6a010a01ac0110b421ba405d80c90756178c01a81bb0c8e0fec1ce8624808723fc4c084808047315c00f83b11be1007e00a80110086007c71c85e119f609ac36583690a422c0c23e862f0f7238d471d85cd0f9a25f44bd89752a5a517c04880472a2a0bac5b08d6b04d61bd41698be718ae58bc01185a6808f18bc365826b160617343e689750122382c4be874f2a5a011c102820b281a2a9c55583690e86002402f817b02fa025c2d6805b1132206c6b589a117ce0d84059840901724b8ccfb895709be4b7204bc7b913d235aa048c7b908c616ea023c26b0d96604c38d828a803f010c00a8521160618bc3dc82ef003e356cd238c010dae0e2413580471f5e17343e6810f1da626c400480b512fa25ec1ff8257117654b4446833933f2048c18e40478bc2004200fc0430022178400885e30d960bbc1b48015160638d400f8d5d0b9a1f3461389751222503402f8179008e3514048801b19cd02461b483b730ee294a023d8b519c234ba00fc5e30d960bbc290847d0c5e1ee413580471222503445d974b06ea0edc0bc801f19aa025c7c580910b5227a46e740978c0261dc0a581d7315a1892048d9bb19c23d3200fc6cb0b9a1f3400f897d2a5a120453a404784d6083c36582ef124e21cc444954314be57e4cfc831d181219e433d812b0249010e0089401002a010c0238faf0d960eaca008dcf04da38ec177801101920054290862f2b22605c9bc8f4d02f2060ca2a8463145204dc455891701120ddc2dc819b076e17a4cd64047802200540218091075635ac02388ab33ea605cc9a8dde808f1b4c008862f1452011a048c0150da60bbc1c58b030b9a1f344ba940d00be05e400883ab302d017ec39803e808f56447054043a8022c0c3178c5719a6335436585cd07161f344be8c3f1452564464e401f8d961f344bd888d12fa54b4177820f04d6043c4d8800933f20c7433c867b0421005605f8015002664e47b88cab1b5a5fec00a8013003e09cc35d80111b5a0eac0648ebd1c320e2c369862f33ea39b44ea80430d8217247b684632cce191c3c8957b1e5e1364205401f802a004c0088dad0756032475e8e1907161b4c374862f2d6658ac197803103f2169c73689d50d82172422d98c4802b0ec46554011802a004475e8047280e32aa00ac047012e02443ba805f0b961484200801f016e15042c4801508be500413a83a1021625042f493af02f255b417f840a8217100448b810b11b6530444386e31f5d0056023809703160e8413a940100be172c22f8521003e19c4048801505fe55b40bc818f275e245c08594c11e9a1b8c11b97311f5d005609780910a42017c2e587750802007c0238097016e1524094881328021b5422f80110ce218bc3dc813b02ce3d3400a8e930e1657ec17687910cce3e2c20996b1084a1e2c49388d7122a22f4aec9603275e0f941038095337d059e023809700be024429085cb02164ebc0bc956d0eba1d543ba8401003e02dcac68540827702443ba805f0b961484200801f008e025c05b85410b1250043388fad02164ebc0bc84272ad904be290805f0b9602443ba8401003e011c04b80b70a920e8413a94010daa117c31787b90ce604bc14d813b0e9e5304aec86e3061e3ebc534897b2ffd04ee3ba862f12fa22f430882ed1d2504be00f8673008e025c1d0940100be172c29080912a361e240858e631d224ebc0bc8240816f0e8413a94010b96100436a845f0a4209fc33887750c5e1ee447b88f10e9e236ca6089112bb2580c24986ab0dc64ebc100820d016602540788179055602dcab68305103e0bac3ae82ff119e22eca288669025e19cc3c48e90825f1b5422f85cb0802124c2218fad2fca1a0204bc0472802017c20086d500223b941d5809711ee1d3c46d95d92c06080405997e5125a3b8a04bc05f012214842e5804728020044772810b275e05e41d584010eea152409788d911b622cc4be80972bb104be2e5829c821710043ba8917122a202c3a788f512fe57642a48097862e184202fc0111d4a04ec023405b88ca119c3fd4011808e007c04887750b42017c31e801112ea016c78094011e4a631c1c587cc80b700444ba88f111ae007c02f863f0122083431e803b05de011c13f877508be07b405f85210b96580c50981690a82124c0788317088a) (ReplayFast.packedGroup 6 0x247c12981df2f8e424a02fc05f2206013c02d90c701e600048878173001a010c01c81df109a232c433861d222a02240aa8be1025e00bc82b82b5012a3f0a044c1730c6618c42a68097083a108488c806d099a02247f690ab04ba2be202fc001221e15c449c4001889e016c863804320e6017c05090dd00020364688910281b303cc027843714cd0006227858900be0284000800d2b6a08840de40178c6618c421b8016814300e401b90111f8605c408080248003000488c844500b6431c12a805f20e603cc227810f22060f9c0508145004a03f47f6804902d90286021978f2a0a3fb2000d07300b6431c0068fb10142000485580cf22060364087812984a6437206ccfb10c6200e401d80c701b240448498663006211fcb71410f809e03cc00680430c6618c440a880510a6232c20e854d2042510c80840d9806e2fc47e140cf87ce136c25380ce8003091c00040a180b6431c83980f3001a010c7d8806d086e440c1f384db094e033c85580a10111033eb7d866503f6135436340898c6a18c406c405f80b6431c83980f3008618d431880850112090c02f80cf223207a485581e5109a219c06cc22d056e0ae487d81cb1fd9033e079804321ba0674060400181e6010c31a863100023fb40e590fb056e08b4050c86d03c9000602686350c620ae4116886710d620144148001019d017e044808500b6431c00694c502a256d486e9011004e18c4317805f223209840f4909321560c54b2682b901b23fb202fd01120ae113c060893f1066585c88884a50821016e839805b21ba003402f90212022028488784971986090c12f90570252424a050c05b001a017c810901100860284888853b021e11f42548fc301da296a087c05b21ba003402f902120220284888853b0b12010c31986310c4a02f488184370b26243448289231196030420d9119097e2de2050c5890441017e02d90dd0142017c88740a182e6125c03c824304be4464087909280bf016c227814b20221534006805f0152111488c8079028a0282054c58900860d5c06440a1a022016c0218fb100da10dc88183e709b6129c0509093024a217c42798f101523fb2050c3e709b65a4424f80a080bf162402d844f02961534021890d120a242449188cb10a2030488c805f00b618cc318813b083a03b48818fc307ce2fc20a5c54d0206010c0b88079004a437488c824304be424c087910f00eb11142c380c080b701d402d854d20e64424887844101ea003409d8ac1082904ee8879073001a010c808951101930884888405ba0e6442407a800d008618d43199021202200e402d8fed009204ec082811b20ae026c064413b80b63fb4024800d2042404401c9073221201d4887844101ea437402194f300863ec4beb8ff12232093c124909310f642aa02dc00d20424044839910900ea443c22080f521ba04ec02d8158827700e4006802d28a242ac0268249200504be31a863302aa0414064c7fb2ef501d683990dd221200347d8817308a2032488c8263202e01d47f680ff1f8604bc3b28154825f18cc2a6856f0ae244548818403105e5db2064c17301ea003402186350c66095c221812f2126097c0128b5101fe3fb47e18049006e59a404980c90ff604140aa412f84ae003401d80c91986408482b901102530664092410f807618c4317809701921714469405b839a1052006c00d2156016c88783310c6a18c486e8249045e21a4460810f202204a487f812b887a02da094d0dd001a42ac12483310c6a18c4117886910be043c8088125212657bc02d910f10e2251c060911908a65b8c018840e824b18d431783150429043e02d910f21ba0cc431a8631001a42ac124822f10e2251c060911910ce21340b8810f21fe41cc02190cd03ce431c071826300e9048eaf0879508fd043e19886350c620034855822f10d22304433804d00b6443c02186330c5e00f421e8805080e14e488881af021741cc078c0ed1f850306318862f04ae111433f400da1ba016c8878331008618c4317800d2232095c222867f128e228c1b240b78c6618bc29e8406801b43741a6834906623ec431a862f016e04ac1a683491f621d4c006812501e2431c05b90dd20e603cc06089a521fd003607890c7016e437402d910f0662010c31986310a9a15dc881804f086e107446988cb1142265c18594552022003483940f1824605340a7814700f2442409485772206042c07580f1021d04a609180b721ba0d341a483311f6218d431784b902521d62091c0b721ba0d341a483311f6218d4317812302571d6443e81298f5a51548499011062a085442f889b0611048e1a683491f621d4c08f812302160496881844d0fb5048e091910901ea41ca091c0e303d241cc0a180ed01ce043e7e197091fd9042e02d910f086e013c05b90dd00863ec431a862f018243fc43d95e12126515401d9011101e0c546cd40c180b6443c21b804f0662010c319862f007a5c84037889f1192101c29e836320220c2ca2a40b7a1ba0d247d8806900da02dc1278253023e424c86381f510f6514c87f810b0182503a085c75300b6443c0218fb10c6618c42a68575029e1da40a39115220601e420e910911965b3426188e7222213f4387817681830a540f883f080b7016c060810b21564374af7824f065e424a085c0c104924372060d073066218d431880c12156))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc0ef884d10761fec4b48093009e3fb2036c00d21fe000481a88d5007a440c2f19774809f003487f8001206a15342ab84e32205012688480f50882003487f8001206a010c0ef884d119600f4881977508fa2dd425f86af0a9a5dac190804920ad00f631986310aae1072006c03d221e18bc319800d087a101c29c9111025640440009035034a415c8398221066206bc0789728807b41cc0279109000240d401e9011020e0034319862f0c3e444429f97cd00d6101a027c03d2022437483980f50c6618bc006843b080a12247e18d510a7e444400090350352415cbbb972906b63b6a01ec03d21b9011e38d867c807b41cc319862f001a011c88c843f080a05d401e8001206a18c412b806f218e013c884845502060afc5ea825f2156424c122867f128e21c2023c175007a011c036910900f2431c86e907300df000481a804b008620da036c62f0c6600340238405009f12242438fc3035e4442023c06d00d610ec2199109220641cc005c45900163fb407e90dd009a219c236400b82ea01e48638459000240d40238b3f21ba002c85540478c6a18c40808fc3008e42ac15c869b0459011e0808fc30126013c25f80d1104a11b486e400d918e22fc460886f104a213c839800d086201b4035843d087610fc219910f221244648818047218e510c808804d01fa04047f68fc3214e5d8c15c84bf2156013ebdc803119c5013600090350c6a18c40ba8b3f21ba68e48554047801a10fc88c843b221210f488788c91072000481a804300f205d480888750c3e4442006d073117e20ec0009035008e443c027901102ea003405f804d2156415c1c890dc801b00f44648001206a012c021806f001a01a609490c6801b000481a804b0086232401e806f0486011c887804f202205d483988bf1076232c46086330c620afc884800d1fda03ec5a88b2108b2440c88c9755083640ec1289115097e42ac84981c728b6415c1988306801b011c887804f202205d4461881f117e232c01e805b2206003407f885d1f85016e319863100d1013e83988c1109e016c0274069898a106a02dd073119220e44638865000240d4021806901e603b407a90c71f864424415887521ba0c2c88881250956086c849404f80021a9481a4047a0e6232441c8001206a011c80881070a7a5f8a026c0ed009306847e140479182241c021902f117e00f40009035009618d431985392222069482b810d0ff602540d78fc2801b23244638001206a012c02186310c5e112c590824300de03ac07b8fed218e405c2e29118800b42ac86e824521250006006804f20ae00048089021009a15340239102800300140279057037e3fb400090ff0092443c21e9073008602dc460884f31e1013e00090ff0092443c21e9073009e404429e80b72caa0292027c00121fe0124887843d001a18cc318862f20421534026910307c6233446084070a720322026c00d204241cc02680f301ea431c88484490295013600690210aee15ec83980431f6218d431794550616247c84990dd049e5f1c0f24049800a41cc00090ff007a00340218173009e2f8482b804d222a07347f6804901ce026c097404d82e600340278be120ae41cc810901102aa0414016802f000a000487f803d0086016c881988f089612fc38e8fed2f1e03548848025087603d412194ff009a655c855405b808618cc318862f086611bc29f91110c3e4424adf84c32e222132027c173000a41cc00090ff0c6618c4317854d0ade15cc2b89115220610cc1f188cd116a23044148921080a11f40239057009e3fb40e590fb00b61f7c2f9405ba1f6415c8818631097e130c884807b15f240f433b861f2222182c2d287df1f2d013e0738cea808f000487f84330c620f8c45a800520e6010c0df97ab1fd90016839800121fe003402186312b6a0014887972702ae15c42a6910308660f8c46581b9109a187c0234005801a56d4808800121fe010c21e853d016e230446489071072163c052854d2892415a000c05b218e010c839800110a64332000c00500024424006863311a2013c0ab85d50a9a15c488a976d2205013e00680052b6a4044839803900b6431c021910f009e440c06c90dc809f0004884910f088223b4027800d000a56d402d90c700e2153435784bf132901c6887901120ae43048889775095e06d2027c00d000a56d4808803900b6431c000910901ee010cb93944920e64374887854d04a61104054890d12162194491872b102a04940609103009a424c88c90ab03ea5bea002c05b218e000488480f7008600140df81c1038641cc7f690fb222a0aeca8980d2800b016c8638001221203dc0219057000a44540e681cf20e63fb487d951313fd001600080050bd2003420a400580b6431c000910901ee00347d8907300e2415c002901102264084a2a96cf2fbe15ac48f910321ba424c0278435176501c6000910900b6431c00686332cbe046cd1b8cc3037e4454b6790fb0a9a3fb488182bb2eda20bc0384005807241cc228817300b6431c000910901ee010c0448005013602547f68fc301f2090ca7f843500bd022608490730072000488480430c6a18ccadf884d0ff6013c02fd3e7220500068398001221e003402f9727289656d401782b50369017e02d90c701e60004887800d00863ec431a862f00be404408990212fbe15aca2a90dd0616) (q (ReplayFast.packedGroup 6 0x29c70140a3814a028c7108e0b1c02029e22e8b0c814b38ac9ff8dfa8147257c4c58987299a201c03286b714c237ca050c3a9184d027e76c8d191f6a3a9204dc62f0ee20bbc3dd851f117602d204bcb2b08d5022600393d480170314a5383b731ea1e3ca488507104e001ca0c870f07c20e1c04980970112002a04bc78f292219c403b40938bf2430a044c0891862328c6388ca904da1db421740898112331c646850b187a52b4c87910c81131dbc0448c87186e31d436c823c81131dbc9ff86d3185a08f4636400b98d2316c62f93ff18c5001e0038299294d001e17282e70016001a03dcbc30dd501e63dd8a9080eb1eec4f440318062139a038c761124901be181811b06a501b63dc8536808311a4020406b8f6e0d12034c5211589012e1d28358808739d47498d051c8a312c6ee403da73a4bd499b91a908324902003c055000e04d43d7400b81860b941738795007a012c1be87530eaa1ebc156823b12de051c16d800b0b0213844b9403d85ce0b84172803d076e0f5c1e38069008657dca0c85bd00aa252c2ec83790f5e293cbd284b50c5219c41128063165617a44db87e11316533432c83331aaa38cc55f8f9e80d300f41e383d72bee1e5406182e505c20b9c44885bd00aa252c2ec87af0e4a1ca4051832880871e54061877b07a612f201ec3db074e0f6c1c387952bee030c17282e105ce5064166803d0ce20ab43968683114a25240a381730286011c453902912e6116c25a842d0c52015c2ec80430bd2018c3f189b71656017c3f09565131636e476799751f1d018e7d3801f1f3900f617282e70079017e6ff8ea308d6365202dc01f1991013e02d87c5009e0e3c1c58cfc80b7341472283891bb9013e2c18dd0809b31f41c58cd480970df4ce8404980f20afc3d740478e9a0c42021cf651d76385c1d68d38807b01543d7403bb272310c60980c518da3ed463a4039804e04da01bc40b0c4a0dcc2ec97e7043d00961b98624802f664c193400d801a0f3c2e88f94801b172c2e78f6a801707ec671400584c25f0cb6440018016443c0009035007600148088107047220ec42688450086058c839911103be01ac036400b800a404401c907300163f0c076800d2206000481a80430c3a077c88a884d0abe0b22006c037001a43fc1f3800b1f8600e400b975b0a9a592c23e8024806f002c0854025800240d402183210079005e0009035000a404408380370072012c25f84dd1fda0394049804e801700e400697f321fd001600690ff0072113c00297451f85001600690ff002e05d401c844f000240d4021862f008e002c863810300f20afc5ea825f000a437488c90ab212621a443784390676217c42191032e4a24e4185854d026e041409f400b808e01ac00690ff000240d400591190872440cbba847d004a5404427803d948241ca012c03901725e6c04a8fed014e415a005c03d002e05d400690ff0072113c31a862f009220b40058025009a0984434909310be084a024c04700d6000481a907300922134352400b802e011c035803d001600e2024c039001a43fc227803d002e21bc02680fd1fda024c01b8001206a012c7d886350c6620943fd90a7020a0ae4c1790ab02462dda023c03d002e00dc00690ff0072113c00090350096010c024882510ce001486380ef1022248c0239119009a002e07e90731fda002cbb19103099a187488a4047807a18c43178046800b005c0ba800d21fe00e42278001206a18c408182bf17aa097c0024049807a00dc00090350096010c40280ed20e500f600b81750072090c15f8068802f443c01e80171f8500f601d8039001a43fc00090351a220684881907320ae10dc18f803c802f005c8498049001a43fc00090351f6218d431890dd00b6017c88c96c900620fac1f380ad326e273c8818759024610dc01e88f311a642ac4379a3880bf00ec021807480b700dc00690ff000240d402586350c6600bc08281152d92415c88c809510060302024c00d21fe3ec486e825704a6092488c90c721565b24017887a802f005c12790dc802f00ec0218017223201d486e4017a1ba41cc01d80370072003487f8001206a012c0218fb101da005c0a0910306620cec06790aa8077153401c800d21fe000481a85550aae445405e9102806f003487f8039006e3f0c25498d68073003487f80431f6218c431791090092443c839805b007200ec03180c72022424c3c895bf10a2233c11391190f4a11fc13c405b80b613fc037405ba0e63fb4884800d21fe010cadf884d1196017c21a805a80df4424000903520ae04340388fed013601ba038d073000240d482b910901ea003487f8089012a3f0c03885c92ed6153403d910309c6189a03dd10920e6010cadf884d119618cc318843500f6106a038c001206a442400690ff0092443c88884af035e5dd4808910300e2157c30c91148113000481a810d009618d431987fd109e41cc88480432b7d01ee25f96e080e318cc318809e80930124839406f81d6003487f8001206a012c02186350c661ff4027883d097e131409e91030a9a1aba027c6350c66556a024d1090882000481a80f50092404402791150aaa01ba027c00d21fe000481a804f1f8601bc2ab910300e214ecbba84af222101c60009757206901be00090352fe225a4888806d1089013e0009035020e00e402580430c6a) (ReplayFast.packedGroup 6 0x3e61d88cbe81ef17642f282bd1f3a027c7f28f770f06588c0158589215e178c2e480f71cfe42cc65f40f79e260f3c17a894d1f1d02c62f285d901ee4c740789593013e172415e802b1fca16240078f871f523e640588f4881ef5fa4c7a82a081631e1c05840f584d6118c3db974b31da533c4c3873c81e7652cb8d8a2681e318641b940ef853e0522064c0db0bf20322075c25f03f9039e31786d1084622dc38d88b32bf103963b383010242076a06cd8f30bea1764b5480d92c49036eb12870f31e617642fa96a50c125aa4b93865729890366b93840a81ab06e40dd945531b5034ec0c95ef023903463c8866c819f015431240cd9436007c6a6407180e2123a063c0cd1cde031c02e8e84819b031c742999118c603342fd8e790a46181c7448783018e3a143028e5f1d0e033c72885cf31c20edc04b40cf818e031474240cd98c6031c74280cd1cf217643068192819b031c7428c6308162ba474485ed0042001c02c9391262206349d840c9801e102a063c0c71d122bf463140c78fe2506474340a38b2e028a060c267091902fe2c487ae817b3e6c00f8fa4816f53b49958317272d02d62e685cf032d02b64bb86208127173c2e8815e8087135c66a402b86e618aa008c0111e31008601585c9018a065c02180930b9e0082049c5c90056010c0498021879e1a0c00380212f49024e01585c9322202b47b9805d1eae010c3818683018a065c2f68007093a0c341f093d513ae14241db83991c2e34e479683ef1d75010e01585c93222031402180930b9264440158043016a65c465440b58b92644401580431ed61bdc02e8f570f0e03140cb8f2d08ba105c2f880b50ce25a4cb2c8a61019a3d9449a8487091613cc494939f0c82191439d8775049e05bc48140b58b9212742e4991100ba00ac0218f571ed61e1c062819709e21424796845d082e1be40568f730be22c34267867111c2238c3d78b97120251c44c58589344a17742b38225076e0cfcb148e6a815b010c01585c932221e3ccd58ca881273dcc3c797e93356024a021c043007600ac06281970b9e0f3c05685fb30fa102c52c868d00a502b6021803b0b9200ac06281970b9e0f3c760830d00fa0f52021c02b018a065c2e783cf0b92189c2fd803b1d82001c03e83d507bd00ae00383e100560f7c005803b265900ae00385c907be0edc1f08387001600ecc8880c500ba65c405f83c30c4a189c2c48519015a4f541d580b506d6104cbad988f005603740bc80bd29d2010ccad94dd0f0a1f8405b949b28c502f62e885cd318e11c435b847506e23baa05ac0b50d6e02f428f85cd0ede631c2a881331c9e01ac78740bf8b9265c401d80770d0602fa010c73532be008205fc5c93222031402e85fb0a0e02d435b80bd0b9a631c7278d8f1e1e086477540bd8d6e3bc47928e571b2a086478e40b58b9617440068f771f3a36e479e82191cfd02b62cf82ad32be016452c85be80b3664415e86192fd2162406280590bb202b47ce8f731e4a53647d340ad80ba03142c4859f0b3a172430c861f057a01642ec80b5016e5fa42c496230f0602b41e781972a6224544058901131a15942b1813908260dac7b585dd01620edc7968895055a10aa056d6230b12001c39a86710d0602f4056833d1de23d0ca6c8f3c817b19c43418351015a405c37b890309a267f205bcf770d6e3d5ca6c8f7c816b016415e8589018a32346548cbf29b2331a02cc2bd00ba02d42ec84d7016a0af430f85c90b3e1624062805d0bb2537417180b71eee3df435b8f571a86148431787730802128402c86d50a8219c410788f70b8e387c46d956b19ae580c1408ec51cea0a1c6b240b78f6e17242c485ed2c461e0c1e78f131f1e352c4a6805905d60804107832b1c4d02d615e86192fd2187c2e4859d0b3e1624062805d1ee63c947c5851f1f4e12843388216815b3e547cf94d91e3902a631580a780760882052c5970815028e3008024813f187c1b940658a3e01e201dd419000e0fb45cd80650a8a025c1db803b018a02a41f08411070e000c6288c55189e311462489b3057a4ffc20085d10cea4e0c9d28b2925f9025e00383de8077028c338840d0ed6001c39a84f114b2657cafb83ed17360194c9c85890016506402e80c5015201dc284861f07c263ac1c3821f012e10a401d8013318e027c51e931127624e4400d826b02a500ee005821f2832029c01d82ef08d60292053c7810f0632c204bcdc71fc6025c03140a3abee2e6c0329939000e506402e83e1070e02a405180a681531a0c47e80530e69029e6128c7b0f760bbcbdb974b1eca3e7c6208f7c814701945cd83ed2bee506405184c905de1dc406280a581b6002460640a3800e0f842cb84290016028c00d85c9018a029c05685e90c4e014c284868d043e657c52c98ea8147031401dc03b08f501965cd83ed000e002cafb941933a21ebcbd2876b0ce20f7c1f09939076e0e1c02e80c50146029415e84b50c4a14242f480a7015202b4199847b12be262c4c394cd100e019435b8a611d2902b6597846b11561e043c1874f1ef657e469f40a989920bbc05680a91b4e2afc66e40ad9b222afc66d40a98ba24ffc0048a1a814f10a4192801307e60bbc00d95f10ba262f445440a5984a331c55f8c7a8147506462a80c500ba002c15e84b50c4a13c428485e90146004c7068e130772))) (q (ReplayFast.packedGroup 6 0x16541f040f38d0603cc0d895c302ea0bbc3438689048a094e280802a848b077c1ae97b301620434012802b0bd206b411d861703f2567c3c18b38847725bc576823a84871b2c058810d0f6e147c29081f9039a565404482432d4a0582121c62f322652b2079d5c302ea06c4177813f0d06046c058810d0f6e24ac3c283bb017e262454181bf0a3e148406dc1f901b6073205fc6f10fc217a420540b1817e046405f811b001e07e405881450f4e05d41218089027e03cc0d7870929a6520c1db8abf0361090e0ba80b1028a1c34c009483076e06c455f813e816309143a987550ed61dec1218175037e04fc0d8825303f202c498e808881630bbc0ef826d0f7602fc08d86cb0c5e1bd405881af0e12280c4958079115222dc4a1846308ba05e40e6959f02c1094e05f8118848b02fc08d88810f8102fe76081cd2fd203140df813f0bd2058430780bf29b107a61358244811302240f48253193a1fc464c80c518fe001c648807707c219c41c393ff192d02260f487b504a632743f88c99004201740628c7f192600ec04486b518ba1e2c2058c910b12147c4a68c9684a701bc1e4825300163262129cc5d04a65214649878b03d2520caa48eb70f4e31bc2f48c95188e1ad41c586911921094e03787050fca32644408252811307a43f88089193109561ae8459172d094ebf4802484a3147c1e7411da5c2348c92e40238c6e145c1d399032b961e541e38023143a606408e40238f2a1dec1d296010b3a008a090c2f70f2a169c090835480f318bc03c424b874a0f6a122c3bb343e519a08cc5970bfe0092078c791075e1ea2037c69307be529c12581170906534c295824518ce5d9c25686ed0bd217e40378c791876046c65e8ccb193232cc078893b18a503c61c5877105de0b02037c4ad01e217e43cd81170a5601bc29584ad01e21e6c3df98191fe606dc57a8b7301fe0462122c24b022e534c241811b057a0914166811b0f6a0cc46998c79187632f46658c9904da27dc23187c92919092e38795c901e214ac007862b0a56003c38794d307be091e3d78457296504665ea8047123101bec0c806f2bfe63e408c83de848b17e43f587ed0eb66682121c3c52b41054e1218ea102a600ec71e4153848a3a940a987f1048e3a84198824502a6142415e996f07aa025a123c247066609147528e9502a61fc4750805d0d6e08642644247848a3a940a982470fe23a82123c7030662054c3da8683011201744eb819710ae3a746f08aa10d6e342428f862f2d620e3cc84424598da181c12197e91d41090e0a98c61096631b205fc671017d09069458a93250508f607f81b68473017405142378bf6092a021d419008508c6a0c910680c75064031400da8320032027d419009d08bea0c8622845b506426b4229a8320b52113d41904f901eea0c807a844350643f1421fa832430a10ed4191c69086ea0c9850842f5064b114215a8322d32109d4192a310846a0c94dc841b5064a2b420ba8323e9a103d4191c890816a0c8e7e8403506473a41fda83236e20fdd4191ad107e6a0c8cb483eb50646d841f3a8322eaa0f8d419174d07bea0c8eac83db506479a41e9a832326a0f2d4191c11077ea0c8c3c83bb506476241dba83237ba0e6d419197d072ea0c8ece838f50647bb41c3a83238da0e0d4191ee506fea0c8ca8837b50646d541b5a83235ca0d9d4191d2506c6a0c8c7a835f506466641a9a832367a0d2d4191f150676a0c8ee4833750647c34199a8323a3a0cad4191f45064ea0c8f48832350646e5418fa8323eba0c6d4191ab9062ea0c8ee0830750647ce4181a8323e620bed4191f5105eea0c8ddc82ef506471d4175a83231520b8d4191c3d05bea0c8e2682db506467c4169a8323bc20b3d4191e41058ea0c8d9482c35064646415fa8323c4a0acd4191cad055ea0c8dfe82a750647514151a832349a0a7d41919c90536a0c8d4a829750646a14147a83234b20a2d4191849050ea0c8d16828350647c7413fa832331a09ed4191b8104eea0c8f16827350647174137a8323b5a09ad4191cd504cea0c8f64826350647b7412fa8323d5a095d4191c2d04a6a0c8d38824b506475d4123a8323cb2050d4191956315c0508cd4809b50640268c5682436064af7411d8602624a08dd41919a102de05b8130822b189415f86268227315c1c78c2682235064258410f8c723302086d41919a9042e00f8e308213308c63c8c5305de5a2207dc17301f5041e0b988c480f3147c3b9807880631e4401840e98df609b41b487b518ce34cc4f089e518a60bd411487890ee20e2caf894f5068627dc45588a902c2094ca2f94cd2b620b2c167864b022203a42ad84392ab1040617794d681fb14842918e0c81eb1bf407a40fb82ae1e5448c40f9985e462207bc21d308e4e92058c6730d65017e02f80a701e1017e02f80a780b2029a02fc0b101f603e4378809f1fca0af407b85e50bb242bc2f185c907be4f541f083b7070e06c40d983ab0732340402f8db11d8a1adc6a18e1f04da117c0738f7c80bf1e0c2f6895d00be4b4cab290ad246103ee04f802b01623f9415e85e50b12176485785e30b9233547b98f251f16663c1d88ee521663a4c3c582f5129a3e9a07cc5e501f20af47d740f981ee027c2f285e3057a3dbc790802b0b123f947c385ed29b23e8a07bc5e50bb20af407c80f71d9d) (q (ReplayFast.packedGroup 6 0x99c368877705da077428f81370c5e083c5398425117a21fc4c388770e9e661ccb0828d065a58ba000c29900ce0f0c1e38013000e0edc1eb801b0f76084c1368001045e087402780a30dea1e1403283890252052c3bb851f01c2286c317806d2d4200640a64065843a08bc37a80a304da083409581710da2147c09c87850f7618bc3b9806d2d4205bc00cc45b031217ecd1e400180ce0f1c00982130786001c1db83d7003665f44548001025605ec051817100f204e2000c3d70002019c1e3801304260a641e18007076e006c00c81350366028c03287830401006616683b707ae0a6403383c3078e004c003801b042665f4455952d000209b400c878508d617a40528065026204a4240813280cb65f44548b9514d2147428f987d038d006e0a781fb099202ec0da80a32e9600040de81f511521ddc0324019831a42e4105401380ce0f0c14c83b7000e020c00987cb0f921f1c821804f0fe256ac489801b2bbd004e1eb8001076e0a6403383c3078e001c15e808312962bd45b982cd0146191c05980ff01de05245ea826314b261f4084806b0f220344567979d01aa00bc0d080fb011628243a88429019a004c2e68ed11b760064740406b80d603ee106810b10ae389470a8d671bda376c2e68267079901ae42b84290f6a03ec3f88b5f00d63b0c6a08daf003239ca035c06b0a460942035c06b17ca35940868e6880d71324721806b066504365ca8be51aca35c207dc313017a0334009998f02220abca8a887711525d2c07d4109857a191c0a4826315ea2dcc07f8bd5014616243da85e90392181430e81b9024e60bc017975b01a2215c08681090e820abc5af8f89022336cc73b8f8505e23dfa086c10d02171fc40858e28821b389470a84f71c0d042608487f1021a11ac7218ec3066608647554109862602f406680130d22663c7688f911ef209347cb408385ba0b7c04140bb89920e240a740b78b2e17f4012408b800e0f5c4a5982f0c8e03bc05b40678532002c011808b00ce044c3f895ce80cf0a64005802301161f243e582bd00ce0f041eb83b7059a0b7416f8275006a033c02a84f10bd20d743d783830ce205e405d8cd3187e1bd439080df040625640878495191d02ee3e587f118ce30ec3c286ff0fc2037c1018987021e1254645408b8532002c01182bd0f6a019c1e083d7076e000404582dd05be033c02a85e90f5e19c405d87f118a6319c61d87710f0a0bb437f87e1131626244c3874f2a2a201c66286d30c822a0429a8ca6817702ec114408b87ae000414c800b00460af43da80670782252c2cb822b0dce043c291808b184e315c6358cab0db61dc4b5885cd33b9022e3f884470f06314c63384b7194d019e0888299076e0b34011806701161fc46118c7918a6042413588ab2a5a42e4662408b984e315c63e826b2e9622aca9690b91991019e14c8023057a04441db82cd05ba0b7c01a805507aa033c278804906ba1ebc2f48671011630fc62b8c7d19a6404c4b586f500cd022e02a87af0ce2022c01187f11876329c63c8cc518a64ffc2358c8b0f06094c11d86e682230a64026822705c2008c3f895ad18f1013e1e183c7009d020e00383c707ae00d402a840b0c0a01240e49817010503be12f80ee821b35c46e681911ace1e1417682bd1b52189c2f486911b6e17ec61d40b98eaa1d7413c835c8133026405c40fb9a3237c476c98030991006e004801b19ed03ce0a58d0d071633c2058c1dd02960e240b84075b486334a039c39901bd01462ec986f30d1010e455836e801764e401d84770732025c01d800b07a9008e03a859d0b3e008c03983e10756008e011862f027d008e0118051036201d42cb81f9037e147c058810d0f06010c1db80f319ae077c0ba8227172903ce028804301620f52011c67100a206c40a28043076e02c409f97b702ea008c1ea4051828a01d42cb81f9037e02c408687830b3a167c02183b70b1257dc49581df0dfe0e6406f81cd045a55943f081611316262406285e328be240408d989712b6518c0d7822508261e44068866f0d121aac0d684ef066d010eafa81b1008624ac1ed838700ea165c0ef81f9221a22a40df8079027d010e03a80b1021a1e541ed83870b2e07e43c180430eaa1d8417b830106062e5c07d8175069e09740ef823f19c611ac33085e90462014404784e4808701d42cb96b93032010c0ba824b1489010e058810d00ea0f6c2cb96b92a6a60ac08f804303f21e0c1c3846b03bd010e2f480432b0208c205fc3b72be901d605f83b700ea025c1ef8247005502fe05f87ae81b7001c39a40bf817e1a2c22b802a817f01d405f892b007657dcb0087af036205d409f94b3157e4c640a240bf8162043403a81af0dee0cc43d797b30ce202fc0fc80db12be262ca66811134bd036e058810d00864fdc11840bf8f5e19c419880b1021a01d40d786f70f0218c43c995c10f5605d40df876b05da036c3f085e912da104c4b3893504f602fa06dc0b1021a1e04318898914d202fe06c81cc80eb1ebcae18175016204343db8683023604fc31780752bee24ac3c282ed01e602fc4c48a83037e29a428f80da81e701d4afb892b016204341df81de80eb06fcae1817503620bbc09f87750d06046c365862f0ce202c408687b703be0884136824301e60584a568401124e402403a88bb070e117c3c181cd03f2) (ReplayFast.packedGroup 6 0x12608781cc806f17bc377403581ca0232019c007097500ae2f48036803317bc28240178032012c00b8f2a8033006401a86050786061c1cc83810afe1aa200cc049009e012c01585a1003200c402880551e9600cc7998e070f060e2c2358d9c80ab00c401a804f0056005c00c86052d2e3dc47aa8e1507361dc45844051802e3ae2027c0350096005c6c08f2a8097012c01a802b00a217bc2318017003234dc1d88eb91b520ef40518f552b521e0ccb098e1130e02d4a43804e80a3005c57e8f70809f0eac0158017302e5b1c7aa404b8096005c6d4404b8056005c0248f55194e17ac57e8f710f06005c57e8f7100620ec470a84791d71012600b8239194d007600e83da805700d4025802b066200641e58048805700ac025c017079d00ae0158035802e329a015c017005639a200ec00507c100061d383e100020f6a00bc019002e17242e685d1006a32f4645807d18f25a9400c80312b36012c75b801d0e1230ec0748cca80970064629838b1966334c03a878308d630ea01ac3b1003217342e48049334e3b3402583c715fa3e6c01a879533ea42ccc8180a30eaa0d743d483871c4a3dd42cf82631b6e1e0c34a811480972bf47cd8ecd00321dbc73e837b0f0a028c0188f751c4a147c1c58101130e65846708f3a80570f1c00985fb0312075cc05818907560aa40284017802e0ec457e8019057a00c4024802b0179012601898c3046e17ec3068189078e00a401699cb004a5f14c5681d4805700c40518019057a00ac3ca99f521660e1c1d5804b006a1d543b082eb04aa0d7405c859f010202accb781b7182e05e43488b850f06350201ad0b3078e1e5401880a30fba58a4b5c825b28aa012408a80352e6a08f2025c0190ede38947668f751a92012c500402b803200ac7128e7d1d9a3dd41c59a30805700643b78521009e1e0c2f6802b1bb6390c177838b0d2100ae2f687830a4200643b795ab04461a441c3802b2bbe0efc2428a990fc205e403498171bf9013e00c8e731d86387417a87850776061200bc0170732037c65e8521022e334c1b480190ede57dc0188c6718a61e14176804f015a088c03495d133b1013e00b95f718ce045c66987850732037c65e8521016e0224ae898e0802f00643b78c790062314c1c582ef009e319c00b8cb301b2046465e8cd3126e14843c2902a809f31e40188c5305de00641c5804f1966007466984eb2829013e00c8597023202dc0128cd3011217d465e8cc50da60bca00bc019346261e400b8cd2809700643c1804b12ea50345978dbe8097083c04d40418f062c42019cc17304a3d2a015c91307160e3467b40198236028c00c401b8c0a075a00cc11b033600640cc83c70056063c3c180330322006c11294b50316220ccf440138bf6004a015c019003a066200dc0190332006c0c7801d879201ba00dc19b003600cc08d401b8032066400d83a70241006e0e1801b032200640cc819b003a062ca5a811a803b1e0c3db897105de26242e981308037066c3c18191003206640be879f02360f1cc8681c3296a062c4b88989032a1f3c28f81308033006408d801b07a2063a00dc0190236061c0cd801b030217b429187b70f16064437f83bf0fc226241bf98d103860bac015401b8032018408d4019803a059c00c818b031e046c0cd81310066006c0c9860d030212140c840338bda17c40c0860d0325007600c818f023600740cd402b9506065200ec78b031661bc0c085ed003a00ac0ca4031a7aa0014c81402b9312062c03c8130803b25c40c8401b877665844c480790329006657e811a802f0edc037401383120762002c00700030014081801300020f5c32f82e9172e005a002c02b00260f5c14c80012b9600142cf859d003200c41e38071003a52cc7ad8b972d0a005c0778b51003500c600095cb07ae167c1e380710b3a1dec3c880f1003a02ac1a380850037006c08a81c90375006e15084f880330f54069879c800b0f0c00282bd004500160098b7307ae000417c8017009200ac17480e315ea2d441ca80ef13c60f041e195b50d3e1f0cae5830b053204541cf82fd0c2e010400c800500361d8c0118031094600cc0258719043e4eb2025c21f276500ce0f38851113a25941b383b304921f2c9b9403180621c6497787cb262500c698487cb25d5006e00095cb0782004c1eb82990786278c17c8b73002e012457a8b51022a0e7c17e8617003200141ca80ef00820ba407195b50d3e0c2c1db82cd14b20c8c33880230fe2006c72c8d971a52030478f401b812603dc0f5824102d6079c428889d00fe464c9b6848926c500663c880310a661f4a002c3c10786319c0098b7307ae000417c801700922bd41ca80ef16a2572c08a829913c600ac1cf8617008206ec0bc85e905d2038cada869f0f860c2c1db80030036322c049811d033e079c4288855113a25443fb8019134e2fe43b180051316261c28e80f7299a521c2d9836712f23e4a00cc5891916024c4f181272b6a0c2c01983f52eea00643768bf91312261c47a948703ee132c260403381ee07ac0498965240246cc9eb803327bd006627483e90031006e1e180228033322c07b81eb012605ac057896504924dca009c2df05ba0004025803500aa091a000c06701060a6403383c3078e004c00383d7076e0b3400d8001031606740a18207024a076c05187b70f0a)))) (q (q (ReplayFast.packedGroup 6 0x1fc4108800f0f0600dc02081ef03b6118cc7083b7008a2a2417682070092018a020c037001e1e0c3f880310016148402698e531c224541de81fb008204f2026c037001e1e0c2d0800504721fc4108803100160794177806912e206a201bc00f0f061fc400583b10062148400287b7009200dc35084630b5207bc0f281470eee0bbc1c48bdb0e9500de024800f0f06168400282390fe208441d88031006e07bc0f2814708f206a201bc00b0fe200c401b87770ee604e201bc00b0092003c3c187f1076200c429086f100be00dcaa7898b130e01b41e383db070e0134031c063028501369f981010d460132036c98727e6262c0058049001e1e0c3f883b10062148437887b700f60db4109836f31fe01b409c407b930e00c40ed8045338e081a02fc3b1076e017c0a1807b00c700c40ed86f10f6e0f6c8598063070e0b341338423026d017e1db83bd029e00c413583db070e1bc43db81fb01ce04f2007c7f1076208e4018800503da07740b88049001e052c36880f5077a07d2022c62f026d002e3f8800a807f07840b5975c8017002cafb812500920014091803f037a04a41de86d1071203d201fc00b007e04aca3a812e807f002c1e387830bda00c41ed8387037a11ac095400b837a002c1d8812480170014091807b026a1e14aa7898b08c61bc43db826d31fe04ca002c7f1006208e430280332dbe1aa400e8387000a06f409a8125025604bc3c285ed08d5001611c86050066102c00e83872dbe004422f86cf00921fc403d86a90de22fec2e5800b03e207740fa820103e6052c002803f0d820b4c0bc805f008901ee05f807a80db26244c586f10f6e0e2450d85af15050136cb9816c80671e541e3804907b618148598087010a020c019804703b202040264035806a01b2062c0353411030e01a80cc802b00d400a401f806a007a060c035169501ee01a807a817b00d410e40bb806a27ea05cc035041502de01a8dde816b00d471040b3806a3b42058c0351c5102be01a8dba815b00d47cb40ab806a3cfa054c0350381029e01a81b2814b00d40d240a3806a0672050c0350319025601a8182811f00d40bb408b806a382a044c0351be101fe01a8d4c809f00d476c4043806a3d1201ec0351b8500be01a8f90805700d4718401b806a3862007c0b101e60e3c1c68de6801b0154027400b8762012400e83a70c0a167c2ce83df0016098c80b807e801718142cf83df01065a5c00586f100220b342ce8387004a003c5cb85a7159e01ec5df80d72c4e2dfc006803d003662b4154802f020a00acc1f808b16b2085404481e10086213422f84612ee50226978917709124bca021c1e1109a213c42395011066010c6a381650afa622a021c0952e0a05fc13599730426010a01ec1ab034600f2006c5cb001a072c0fe89f70409020e12d808300ff13d408a407d80b2189a013c1b7012662b401387650056032c027406f80520502031c3b10991002e000800b005200c403140458c6a18cc83181e3210100d657e80008023000401a8afd00523c540188011006b00040378017008a00d43f8803a80df1fc401a4045806a1fc4018804502a6017401086b7009201dc3ea83b7282a065a036c09d00ee01fc1ea4035800201b401a86e502b101b602d86b70052057c2f6806d02a61e0c01a815902a2058c23c923702ad01b601a95f702b1016e11c8000809b06ac31340358662058c0ac80350096054c136803102ae065c3bb821b027618bc036802302bd012e1cc801c806b056404e805d0092007435b8151006a05a403f8000806b0e1c1cc81e902a500b68f291c3067647ba014c5fb0025008e00985fb0001004e00985d90af1004e009802503a600a4ce597c532fe0002009d9cb009600942ec82370c4a00a401681732f8a055401a986d0312004c2e1834b0d8a07fc0268031004501360db81b9054e032a025c5d903a600b4c158624804b17dccae8055004a167ccae93f70ea61d6c040808f310e18342399a032a6a09dc4f9931d07be08cc1ea404582a60bbc5ad402b808a06da011d45503a9002e25980018096000498e806f07920acc015800b0192045c02487a7044e022401186cd0f5e19c40268799189a30d465c94a91839013600081170092089c0058c311892328ca548c188097002c440800080930eac00e400180461ed400587f1000231ac025804901b232dc3c58cab0a3e00c42ec8c5700fa31f40268cc91f7a22a4cd2404b8062002c01187f100b5000600580230fe2012c0008c568097008c00587f100963304185805a8097008c00587f12bee31f40188c57009a007461f83ab014664040bc804b2b3e0282051c02300161fc400e83ab184e30fcafb803118ae0134455952d09023322025c02300161fc400e83ab184e30fcafb803118ae013452c86712952332200bc04b002d00063878000800f001c00b400b8016005a024c70f0091027e5cd8016804b1c3c012409d814e005a010c021002d026e054801680b3016400b403b8076005a04bc0db002d024e062801680bb017400b408d8a8e005a045c70f013d021e3878086810b1c3c5b940838e1e0a4a03fd971002d01e604e801680ef025c00b407580ee005a029c053002d01c6061801680d71a0c00b40678e4e005a032c723002d0186346801680ab142400b40518a32005a027c735002d012e00383c307b9) (q (ReplayFast.packedGroup 5 0x5740108059034e15b4024856903ce3f84429888500660b64004915101f20ae412c919280130014010800700061ebc02c801d061601d4006809700a2009c0d3856d00ee68dc0d1815d03ce214c44280490ad2071401982d9005e21544a8884d104a0bb4141800923ba09640164009aec6001404980110dba0174001801d07320e1c03a801300ee0edc01087f90fee1dc43e68009003225d47548ebe80670014003856d03ce21544a8939123d2466491792750fee0b5c2f8977c805f00140f3884f2a0253e48f490f92331009e00280490b3e01640388001005e5154013402fb1b6037401c81b6804718040004003800a001c011830b00ba0084049807100760184035809d00ee0124b2c80032d2a2ef4017805100ca019c02980790e2a033c0008005000e15b40ad81d10392073c1589923193e13ec0f394ff2d262134475882523fa4e1cbe79368805f0014010809d000e0c2c0249695177a01ac001802300ba5964030803b00e2024c04d80572d261e943d18279020e038c0968ff709220a942e094fe8057024c0084023800a0154000808d0c0a01f200fc005000e451200ac0050125003e0248031000a003c05c801f012a023c0508023002a1eec03980a28047147c0544015800a001c00580a70f161dd4176862f2a2a22a41ef801d076e0e64ba580a2801f0174052400b80760016018800b000a003c0118094801f001400f800b000a02e2005c031000a00ac00a800f005600c4002801f0b9a1b3400e83990015003e01580310b42012400280c3005600c400295f7003e013c01585cd0ede1b340188049000a57dc05e87cd12ea25f4a9682bd0b4209ac000803321660b34147802f006e4204048800e806f000401980bb005617343b786cd0062012400295f7017a1f344be8331057a1ed40f080ed109e54047f090f111160262017c26b0d9a00c402480052bee02f401585cd0ede1f344be952d12ea000485982cd051600cc15e824f041243c4048808a8057008c024800500fe02bc13382d30056000401883b1017a02c406088ab2a5a42e4017402b800a000401480c50f2a01241e390b301d601fc05782d3016257dc0598331005e00ac339867b041e288c3388719015a00fc20687af256e13b40238235092d00ae0248005015e01fc05980b1126200ba007c0ab003e010a005c02b018e013c4ea803c800b000411c80290fe200140198211001d001611c800500521fc40e38783079e00c40b78217001608141dd81fd003a0e1c5ca862f00dd003e11c80050052071c3c1803102de002c02481fd08f20532005c7f10096001401181ca800b00040058521000a168401882390762) (ReplayFast.packedGroup 3 0x65844c38001290e00a40b7802133750026002809c800f000c313802302e20024003800d870e0072004c003002a004436e804902d9001e00280030bd2003c0fd86ff00121edc3c18001002e076c13683bd000e25c2004c003002a004422e845f03ca00940b74007b1da261a001c001000a027c000800500061ebc03b830b00ea001c006809700a2009cd1b801d034605740108059034e15b400c81e70026213493d9239234e20ec004970e8033001400187af00ee0c2c03a8007001a025c0288027038a68dc00e81a30092016401088610921004e00280030f5e01dc1858075000e003404b8051004e0714d1b801d0346))) (q (ReplayFast.packedGroup 2 0x54008400f800a00ac002801d0732003c01d8034801f00c40018e03000600140038009006200741cc8de3009233b43b785d1149600ec6ea4009801200c4001801a801300c40018007000a0174010803b00ee02d405b83b7003a0e1c1cc98790111001e0188003000a003c004800700aa079400f805b02e2) (q (ReplayFast.packedGroup 1 0x3c008800d000a007cc7082f30f0a375a009c007001200340028003009600c4005805b1c3637641e79a311bd1001600280208023004436c80068023) (ReplayFast.packedGroup 0 0x401480130062016c00180fd000600c40058009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38136 : (runProg 6 (evenMask 217) (s38136,get4 s38136 0) p38136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h92 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z6092,(R u1 Z4 1)⟩,⟨Z864,Z4136,Z7032,Z864⟩,⟨Z1729,Z4719,Z1729,Z1729⟩,⟨(R u112 Z2434 112),Z5362,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u68 Z167 68),Z3539,(R Z6333 u80 80),(R u68 Z167 68)⟩,⟨Z1082,Z4266,Z7259,Z1082⟩,⟨Z1929,(R (R Z4992 u15 15) u106 106),Z1929,Z1929⟩,⟨(R Z2691 u60 60),Z5487,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z373 68),Z3719,Z6538,(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),Z4408,(R Z7468 u80 80),(R u121 Z1276 121)⟩,⟨(R u112 Z2058 112),(R Z5096 u114 114),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2822 53),(R Z5671 u106 106),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3879,Z6793,(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,(R Z4576 u106 106),Z7661,Z1497⟩,⟨Z2238,(R Z5230 u87 87),Z2238,Z2238⟩,⟨(R u57 Z3010 57),Z5807,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,Z6162,(R u65 Z25 65)⟩,⟨(R Z915 u114 114),Z4172,(R Z7084 u92 92),(R Z915 u114 114)⟩,⟨Z1791,(R Z4916 u15 15),Z1791,Z1791⟩,⟨(R (R u112 Z2501 112) u128 128),Z5389,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3586,Z6386,(R u65 Z206 65)⟩,⟨Z1115,Z4305,(R Z7349 u92 92),Z1115⟩,⟨Z1954,(R (R Z5013 u15 15) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z5528,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3753,Z6578,(R u65 Z430 65)⟩,⟨Z1322,Z4482,Z7498,Z1322⟩,⟨(R u57 Z2089 57),Z5130,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,Z5703,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z683 78),(R Z3950 u114 114),(R Z6831 u92 92),(R u78 Z683 78)⟩,⟨(R u78 Z1534 78),Z4605,(R Z7706 u92 92),(R u78 Z1534 78)⟩,⟨Z2295,(R Z5267 u87 87),Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z5856 u114 114),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3427,Z6206,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),(R Z4206 u87 87),Z7141,(R Z969 u87 87)⟩,⟨(R u4 Z1836 4),(R Z4937 u15 15),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,Z5426,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z263 78),Z3633,Z6440,(R u78 Z263 78)⟩,⟨Z1146,Z4334,(R Z7417 u80 80),Z1146⟩,⟨Z1981,(R Z5035 u15 15),Z1981,Z1981⟩,⟨(R u117 Z2749 117),Z5554,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3795,Z6689,(R Z518 u15 15)⟩,⟨Z1359,(R Z4516 u106 106),(R Z7567 u92 92),Z1359⟩,⟨Z2157,Z5161,Z2157,Z2157⟩,⟨(R u57 Z2921 57),(R Z5738 u114 114),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z743,(R Z4076 u15 15),Z6911,Z743⟩,⟨(R u96 Z1580 96),Z4636,Z7776,(R u96 Z1580 96)⟩,⟨Z2344,(R (R Z5301 u87 87) u114 114),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),Z5982,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3491,Z6270,(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),(R Z4234 u87 87),Z7202,(R u68 Z1012 68)⟩,⟨(R u53 Z1881 53),(R Z4958 u15 15),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2646,Z5462,Z2646,Z2646⟩⟩,⟨⟨(R Z333 u87 87),Z3683,(R Z6496 u92 92),(R Z333 u87 87)⟩,⟨(R u96 Z1223 96),Z4374,(R (R Z7440 u80 80) u92 92),(R u96 Z1223 96)⟩,⟨Z2014,(R (R Z5067 u87 87) u114 114),Z2014,Z2014⟩,⟨(R u117 Z2782 117),Z5582,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3835,Z6746,(R u4 Z554 4)⟩,⟨(R (R Z1416 u32 32) u60 60),Z4550,Z7606,(R (R Z1416 u32 32) u60 60)⟩,⟨Z2209,(R (R Z5198 u87 87) u106 106),Z2209,Z2209⟩,⟨(R u121 Z2941 121),(R Z5766 u106 106),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4105 u15 15),Z6962,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R Z4690 u114 114),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,⟨(R u112 Z2388 112),Z5328,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3237,Z6046,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3335,Z6114,(R u1 Z10 1)⟩,⟨Z875,(R Z4149 u106 106),(R Z7068 u80 80),Z875⟩,⟨Z1738,Z4731,Z1738,Z1738⟩,⟨Z2438,Z5371,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z171 68),Z3563,Z6350,(R u68 Z171 68)⟩,⟨Z1097,(R Z4274 u106 106),Z7276,Z1097⟩,⟨Z1937,(R Z4997 u15 15),Z1937,Z1937⟩,⟨(R u124 Z2701 124),(R Z5498 u114 114),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3727,Z6545,(R u1 Z392 1)⟩,⟨Z1282,Z4417,(R Z7475 u80 80),Z1282⟩,⟨(R u112 Z2064 112),Z5103,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2843 117),Z5678,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3883,Z6802,(R u78 Z629 78)⟩,⟨Z1505,(R Z4585 u106 106),Z7671,Z1505⟩,⟨Z2242,(R Z5247 u87 87),Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z5813,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z6182,(R u65 Z29 65)⟩,⟨Z935,Z4182,Z7098,Z935⟩,⟨Z1813,(R (R Z4921 u15 15) u87 87),Z1813,Z1813⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z5396,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3593,(R Z6406 u92 92),(R u65 Z213 65)⟩,⟨Z1120,Z4310,Z7377,Z1120⟩,⟨Z1963,(R (R Z5019 u15 15) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z5537,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z450,Z3776,Z6602,Z450⟩,⟨(R Z1337 u92 92),Z4493,(R Z7513 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2121 121),Z5137,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,(R Z5712 u106 106),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z687 78),Z3970,Z6852,(R u78 Z687 78)⟩,⟨(R u96 Z1539 96),Z4614,(R Z7712 u92 92),(R u96 Z1539 96)⟩,⟨Z2304,(R (R Z5273 u87 87) u106 106),Z2304,Z2304⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z5864,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3445,Z6222,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4213 u87 87) u106 106),Z7156,(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,Z5443,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z274 78),Z3641,Z6462,(R u78 Z274 78)⟩,⟨Z1153,(R Z4345 u114 114),(R (R Z7423 u80 80) u92 92),Z1153⟩,⟨Z1986,(R (R Z5046 u15 15) u114 114),Z1986,Z1986⟩,⟨Z2753,(R Z5560 u114 114),Z2753,Z2753⟩⟩,⟨⟨Z531,Z3801,(R Z6716 u80 80),Z531⟩,⟨Z1381,Z4524,Z7575,Z1381⟩,⟨Z2161,Z5168,Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z5748,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z747,(R (R Z4082 u15 15) u106 106),(R Z6934 u80 80),Z747⟩,⟨(R u96 Z1586 96),Z4646,Z7799,(R u96 Z1586 96)⟩,⟨Z2348,(R Z5306 u87 87),Z2348,Z2348⟩,⟨(R u64 Z3173 64),Z5998,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,Z6286,(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R Z4238 u87 87),(R Z7216 u92 92),(R u53 Z1030 53)⟩,⟨(R u117 Z1900 117),(R Z4964 u15 15),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2661,(R Z5469 u106 106),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z340 4),Z3690,(R Z6506 u92 92),(R u4 Z340 4)⟩,⟨(R Z1231 u87 87),(R Z4381 u106 106),(R Z7446 u80 80),(R Z1231 u87 87)⟩,⟨Z2026,Z5073,Z2026,Z2026⟩,⟨(R u117 Z2789 117),Z5654,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3841,Z6759,(R u4 Z561 4)⟩,⟨Z1447,(R Z4556 u106 106),Z7614,Z1447⟩,⟨Z2216,(R Z5206 u87 87),Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R Z5779 u106 106),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z811,(R Z4113 u15 15),Z6978,Z811⟩,⟨(R u65 Z1692 65),Z4696,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5332,Z2401,Z2401⟩,⟨(R Z3259 u128 128),(R Z6058 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,Z6129,(R u1 Z15 1)⟩,⟨Z885,Z4156,(R Z7072 u80 80),Z885⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z4906 u15 15),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2444,(R (R Z5376 u106 106) u114 114),Z2444,Z2444⟩⟩,⟨⟨Z175,Z3570,(R Z6358 u92 92),Z175⟩,⟨Z1101,(R Z4289 u114 114),(R Z7295 u80 80),Z1101⟩,⟨Z1943,(R (R Z5002 u15 15) u106 106),Z1943,Z1943⟩,⟨(R u53 Z2722 53),Z5505,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3733,Z6553,(R u1 Z402 1)⟩,⟨Z1299,Z4470,(R Z7483 u80 80),Z1299⟩,⟨(R u112 Z2070 112),(R Z5109 u114 114),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,Z5683,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z634 78),Z3888,Z6813,(R u78 Z634 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z4589,Z7682,(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z5252 u87 87) u114 114),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z5827 u114 114),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R Z6190 u92 92),(R u65 Z33 65)⟩,⟨Z942,Z4187,Z7115,Z942⟩,⟨Z1818,(R (R (R Z4927 u15 15) u87 87) u106 106),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5407 u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3599,Z6414,Z225⟩,⟨Z1126,Z4316,(R Z7399 u80 80),Z1126⟩,⟨Z1969,(R Z5024 u15 15),Z1969,Z1969⟩,⟨(R u117 Z2740 117),(R Z5542 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3783,Z6618,(R Z466 u14 14)⟩,⟨Z1341,Z4505,Z7527,Z1341⟩,⟨(R u121 Z2128 121),(R Z5149 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),(R Z5719 u114 114),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4058 u15 15),Z6872,(R u78 Z697 78)⟩,⟨(R u78 Z1543 78),Z4620,(R Z7727 u92 92),(R u78 Z1543 78)⟩,⟨Z2316,(R Z5283 u87 87),Z2316,Z2316⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z5914,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,Z6238,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z4220 u87 87),Z7184,(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z4947 u15 15),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2621,(R Z5448 u114 114),Z2621,Z2621⟩⟩,⟨⟨(R Z303 u15 15),Z3647,Z6470,(R Z303 u15 15)⟩,⟨Z1185,Z4353,(R Z7430 u80 80),Z1185⟩,⟨Z2001,(R Z5052 u15 15),Z2001,Z2001⟩,⟨(R u53 Z2757 53),Z5565,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z540,Z3808,Z6727,Z540⟩,⟨(R Z1389 u92 92),Z4533,(R Z7584 u92 92),(R Z1389 u92 92)⟩,⟨Z2194,(R Z5181 u114 114),Z2194,Z2194⟩,⟨(R u121 Z2932 121),(R (R Z5755 u106 106) u114 114),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z751,(R Z4088 u15 15),(R Z6941 u80 80),Z751⟩,⟨Z1595,(R Z4676 u114 114),Z7806,Z1595⟩,⟨Z2365,Z5313,Z2365,Z2365⟩,⟨(R Z3206 u128 128),Z6010,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3506,(R (R Z6306 u80 80) u92 92),(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),(R Z4248 u87 87),(R Z7227 u92 92),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),(R (R Z4969 u15 15) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,Z5476,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3707,(R Z6517 u92 92),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),Z4388,(R Z7453 u80 80),(R u57 Z1244 57)⟩,⟨Z2030,Z5079,Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z5661,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3866,(R Z6781 u80 80),(R u68 Z574 68)⟩,⟨Z1470,(R (R Z4565 u106 106) u114 114),Z7627,Z1470⟩,⟨Z2224,(R Z5218 u87 87),Z2224,Z2224⟩,⟨(R u57 Z2953 57),(R Z5785 u106 106),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4120 u15 15),Z6995,(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z4705,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z5339,Z2418,Z2418⟩,⟨(R u64 Z3266 64),Z6064,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z6142,(R u65 Z21 65)⟩,⟨Z901,(R Z4166 u114 114),(R Z7078 u80 80),Z901⟩,⟨Z1787,(R (R Z4911 u15 15) u106 106),Z1787,Z1787⟩,⟨(R u112 Z2481 112),(R Z5381 u106 106),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3581,Z6370,(R u1 Z182 1)⟩,⟨Z1105,Z4294,(R Z7332 u92 92),Z1105⟩,⟨Z1948,(R Z5008 u15 15),Z1948,Z1948⟩,⟨(R u53 Z2726 53),Z5523,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3739,Z6561,(R u65 Z422 65)⟩,⟨Z1308,(R Z4476 u106 106),Z7492,Z1308⟩,⟨(R u112 Z2076 112),Z5114,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u64 Z2876 64),(R Z5697 u114 114),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z639,Z3911,Z6825,Z639⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z4600 u114 114),(R Z7694 u92 92),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u124 Z2276 124),(R (R Z5258 u87 87) u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3037 121),Z5833,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3420,Z6196,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),(R Z4194 u87 87),(R Z7124 u92 92),(R Z964 u87 87)⟩,⟨(R u4 Z1828 4),(R (R Z4932 u15 15) u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5414,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3625,Z6424,(R Z250 u14 14)⟩,⟨Z1135,Z4328,(R Z7407 u80 80),Z1135⟩,⟨Z1974,(R (R Z5030 u15 15) u114 114),Z1974,Z1974⟩,⟨(R u117 Z2744 117),(R Z5547 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z3789,Z6642,Z493⟩,⟨Z1348,Z4510,Z7540,Z1348⟩,⟨Z2147,(R Z5155 u106 106),Z2147,Z2147⟩,⟨(R u57 Z2916 57),Z5727,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4064 u15 15),Z6895,(R (R u78 Z701 78) u80 80)⟩,⟨Z1564,Z4629,Z7756,Z1564⟩,⟨Z2321,(R Z5290 u87 87),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),Z5966,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3477,Z6254,(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R (R Z4229 u87 87) u114 114),(R Z7196 u80 80),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z4952 u15 15),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,Z5453,Z2635,Z2635⟩⟩,⟨⟨(R Z328 u87 87),Z3674,Z6482,(R Z328 u87 87)⟩,⟨(R Z1207 u32 32),Z4362,(R (R Z7436 u80 80) u92 92),(R Z1207 u32 32)⟩,⟨Z2008,(R Z5059 u87 87),Z2008,Z2008⟩,⟨(R u53 Z2761 53),(R Z5576 u114 114),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z545,Z3827,Z6736,Z545⟩,⟨Z1393,Z4545,Z7595,Z1393⟩,⟨Z2202,Z5188,Z2202,Z2202⟩,⟨(R u121 Z2936 121),(R Z5760 u106 106),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4100 u15 15) u114 114),Z6946,(R Z755 u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z4685 u114 114),Z7821,(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5319,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3211,Z6030,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3531,(R Z6318 u80 80),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4254,(R Z7242 u92 92),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z4975 u15 15),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,(R Z5482 u114 114),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z361 68),Z3713,(R Z6526 u92 92),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z4400 u114 114),(R Z7461 u80 80),(R u121 Z1268 121)⟩,⟨Z2046,Z5086,Z2046,Z2046⟩,⟨(R u53 Z2818 53),(R (R Z5666 u106 106) u114 114),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z599,Z3875,(R Z6785 u80 80),Z599⟩,⟨Z1476,(R Z4570 u106 106),(R Z7640 u92 92),Z1476⟩,⟨Z2233,(R Z5224 u87 87),Z2233,Z2233⟩,⟨(R u124 (R u121 Z2973 121) 124),Z5795,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4128,Z7010,(R u65 Z845 65)⟩,⟨Z1720,Z4713,Z1720,Z1720⟩,⟨(R u112 Z2430 112),Z5355,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64),Z6076,(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,Z6094,(R u1 Z7 1)⟩,⟨Z869,Z4142,(R Z7038 u80 80),Z869⟩,⟨Z1734,Z4720,Z1734,Z1734⟩,⟨(R u112 Z2435 112),(R Z5363 u106 106),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3540,(R Z6334 u80 80),(R u68 Z168 68)⟩,⟨Z1088,Z4270,Z7268,Z1088⟩,⟨Z1931,(R Z4993 u15 15),Z1931,Z1931⟩,⟨(R u124 Z2697 124),(R Z5494 u114 114),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3721,Z6541,(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),Z4413,(R Z7470 u80 80),(R u121 Z1277 121)⟩,⟨Z2059,Z5097,Z2059,Z2059⟩,⟨(R u117 Z2833 117),Z5672,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3880,Z6796,(R u78 Z626 78)⟩,⟨Z1498,(R Z4581 u106 106),Z7663,Z1498⟩,⟨Z2239,(R Z5231 u87 87),Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z5809,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,Z6170,(R u65 Z26 65)⟩,⟨(R Z916 u114 114),Z4174,Z7087,(R Z916 u114 114)⟩,⟨Z1802,(R Z4917 u15 15),Z1802,Z1802⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z5391 u114 114),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3587,Z6390,(R u65 Z207 65)⟩,⟨Z1116,Z4306,Z7356,Z1116⟩,⟨Z1957,(R (R (R Z5015 u15 15) u106 106) u114 114),Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z5530,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3756,Z6588,(R u65 Z431 65)⟩,⟨Z1331,Z4484,Z7506,Z1331⟩,⟨(R u57 Z2095 57),(R Z5132 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2891,Z5704,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z684 78),Z3954,(R Z6833 u92 92),(R u78 Z684 78)⟩,⟨(R u78 Z1536 78),Z4606,(R Z7707 u92 92),(R u78 Z1536 78)⟩,⟨Z2296,(R (R Z5268 u87 87) u106 106),Z2296,Z2296⟩,⟨(R u124 Z3086 124),(R Z5858 u114 114),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3428,Z6208,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4208 u87 87),Z7146,Z970⟩,⟨(R u4 Z1837 4),(R Z4938 u15 15),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,Z5427,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z268 78),Z3635,Z6442,(R u78 Z268 78)⟩,⟨Z1147,Z4336,(R Z7418 u80 80),Z1147⟩,⟨Z1982,(R (R Z5042 u15 15) u114 114),Z1982,Z1982⟩,⟨(R u117 Z2750 117),Z5555,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z525,Z3797,Z6690,Z525⟩,⟨Z1363,Z4517,Z7571,Z1363⟩,⟨Z2158,Z5163,Z2158,Z2158⟩,⟨(R u57 Z2922 57),(R Z5741 u114 114),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z744,(R Z4077 u15 15),Z6913,Z744⟩,⟨(R u96 Z1582 96),Z4641,Z7780,(R u96 Z1582 96)⟩,⟨Z2345,(R (R Z5302 u87 87) u114 114),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),Z5989,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3493,Z6277,(R u4 Z150 4)⟩,⟨(R u68 Z1015 68),(R Z4235 u87 87),(R Z7204 u92 92),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R (R Z4960 u15 15) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2648,Z5463,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3684,(R Z6498 u92 92),Z334⟩,⟨Z1224,Z4376,(R (R Z7441 u80 80) u92 92),Z1224⟩,⟨Z2021,(R Z5069 u87 87),Z2021,Z2021⟩,⟨(R u117 Z2783 117),Z5583,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3837,(R Z6749 u80 80),(R u4 Z555 4)⟩,⟨(R Z1418 u60 60),Z4551,Z7608,(R Z1418 u60 60)⟩,⟨Z2210,(R Z5200 u87 87),Z2210,Z2210⟩,⟨(R u121 Z2942 121),(R Z5767 u106 106),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4106 u15 15),Z6965,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u1 Z1663 1),(R Z4692 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5329,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3256,Z6050,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,Z6118,(R u1 Z12 1)⟩,⟨Z877,(R Z4150 u106 106),(R Z7069 u80 80),Z877⟩,⟨(R Z1760 u106 106),Z4732,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2440,Z5372,Z2440,Z2440⟩⟩,⟨⟨(R u68 Z172 68),Z3564,Z6351,(R u68 Z172 68)⟩,⟨Z1098,Z4280,Z7279,Z1098⟩,⟨Z1938,(R Z4998 u15 15),Z1938,Z1938⟩,⟨(R u124 Z2709 124),Z5501,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3729,Z6546,(R u1 Z396 1)⟩,⟨Z1288,Z4418,(R Z7476 u80 80),Z1288⟩,⟨(R u112 Z2065 112),(R Z5105 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2844 117),Z5679,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3884,Z6808,(R u78 Z631 78)⟩,⟨Z1507,(R Z4586 u106 106),Z7674,Z1507⟩,⟨Z2244,(R (R Z5248 u87 87) u106 106),Z2244,Z2244⟩,⟨(R u57 Z3015 57),Z5816,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,Z6184,(R u65 Z30 65)⟩,⟨Z938,Z4184,Z7099,Z938⟩,⟨Z1814,(R (R Z4923 u15 15) u87 87),Z1814,Z1814⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z5403 u114 114),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3594,Z6409,(R u65 Z214 65)⟩,⟨Z1123,Z4311,Z7384,Z1123⟩,⟨Z1965,(R (R Z5020 u15 15) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z5538,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z456,Z3778,Z6606,Z456⟩,⟨(R Z1338 u92 92),Z4494,(R Z7518 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2123 121),(R Z5138 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,(R Z5713 u106 106),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z688 78),(R Z4050 u15 15),Z6853,(R u78 Z688 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z4615,(R Z7716 u92 92),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2308,(R (R Z5275 u87 87) u106 106),Z2308,Z2308⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z5865,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3446,Z6224,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4214 u87 87) u106 106),Z7159,(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z4943 u15 15),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R Z5444 u106 106),Z2613,Z2613⟩⟩,⟨⟨Z277,Z3642,Z6466,Z277⟩,⟨Z1155,(R Z4346 u114 114),(R Z7426 u80 80),Z1155⟩,⟨Z1990,(R Z5047 u15 15),Z1990,Z1990⟩,⟨(R u53 Z2754 53),Z5561,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z532,Z3803,Z6722,Z532⟩,⟨Z1384,(R Z4529 u114 114),Z7576,Z1384⟩,⟨Z2162,Z5170,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z5749,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z748,(R (R Z4084 u15 15) u106 106),(R (R Z6935 u80 80) u92 92),Z748⟩,⟨(R u96 Z1589 96),Z4648,Z7800,(R u96 Z1589 96)⟩,⟨Z2353,(R Z5308 u87 87),Z2353,Z2353⟩,⟨(R u64 Z3174 64),Z6000,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,(R Z6294 u80 80),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4240 u87 87),Z7219,(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z4965 u15 15),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2662,(R Z5471 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R Z6508 u92 92),(R u4 Z341 4)⟩,⟨Z1235,(R Z4382 u106 106),(R Z7447 u80 80),Z1235⟩,⟨Z2027,Z5076,Z2027,Z2027⟩,⟨(R Z2805 u114 114),Z5655,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u4 Z563 4),Z3854,Z6760,(R u4 Z563 4)⟩,⟨Z1450,(R Z4557 u106 106),Z7615,Z1450⟩,⟨Z2219,(R Z5207 u87 87),Z2219,Z2219⟩,⟨Z2946,(R Z5781 u106 106),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z814 1),(R Z4114 u15 15),Z6980,(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z4701,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2412,Z5335,Z2412,Z2412⟩,⟨(R Z3260 u128 128),(R Z6060 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,Z6130,(R u1 Z16 1)⟩,⟨Z887,Z4158,(R Z7074 u80 80),Z887⟩,⟨Z1765,(R Z4907 u15 15),Z1765,Z1765⟩,⟨Z2446,(R Z5377 u106 106),Z2446,Z2446⟩⟩,⟨⟨(R u1 Z176 1),Z3574,Z6361,(R u1 Z176 1)⟩,⟨Z1102,(R Z4290 u114 114),(R Z7301 u80 80),Z1102⟩,⟨Z1945,(R Z5003 u15 15),Z1945,Z1945⟩,⟨(R u53 Z2723 53),Z5508,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3735,Z6556,(R u65 Z415 65)⟩,⟨Z1300,Z4472,(R Z7484 u80 80),Z1300⟩,⟨(R u112 Z2071 112),Z5110,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u64 Z2868 64),Z5685,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z635 78),Z3890,Z6814,(R u78 Z635 78)⟩,⟨(R (R Z1523 u14 14) u32 32),Z4592,Z7683,(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5254 u87 87),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z5828,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R Z6192 u92 92),(R u65 Z34 65)⟩,⟨Z945,Z4188,Z7116,Z945⟩,⟨(R u4 Z1822 4),(R (R Z4928 u15 15) u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5410,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3613,Z6416,Z228⟩,⟨Z1127,Z4322,(R (R Z7400 u80 80) u92 92),Z1127⟩,⟨Z1971,(R Z5025 u15 15),Z1971,Z1971⟩,⟨(R u117 Z2741 117),(R Z5543 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3784,Z6622,(R u78 Z472 78)⟩,⟨Z1343,Z4506,Z7528,Z1343⟩,⟨(R Z2131 u106 106),(R (R Z5151 u106 106) u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2909 u128 128),Z5721,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4059 u15 15),Z6879,(R u78 Z698 78)⟩,⟨(R u78 Z1545 78),(R Z4625 u114 114),(R Z7728 u92 92),(R u78 Z1545 78)⟩,⟨Z2318,(R Z5284 u87 87),Z2318,Z2318⟩,⟨Z3105,Z5954,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3472,Z6242,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z4221 u87 87),(R Z7190 u80 80),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z4948 u15 15),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2622,Z5449,Z2622,Z2622⟩⟩,⟨⟨(R Z306 u15 15),Z3649,Z6471,(R Z306 u15 15)⟩,⟨Z1186,Z4354,(R Z7431 u80 80),Z1186⟩,⟨Z2003,(R Z5053 u15 15),Z2003,Z2003⟩,⟨(R u53 Z2758 53),(R Z5572 u114 114),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z541,Z3809,Z6728,Z541⟩,⟨(R Z1390 u92 92),Z4536,(R Z7586 u92 92),(R Z1390 u92 92)⟩,⟨Z2195,(R Z5182 u114 114),Z2195,Z2195⟩,⟨(R u121 Z2933 121),(R Z5756 u106 106),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4092 u15 15),(R Z6942 u80 80),(R Z752 u80 80)⟩,⟨Z1598,(R Z4677 u114 114),Z7808,Z1598⟩,⟨(R (R Z2374 u14 14) u48 48),Z5315,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R Z3207 u128 128),Z6014,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3527,(R Z6309 u80 80),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4250 u87 87),Z7232,(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R Z4971 u15 15),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2667,Z5477,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z351 4),Z3708,(R Z6518 u92 92),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),Z4392,(R Z7455 u80 80),(R u57 Z1245 57)⟩,⟨Z2031,Z5080,Z2031,Z2031⟩,⟨(R u53 Z2809 53),Z5662,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,(R (R Z6782 u80 80) u92 92),(R u68 Z581 68)⟩,⟨Z1471,(R (R Z4566 u106 106) u114 114),Z7628,Z1471⟩,⟨Z2225,(R Z5220 u87 87),Z2225,Z2225⟩,⟨(R u57 Z2954 57),(R Z5788 u106 106),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z833,(R Z4122 u87 87),Z7001,Z833⟩,⟨Z1706,Z4706,Z1706,Z1706⟩,⟨(R (R Z2426 u15 15) u48 48),Z5352,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R u64 (R (R Z3285 u48 48) u60 60) 64),Z6069,(R u64 (R (R Z3285 u48 48) u60 60) 64),(R u64 (R (R Z3285 u48 48) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z6146,(R u65 Z22 65)⟩,⟨Z911,(R Z4168 u114 114),(R Z7080 u80 80),Z911⟩,⟨Z1788,(R Z4912 u15 15),Z1788,Z1788⟩,⟨(R u112 Z2482 112),Z5382,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3582,Z6372,(R u1 Z186 1)⟩,⟨Z1107,Z4296,Z7337,Z1107⟩,⟨Z1949,(R Z5010 u15 15),Z1949,Z1949⟩,⟨(R u53 Z2727 53),Z5524,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3741,Z6562,(R u65 Z424 65)⟩,⟨Z1310,Z4478,Z7493,Z1310⟩,⟨Z2079,Z5127,Z2079,Z2079⟩,⟨(R u64 Z2877 64),Z5698,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z640,Z3915,Z6827,Z640⟩,⟨(R u96 Z1530 96),Z4601,(R Z7699 u92 92),(R u96 Z1530 96)⟩,⟨(R u124 Z2278 124),(R Z5263 u87 87),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3038 121),Z5834,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3422,Z6198,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),(R Z4196 u87 87),(R Z7126 u92 92),(R Z966 u87 87)⟩,⟨(R u4 Z1831 4),(R (R Z4933 u15 15) u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5417,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z251,Z3627,Z6426,Z251⟩,⟨Z1137,(R Z4329 u106 106),(R Z7411 u80 80),Z1137⟩,⟨Z1975,(R Z5031 u15 15),Z1975,Z1975⟩,⟨(R u117 Z2745 117),(R Z5549 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3792,Z6646,(R Z514 u15 15)⟩,⟨Z1349,Z4511,Z7542,Z1349⟩,⟨Z2149,(R Z5156 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2917 57),Z5728,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4068 u15 15),(R Z6902 u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1566,Z4632,Z7757,Z1566⟩,⟨Z2334,(R Z5291 u87 87),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z5970 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3483,Z6258,(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R (R Z4230 u87 87) u114 114),(R Z7197 u80 80),(R u68 Z1002 68)⟩,⟨Z1871,(R Z4954 u15 15),Z1871,Z1871⟩,⟨Z2636,(R Z5454 u106 106),Z2636,Z2636⟩⟩,⟨⟨Z329,Z3675,Z6484,Z329⟩,⟨(R Z1208 u32 32),Z4364,(R (R Z7437 u80 80) u92 92),(R Z1208 u32 32)⟩,⟨Z2009,(R Z5061 u87 87),Z2009,Z2009⟩,⟨(R u53 Z2762 53),Z5577,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z546,Z3829,Z6740,Z546⟩,⟨Z1396,Z4546,Z7597,Z1396⟩,⟨Z2204,Z5189,Z2204,Z2204⟩,⟨(R u121 Z2937 121),(R (R Z5762 u106 106) u114 114),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4101 u15 15),Z6953,(R Z756 u80 80)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R Z4686 u114 114),Z7823,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,⟨Z2382,Z5323,Z2382,Z2382⟩,⟨(R u64 Z3218 64),Z6034,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3534,(R Z6322 u80 80),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4256,(R Z7244 u92 92),(R u117 Z1069 117)⟩,⟨Z1919,(R Z4977 u15 15),Z1919,Z1919⟩,⟨Z2679,Z5483,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z366 68),Z3715,Z6533,(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z4402,(R Z7462 u80 80),(R u121 Z1270 121)⟩,⟨(R Z2052 u48 48),Z5087,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2819 53),(R Z5667 u106 106),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z618,Z3876,(R Z6787 u80 80),Z618⟩,⟨Z1485,(R Z4572 u106 106),(R Z7641 u92 92),Z1485⟩,⟨Z2235,(R (R Z5225 u87 87) u106 106),Z2235,Z2235⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z5802 u114 114),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4130,Z7013,(R u65 Z849 65)⟩,⟨Z1723,Z4714,Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z5358,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3317,Z6078,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z6102,(R u1 Z8 1)⟩,⟨Z871,Z4144,Z7040,Z871⟩,⟨Z1735,Z4729,Z1735,Z1735⟩,⟨(R u112 Z2436 112),Z5364,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3548,(R Z6338 u80 80),(R u68 Z169 68)⟩,⟨Z1090,Z4272,Z7272,Z1090⟩,⟨Z1933,(R Z4994 u15 15),Z1933,Z1933⟩,⟨Z2699,(R Z5495 u114 114),Z2699,Z2699⟩⟩,⟨⟨Z387,Z3725,Z6542,Z387⟩,⟨(R u121 Z1279 121),Z4414,(R Z7471 u80 80),(R u121 Z1279 121)⟩,⟨(R u112 Z2061 112),Z5100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2834 117),Z5675,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3881,Z6797,(R u78 Z627 78)⟩,⟨Z1499,(R Z4582 u106 106),Z7667,Z1499⟩,⟨Z2240,(R Z5233 u87 87),Z2240,Z2240⟩,⟨(R u57 Z3012 57),Z5810,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,(R Z6174 u80 80),(R u65 Z27 65)⟩,⟨Z917,Z4176,Z7091,Z917⟩,⟨Z1803,(R Z4919 u15 15),Z1803,Z1803⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z5393,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3589,Z6394,(R u65 Z208 65)⟩,⟨Z1118,Z4308,Z7362,Z1118⟩,⟨Z1961,(R (R Z5016 u15 15) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2734 53),Z5531,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z436,Z3763,Z6592,Z436⟩,⟨(R Z1335 u92 92),(R Z4489 u114 114),Z7508,(R Z1335 u92 92)⟩,⟨(R u57 Z2100 57),Z5134,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2892,Z5707,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z685 78),Z3959,(R Z6834 u92 92),(R u78 Z685 78)⟩,⟨(R u96 Z1537 96),Z4608,(R Z7708 u92 92),(R u96 Z1537 96)⟩,⟨Z2299,(R (R Z5269 u87 87) u106 106),Z2299,Z2299⟩,⟨(R u124 Z3092 124),(R Z5859 u114 114),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3430,Z6210,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4209 u87 87),Z7148,(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z4940 u15 15),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2583,Z5429,Z2583,Z2583⟩⟩,⟨⟨(R u78 Z269 78),Z3637,(R Z6450 u92 92),(R u78 Z269 78)⟩,⟨Z1151,Z4337,(R Z7419 u80 80),Z1151⟩,⟨Z1984,(R (R Z5043 u15 15) u114 114),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z5557,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z526,Z3799,Z6692,Z526⟩,⟨Z1367,Z4520,Z7572,Z1367⟩,⟨Z2159,Z5164,Z2159,Z2159⟩,⟨(R u57 Z2926 57),(R Z5742 u114 114),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z745,(R Z4078 u15 15),Z6928,Z745⟩,⟨(R u96 Z1583 96),Z4642,Z7783,(R u96 Z1583 96)⟩,⟨Z2346,(R Z5303 u87 87),Z2346,Z2346⟩,⟨Z3158,Z5990,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3495,Z6278,(R u4 Z151 4)⟩,⟨Z1023,(R Z4236 u87 87),Z7205,Z1023⟩,⟨(R u53 Z1888 53),(R Z4961 u15 15),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,(R Z5464 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3686,(R Z6500 u92 92),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),Z4378,(R (R Z7442 u80 80) u92 92),(R u96 Z1226 96)⟩,⟨Z2024,(R Z5071 u87 87),Z2024,Z2024⟩,⟨(R u117 Z2787 117),Z5586,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3839,Z6754,(R u4 Z557 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z4552,Z7609,(R (R Z1419 u32 32) u60 60)⟩,⟨Z2212,(R (R Z5202 u87 87) u114 114),Z2212,Z2212⟩,⟨(R u121 Z2943 121),(R (R Z5777 u106 106) u114 114),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4107 u15 15),Z6967,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1680,Z4693,Z1680,Z1680⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z5330 u106 106),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3257,Z6052,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,Z6122,(R u1 Z13 1)⟩,⟨Z879,(R Z4152 u106 106),(R Z7070 u80 80),Z879⟩,⟨(R Z1761 u114 114),(R (R Z4904 u15 15) u87 87),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2442,(R Z5373 u106 106),Z2442,Z2442⟩⟩,⟨⟨(R u68 Z173 68),Z3566,Z6353,(R u68 Z173 68)⟩,⟨Z1099,Z4282,Z7287,Z1099⟩,⟨Z1939,(R Z5000 u15 15),Z1939,Z1939⟩,⟨(R u124 Z2710 124),Z5502,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3730,Z6548,(R u1 Z398 1)⟩,⟨Z1294,Z4419,(R Z7477 u80 80),Z1294⟩,⟨Z2066,Z5106,Z2066,Z2066⟩,⟨(R u117 Z2846 117),(R Z5681 u114 114),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3885,Z6809,(R u78 Z632 78)⟩,⟨Z1509,(R Z4587 u106 106),Z7675,Z1509⟩,⟨Z2246,(R Z5249 u87 87),Z2246,Z2246⟩,⟨(R Z3024 u60 60),(R Z5823 u114 114),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z6186,(R u65 Z31 65)⟩,⟨Z940,Z4185,Z7112,Z940⟩,⟨Z1815,(R (R Z4925 u15 15) u87 87),Z1815,Z1815⟩,⟨Z2507,(R Z5404 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z218 65),Z3595,Z6410,(R u65 Z218 65)⟩,⟨Z1124,Z4312,Z7386,Z1124⟩,⟨Z1966,(R Z5021 u15 15),Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z5540,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3780,Z6610,(R Z461 u14 14)⟩,⟨Z1339,Z4496,Z7522,Z1339⟩,⟨(R u121 Z2125 121),Z5146,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,(R Z5715 u106 106),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4054 u15 15) u87 87),Z6859,(R u78 Z695 78)⟩,⟨(R u96 Z1541 96),Z4616,(R Z7719 u92 92),(R u96 Z1541 96)⟩,⟨Z2310,(R (R Z5276 u87 87) u106 106),Z2310,Z2310⟩,⟨(R u124 (R Z3102 u92 92) 124),Z5868,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3469,Z6226,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4216 u87 87) u106 106),Z7161,(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z4944 u15 15),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2618,Z5445,Z2618,Z2618⟩⟩,⟨⟨Z281,Z3644,Z6468,Z281⟩,⟨Z1182,Z4350,(R Z7427 u80 80),Z1182⟩,⟨Z1995,(R Z5049 u15 15),Z1995,Z1995⟩,⟨(R u53 Z2755 53),Z5562,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z535,Z3805,Z6724,Z535⟩,⟨Z1387,(R Z4530 u114 114),(R Z7579 u92 92),Z1387⟩,⟨Z2189,Z5171,Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z5752,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z749,(R Z4085 u15 15),(R Z6936 u80 80),Z749⟩,⟨Z1591,(R Z4673 u114 114),Z7801,Z1591⟩,⟨Z2354,(R Z5309 u87 87),Z2354,Z2354⟩,⟨Z3183,Z6002,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3503,(R Z6298 u80 80),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R Z4245 u87 87),Z7220,(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R Z4967 u15 15),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2663,(R Z5472 u106 106),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R Z6510 u92 92),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z4384 u106 106),(R Z7449 u80 80),(R u57 Z1239 57)⟩,⟨Z2028,Z5077,Z2028,Z2028⟩,⟨Z2806,Z5658,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z3857,Z6770,(R u4 Z564 4)⟩,⟨Z1464,(R Z4558 u106 106),Z7619,Z1464⟩,⟨Z2220,(R Z5214 u87 87),Z2220,Z2220⟩,⟨(R u57 Z2951 57),(R Z5782 u106 106),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4116 u15 15),(R Z6986 u92 92),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z4702,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z5336,Z2413,Z2413⟩,⟨(R Z3261 u128 128),Z6061,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,Z6138,(R u1 Z18 1)⟩,⟨Z888,Z4160,(R Z7075 u80 80),Z888⟩,⟨Z1776,(R Z4909 u15 15),Z1776,Z1776⟩,⟨Z2447,(R Z5378 u106 106),Z2447,Z2447⟩⟩,⟨⟨(R u1 Z180 1),Z3575,Z6362,(R u1 Z180 1)⟩,⟨Z1103,(R Z4292 u114 114),Z7320,Z1103⟩,⟨Z1946,(R Z5004 u15 15),Z1946,Z1946⟩,⟨(R u53 Z2724 53),Z5521,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3737,Z6557,(R u65 Z418 65)⟩,⟨Z1302,(R Z4473 u106 106),Z7489,Z1302⟩,⟨Z2072,Z5111,Z2072,Z2072⟩,⟨(R u64 Z2870 64),Z5686,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z637,Z3891,Z6821,Z637⟩,⟨(R u96 Z1527 96),(R Z4597 u114 114),Z7685,(R u96 Z1527 96)⟩,⟨(R u112 Z2273 112),(R Z5256 u87 87),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z5830,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z6193,Z35⟩,⟨Z952,(R Z4190 u87 87),(R Z7120 u92 92),Z952⟩,⟨(R u4 Z1825 4),(R (R Z4929 u15 15) u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5411,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z244,Z3620,Z6418,Z244⟩,⟨Z1128,Z4324,(R Z7401 u80 80),Z1128⟩,⟨Z1972,(R Z5027 u15 15),Z1972,Z1972⟩,⟨(R u117 Z2742 117),(R (R Z5545 u106 106) u114 114),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3786,Z6630,(R u78 Z478 78)⟩,⟨Z1346,Z4508,Z7533,Z1346⟩,⟨Z2141,(R Z5152 u106 106),Z2141,Z2141⟩,⟨(R Z2910 u128 128),Z5723,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4060 u15 15),(R Z6886 u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u78 Z1546 78),(R Z4626 u114 114),Z7746,(R u78 Z1546 78)⟩,⟨Z2319,(R (R Z5286 u87 87) u114 114),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3110 53) 57),Z5958,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3473,Z6246,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4222 u87 87),(R (R Z7191 u80 80) u92 92),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z4950 u15 15),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,Z5450,Z2623,Z2623⟩⟩,⟨⟨Z316,Z3651,Z6474,Z316⟩,⟨(R Z1203 u32 32),Z4356,(R Z7432 u80 80),(R Z1203 u32 32)⟩,⟨Z2004,(R Z5056 u15 15),Z2004,Z2004⟩,⟨(R u53 Z2759 53),(R Z5573 u114 114),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z543,Z3823,(R Z6733 u80 80),Z543⟩,⟨(R Z1391 u92 92),Z4538,Z7588,(R Z1391 u92 92)⟩,⟨Z2196,Z5185,Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R Z5757 u106 106),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4097 u15 15) u114 114),(R Z6943 u80 80),(R Z753 u80 80)⟩,⟨(R Z1605 u87 87),(R Z4678 u114 114),Z7812,(R Z1605 u87 87)⟩,⟨(R u112 Z2376 112),Z5316,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3208 u128 128),Z6018,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3528,(R Z6310 u80 80),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4251 u87 87),Z7234,(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R (R Z4973 u15 15) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2669,Z5479,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z352 4),Z3710,(R Z6522 u92 92),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z4397 u114 114),(R Z7457 u80 80),(R u57 Z1248 57)⟩,⟨Z2033,(R Z5082 u114 114),Z2033,Z2033⟩,⟨(R u53 Z2810 53),(R Z5663 u106 106),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3873,(R Z6783 u80 80),(R u68 Z587 68)⟩,⟨Z1472,(R (R Z4568 u106 106) u114 114),(R Z7637 u92 92),Z1472⟩,⟨Z2228,(R Z5221 u87 87),Z2228,Z2228⟩,⟨(R u57 Z2955 57),Z5792,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4124 u87 87),Z7002,(R u65 Z840 65)⟩,⟨Z1712,Z4707,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z5353 u106 106),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),Z6070,(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z6154,(R u65 Z23 65)⟩,⟨(R Z913 u114 114),Z4169,Z7082,(R Z913 u114 114)⟩,⟨Z1789,(R Z4913 u15 15),Z1789,Z1789⟩,⟨(R u112 Z2485 112),Z5386,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z187 1),Z3583,Z6374,(R u1 Z187 1)⟩,⟨Z1113,Z4298,Z7339,Z1113⟩,⟨Z1950,(R Z5011 u15 15),Z1950,Z1950⟩,⟨(R u53 Z2728 53),(R Z5526 u114 114),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3743,Z6570,(R u65 Z427 65)⟩,⟨Z1313,Z4480,Z7494,Z1313⟩,⟨Z2083,(R Z5128 u106 106),Z2083,Z2083⟩,⟨Z2878,Z5700,Z2878,Z2878⟩⟩,⟨⟨Z641,Z3919,(R Z6829 u92 92),Z641⟩,⟨Z1531,Z4602,(R Z7701 u92 92),Z1531⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5264 u87 87),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u121 Z3039 121),Z5837,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3424,Z6200,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R Z4198 u87 87),Z7133,Z967⟩,⟨(R u4 Z1833 4),(R (R Z4935 u15 15) u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2573,Z5419,Z2573,Z2573⟩⟩,⟨⟨(R Z254 u14 14),Z3629,Z6428,(R Z254 u14 14)⟩,⟨Z1138,(R Z4330 u106 106),(R (R Z7412 u80 80) u92 92),Z1138⟩,⟨Z1976,(R Z5032 u15 15),Z1976,Z1976⟩,⟨(R u117 Z2747 117),(R Z5550 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3793,Z6658,(R Z515 u15 15)⟩,⟨Z1353,Z4512,Z7553,Z1353⟩,⟨Z2151,(R Z5159 u114 114),Z2151,Z2151⟩,⟨(R u57 Z2919 57),Z5730,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4073 u15 15),Z6904,(R (R u78 Z704 78) u80 80)⟩,⟨Z1568,Z4633,Z7772,Z1568⟩,⟨Z2336,(R (R Z5298 u87 87) u114 114),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3136 117) 121),Z5974,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3488,Z6262,(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R (R Z4232 u87 87) u114 114),(R Z7198 u80 80),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z4955 u15 15),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z5455,Z2639,Z2639⟩⟩,⟨⟨(R Z330 u87 87),Z3677,(R Z6493 u92 92),(R Z330 u87 87)⟩,⟨(R u96 Z1219 96),Z4366,(R (R Z7438 u80 80) u92 92),(R u96 Z1219 96)⟩,⟨Z2010,(R (R Z5063 u87 87) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z5579,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3830,Z6742,(R u4 Z548 4)⟩,⟨Z1397,Z4548,Z7598,Z1397⟩,⟨Z2206,Z5192,Z2206,Z2206⟩,⟨(R u121 Z2938 121),(R Z5763 u106 106),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4102 u15 15),Z6955,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z4688 u114 114),Z7827,(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u78 Z2383 78),Z5325,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u64 Z3220 64),Z6036,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3536,(R Z6325 u80 80),(R u68 Z165 68)⟩,⟨(R Z1070 u87 87),Z4258,(R Z7246 u92 92),(R Z1070 u87 87)⟩,⟨Z1924,(R Z4978 u15 15),Z1924,Z1924⟩,⟨Z2689,Z5484,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z367 68),Z3716,Z6534,(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z4404,(R Z7464 u80 80),(R u121 Z1271 121)⟩,⟨(R Z2055 u48 48),Z5088,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2820 53),(R Z5668 u106 106),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z619,Z3877,(R Z6788 u80 80),Z619⟩,⟨Z1495,(R Z4573 u106 106),Z7648,Z1495⟩,⟨Z2236,(R Z5226 u87 87),Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R Z5805 u114 114),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4132,Z7018,(R u65 Z854 65)⟩,⟨Z1724,Z4716,Z1724,Z1724⟩,⟨(R u112 Z2432 112),Z5359,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3319,Z6082,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R Z6110 u80 80),(R u1 Z9 1)⟩,⟨Z873,Z4146,(R Z7042 u92 92),Z873⟩,⟨Z1736,Z4730,Z1736,Z1736⟩,⟨(R u112 Z2437 112),Z5369,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3550,(R Z6342 u80 80),(R u68 Z170 68)⟩,⟨Z1093,(R Z4273 u106 106),Z7274,Z1093⟩,⟨Z1935,(R (R Z4996 u15 15) u114 114),Z1935,Z1935⟩,⟨(R u124 Z2700 124),(R Z5497 u114 114),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3726,Z6544,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z4416,(R Z7472 u80 80),(R u121 Z1280 121)⟩,⟨Z2062,Z5101,Z2062,Z2062⟩,⟨(R u117 Z2835 117),Z5676,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3882,Z6800,(R u78 Z628 78)⟩,⟨Z1500,(R Z4584 u106 106),Z7669,Z1500⟩,⟨Z2241,(R Z5234 u87 87),Z2241,Z2241⟩,⟨(R u57 Z3013 57),Z5812,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,Z6178,(R u65 Z28 65)⟩,⟨Z922,Z4181,Z7093,Z922⟩,⟨Z1808,(R Z4920 u15 15),Z1808,Z1808⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z5395,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3591,Z6402,(R u65 Z212 65)⟩,⟨Z1119,Z4309,Z7364,Z1119⟩,⟨Z1962,(R (R Z5017 u15 15) u106 106),Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R Z5532 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,Z3775,Z6594,Z440⟩,⟨(R Z1336 u92 92),(R Z4490 u114 114),(R Z7512 u92 92),(R Z1336 u92 92)⟩,⟨(R u57 Z2102 57),Z5136,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,(R Z5709 u106 106),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z686 78),Z3966,(R Z6835 u92 92),(R u78 Z686 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z4613,(R Z7709 u92 92),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2300,(R (R (R Z5271 u87 87) u106 106) u114 114),Z2300,Z2300⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z5862 u114 114),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3441,Z6218,Z88⟩,⟨(R u4 Z976 4),(R Z4212 u87 87),Z7150,(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z4941 u15 15),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2584,Z5430,Z2584,Z2584⟩⟩,⟨⟨Z270,Z3639,Z6453,Z270⟩,⟨Z1152,Z4340,(R Z7421 u80 80),Z1152⟩,⟨Z1985,(R (R Z5045 u15 15) u114 114),Z1985,Z1985⟩,⟨(R u117 Z2752 117),Z5558,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z529,Z3800,Z6702,Z529⟩,⟨Z1379,Z4521,Z7574,Z1379⟩,⟨Z2160,(R Z5166 u114 114),Z2160,Z2160⟩,⟨(R u57 Z2927 57),Z5746,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z746,(R Z4080 u15 15),(R Z6933 u80 80),Z746⟩,⟨(R u96 Z1585 96),Z4644,Z7797,(R u96 Z1585 96)⟩,⟨Z2347,(R Z5305 u87 87),Z2347,Z2347⟩,⟨(R u64 Z3171 64),Z5994,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,Z6282,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R Z4237 u87 87),Z7206,(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),(R Z4962 u15 15),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2660,(R Z5465 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z339 4),Z3689,(R Z6502 u92 92),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),Z4380,(R Z7445 u80 80),(R u96 Z1228 96)⟩,⟨Z2025,(R Z5072 u87 87),Z2025,Z2025⟩,⟨(R u117 Z2788 117),(R Z5653 u106 106),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3840,Z6756,(R u4 Z560 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z4553 u106 106),Z7612,(R (R Z1420 u32 32) u60 60)⟩,⟨Z2214,(R Z5204 u87 87),Z2214,Z2214⟩,⟨(R u121 Z2944 121),(R (R Z5778 u106 106) u114 114),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4108 u15 15),Z6976,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1689 65),Z4694,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2394 78),Z5331,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3258 u128 128),Z6054,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R Z6126 u92 92),(R u1 Z14 1)⟩,⟨Z882,Z4154,(R (R Z7071 u80 80) u92 92),Z882⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z4905 u15 15),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2443,(R Z5374 u106 106),Z2443,Z2443⟩⟩,⟨⟨(R u68 Z174 68),Z3568,Z6354,(R u68 Z174 68)⟩,⟨Z1100,Z4284,Z7288,Z1100⟩,⟨Z1942,(R Z5001 u15 15),Z1942,Z1942⟩,⟨(R Z2715 u114 114),Z5504,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u1 Z401 1),Z3732,Z6549,(R u1 Z401 1)⟩,⟨Z1296,Z4420,(R Z7479 u80 80),Z1296⟩,⟨(R u112 Z2067 112),Z5107,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2859,Z5682,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),Z3886,Z6810,(R u78 Z633 78)⟩,⟨Z1518,(R Z4588 u106 106),Z7678,Z1518⟩,⟨(R Z2264 u48 48),(R Z5250 u87 87),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z5826 u114 114),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,Z6188,(R u65 Z32 65)⟩,⟨Z941,Z4186,Z7114,Z941⟩,⟨Z1816,(R (R Z4926 u15 15) u87 87),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5406 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3596,Z6412,(R u65 Z219 65)⟩,⟨Z1125,Z4314,(R Z7398 u80 80),Z1125⟩,⟨Z1968,(R (R Z5023 u15 15) u114 114),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z5541,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3782,Z6614,(R Z462 u14 14)⟩,⟨(R Z1340 u92 92),Z4498,Z7523,(R Z1340 u92 92)⟩,⟨(R u121 Z2126 121),Z5147,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u128 128),(R Z5716 u106 106),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4056 u15 15) u87 87),Z6870,(R u78 Z696 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z4618,(R Z7723 u92 92),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2313,(R Z5281 u87 87),Z2313,Z2313⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z5871,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,(R Z6234 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z4217 u87 87),Z7168,(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R Z4946 u15 15) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2620,Z5446,Z2620,Z2620⟩⟩,⟨⟨(R Z302 u15 15),Z3645,Z6469,(R Z302 u15 15)⟩,⟨Z1183,Z4352,(R Z7428 u80 80),Z1183⟩,⟨Z1998,(R Z5050 u15 15),Z1998,Z1998⟩,⟨(R u53 Z2756 53),Z5564,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z538,Z3806,Z6725,Z538⟩,⟨(R Z1388 u92 92),(R Z4532 u114 114),(R Z7582 u92 92),(R Z1388 u92 92)⟩,⟨Z2190,(R Z5179 u114 114),Z2190,Z2190⟩,⟨(R u121 Z2931 121),(R Z5753 u106 106),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z750,(R Z4086 u15 15),(R Z6940 u80 80),Z750⟩,⟨Z1592,(R Z4674 u114 114),Z7805,Z1592⟩,⟨Z2356,(R Z5312 u87 87),Z2356,Z2356⟩,⟨(R Z3205 u128 128),Z6006,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3505,(R Z6302 u80 80),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R Z4246 u87 87),Z7221,(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),(R Z4968 u15 15),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,(R Z5475 u114 114),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z346 4),Z3696,(R Z6512 u92 92),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z4386,(R Z7451 u80 80),(R u57 Z1242 57)⟩,⟨Z2029,(R Z5078 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2807 53),Z5659,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3861,(R Z6780 u80 80),(R u4 Z566 4)⟩,⟨Z1469,(R Z4560 u106 106),Z7620,Z1469⟩,⟨Z2222,(R Z5217 u87 87),Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R Z5784 u106 106),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4118 u15 15),(R Z6988 u92 92),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z4704,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,Z5338,Z2415,Z2415⟩,⟨Z3263,Z6062,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z6140,(R u65 Z20 65)⟩,⟨Z895,(R Z4165 u114 114),(R Z7076 u80 80),Z895⟩,⟨Z1782,(R Z4910 u15 15),Z1782,Z1782⟩,⟨Z2453,(R Z5380 u106 106),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z181 1),Z3579,Z6366,(R u1 Z181 1)⟩,⟨Z1104,Z4293,Z7328,Z1104⟩,⟨Z1947,(R (R Z5006 u15 15) u114 114),Z1947,Z1947⟩,⟨(R u53 Z2725 53),(R Z5522 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3738,Z6560,(R u65 Z421 65)⟩,⟨Z1305,(R Z4474 u106 106),Z7491,Z1305⟩,⟨(R u112 Z2073 112),Z5113,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u64 Z2873 64),(R Z5696 u114 114),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z638,Z3892,Z6823,Z638⟩,⟨(R u96 Z1528 96),(R Z4598 u114 114),(R Z7693 u92 92),(R u96 Z1528 96)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5257 u87 87),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 Z3036 121),Z5831,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3418,Z6194,(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R Z4192 u87 87),(R Z7123 u92 92),Z958⟩,⟨(R u4 Z1827 4),(R (R (R Z4931 u15 15) u87 87) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5413,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3621,Z6422,(R Z249 u14 14)⟩,⟨Z1134,Z4325,(R Z7405 u80 80),Z1134⟩,⟨Z1973,(R Z5028 u15 15),Z1973,Z1973⟩,⟨(R u117 Z2743 117),(R Z5546 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3787,Z6638,(R Z490 u106 106)⟩,⟨Z1347,Z4509,Z7535,Z1347⟩,⟨Z2145,(R Z5153 u106 106),Z2145,Z2145⟩,⟨(R Z2911 u128 128),(R Z5726 u114 114),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4062 u15 15),Z6887,(R (R u78 Z700 78) u80 80)⟩,⟨Z1553,(R Z4628 u114 114),Z7748,Z1553⟩,⟨Z2320,(R Z5288 u87 87),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3116 53) 57),Z5962,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3475,Z6253,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z4224 u87 87),(R Z7194 u80 80),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z4951 u15 15),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,Z5452,Z2634,Z2634⟩⟩,⟨⟨Z322,Z3671,Z6478,Z322⟩,⟨Z1205,Z4361,(R (R Z7434 u80 80) u92 92),Z1205⟩,⟨Z2005,(R Z5058 u87 87),Z2005,Z2005⟩,⟨(R u53 Z2760 53),(R Z5575 u114 114),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z544,Z3826,Z6734,Z544⟩,⟨(R Z1392 u92 92),Z4540,Z7589,(R Z1392 u92 92)⟩,⟨Z2198,Z5186,Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R Z5759 u106 106),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4098 u15 15) u114 114),(R Z6944 u80 80),(R Z754 u80 80)⟩,⟨(R u96 Z1634 96),(R Z4680 u114 114),Z7813,(R u96 Z1634 96)⟩,⟨(R u112 Z2377 112),(R Z5317 u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3209,Z6022,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3530,(R Z6314 u80 80),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z4252 u87 87),(R Z7238 u92 92),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),(R Z4974 u15 15),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,Z5480,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z353 4),Z3712,(R Z6524 u92 92),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R Z4398 u114 114),(R Z7459 u80 80),(R u121 Z1265 121)⟩,⟨Z2040,Z5084,Z2040,Z2040⟩,⟨(R u53 Z2817 53),(R Z5664 u106 106),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z3874,(R Z6784 u80 80),(R (R Z595 u80 80) u92 92)⟩,⟨Z1473,(R Z4569 u106 106),(R Z7639 u92 92),Z1473⟩,⟨Z2230,(R Z5223 u87 87),Z2230,Z2230⟩,⟨(R u57 Z2956 57),Z5794,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4126,Z7009,(R u65 Z843 65)⟩,⟨Z1718,Z4708,Z1718,Z1718⟩,⟨(R u112 Z2429 112),Z5354,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),Z6074,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z6158,(R u65 Z24 65)⟩,⟨(R Z914 u114 114),Z4170,Z7083,(R Z914 u114 114)⟩,⟨Z1790,(R (R Z4915 u15 15) u114 114),Z1790,Z1790⟩,⟨(R u112 Z2491 112),Z5388,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3585,Z6378,(R u65 Z202 65)⟩,⟨Z1114,Z4300,Z7341,Z1114⟩,⟨Z1951,(R (R Z5012 u15 15) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2729 53),Z5527,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3750,Z6574,(R u65 Z428 65)⟩,⟨Z1320,Z4481,Z7495,Z1320⟩,⟨(R u57 Z2086 57),Z5129,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2879 64),Z5701,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z651,(R Z3934 u106 106),(R Z6830 u92 92),Z651⟩,⟨(R u78 Z1532 78),Z4604,(R Z7705 u92 92),(R u78 Z1532 78)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z5266 u87 87),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u121 Z3040 121),(R Z5855 u114 114),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3425,Z6202,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),(R Z4200 u87 87),Z7134,(R Z968 u87 87)⟩,⟨(R u4 Z1834 4),(R (R Z4936 u15 15) u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,Z5423,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z262 78),Z3632,Z6438,(R u78 Z262 78)⟩,⟨Z1141,Z4333,(R Z7415 u80 80),Z1141⟩,⟨Z1977,(R Z5034 u15 15),Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z5551,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z517,Z3794,Z6666,Z517⟩,⟨Z1358,(R Z4513 u106 106),Z7562,Z1358⟩,⟨Z2154,Z5160,Z2154,Z2154⟩,⟨(R u57 Z2920 57),Z5731,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z742,(R Z4074 u15 15),Z6910,Z742⟩,⟨Z1571,Z4634,Z7773,Z1571⟩,⟨Z2342,(R (R Z5299 u87 87) u114 114),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),Z5978,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3489,Z6266,(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),(R Z4233 u87 87),(R Z7200 u80 80),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R (R Z4956 u15 15) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2645,(R Z5458 u114 114),Z2645,Z2645⟩⟩,⟨⟨(R Z332 u87 87),Z3682,(R Z6494 u92 92),(R Z332 u87 87)⟩,⟨(R u96 Z1222 96),Z4368,(R (R Z7439 u80 80) u92 92),(R u96 Z1222 96)⟩,⟨Z2012,(R Z5065 u87 87),Z2012,Z2012⟩,⟨(R u117 Z2781 117),Z5580,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3833,Z6744,(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),Z4549,Z7599,(R Z1415 u32 32)⟩,⟨Z2207,(R Z5194 u87 87),Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z5764 u106 106),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4104 u15 15),Z6959,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z4689 u114 114),Z7838,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,⟨(R u78 Z2384 78),Z5326,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u64 Z3221 64),(R Z6042 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3538,(R Z6326 u80 80),(R u68 Z166 68)⟩,⟨Z1076,Z4260,Z7251,Z1076⟩,⟨Z1925,(R Z4991 u15 15),Z1925,Z1925⟩,⟨(R Z2690 u60 60),Z5486,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z372 68),Z3718,Z6537,(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),Z4406,(R Z7466 u80 80),(R u121 Z1274 121)⟩,⟨(R Z2056 u48 48),(R Z5092 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2821 53),(R Z5670 u106 106),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3878,(R Z6789 u80 80),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,(R Z4574 u106 106),Z7660,Z1496⟩,⟨Z2237,(R Z5227 u87 87),Z2237,Z2237⟩,⟨Z2999,(R Z5806 u114 114),Z2999,Z2999⟩⟩,⟨⟨Z859,Z4134,Z7023,Z859⟩,⟨Z1726,Z4718,Z1726,Z1726⟩,⟨(R u112 Z2433 112),Z5361,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3321,Z6090,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38136 ok38136)
