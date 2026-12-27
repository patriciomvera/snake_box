import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s21119 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116985077504344104) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 1008919572671741980) (lf 1368227) (lf 1368227)) (node (lf 14295834821) (lf 720654015100207116) (lf 14295834821) (lf 14295834821)) (lf 15973810384)) (node (node (lf 84122371432581) (lf 900825489529700416) (lf 84122371432581) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 1116985074618105896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929432590) (lf 7674584206371291693076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3375389)) (node (node (lf 44533509398537) (lf 9150422809263519252496) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 7822284274044454305838) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 765702103854563364) (lf 1777753) (lf 1777753)) (lf 3424597)) (node (node (lf 10330573011789929414664) (lf 7822320290746845429784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 9150593972437638709312) (lf 34638576115755) (lf 34638576115755)) (lf 7315693637) (lf 783715955561054232))) (node (node (node (lf 7158066364012550996100) (lf 1116999921515298860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 9150359766565317345310) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 6494001588452941152268) (lf 57729259987013) (lf 57729259987013)) (lf 8121147447)) (node (node (lf 9597722763) (lf 1117005968225271886) (lf 9597722763) (lf 9597722763)) (node (lf 11879686315) (lf 7084333445201925619756) (lf 11879686315) (lf 11879686315)) (node (lf 15101206735) (lf 882795697656070180) (lf 15101206735) (lf 15101206735)) (lf 3162407)) (node (node (lf 114910844559497) (lf 837753097467166744) (lf 114910844559497) (lf 114910844559497)) (node (lf 7084346957107568115856) (lf 900822184887795764) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101272217) (lf 792724801130463270) (lf 15101272217) (lf 15101272217)) (lf 3490145)) (node (node (lf 3959676955) (lf 1116979577059786780) (lf 3959676955) (lf 3959676955)) (node (lf 1581229) (lf 96767761440816) (lf 1581229) (lf 1581229)) (lf 15638257831) (lf 1008913529116033048))) (node (node (node (lf 13221601413) (lf 113262784528436) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 6863008537417445982238) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 738678309348737038) (lf 114912455614601) (lf 114912455614601)) (lf 2015470)) (node (node (lf 11611021453) (lf 1008885487810871312) (lf 11611021453) (lf 11611021453)) (node (lf 61026184060967) (lf 7822239236948668891180) (lf 61026184060967) (lf 61026184060967)) (node (lf 696403) (lf 882798996190953514) (lf 696403) (lf 696403)) (lf 3506485)) (node (node (lf 15944596496389) (lf 6346436649659320827928) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 1117009263874179124) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 801734199408476202) (lf 1663131) (lf 1663131)) (lf 3342703)) (node (node (lf 10551960982613777399830) (lf 95661001654300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 720654014831771656) (lf 12953575607) (lf 12953575607)) (lf 16712016041) (lf 113260637044764))) (node (node (node (lf 13356032135) (lf 954863187500105782) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 9150593953745941037086) (lf 11342749833) (lf 11342749833)) (node (lf 1663115) (lf 7010555459613533536270) (lf 1663115) (lf 1663115)) (lf 3293449)) (node (node (lf 96217938927759) (lf 7822203192758487072784) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 819750793317351470) (lf 131404458762415) (lf 131404458762415)) (node (lf 729111) (lf 936853186835775550) (lf 729111) (lf 729111)) (lf 3178821)) (node (node (lf 1237015) (lf 837753097467363352) (lf 1237015) (lf 1237015)) (node (lf 12953510041) (lf 7379562422871689527354) (lf 12953510041) (lf 12953510041)) (lf 106994141370981130044981282) (lf 878304191582781456)) (node (node (lf 123705863954577) (lf 864791188308672540) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581247) (lf 6272640657369000624136) (lf 1581247) (lf 1581247)) (lf 1648378493627318318) (lf 927848736225869854)))) (node (node (node (node (lf 1204357) (lf 107213926858796) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1117015860944044060) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 738678309214519308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15570960560)) (node (node (lf 110511187435657) (lf 954868685058244672) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913991695749628042) (lf 9150404808059149271080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071971074416656582) (lf 7010528441314304147476) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3359007)) (node (node (lf 88520417992845) (lf 9150449830861283524624) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318524526761) (lf 9150485876150976970798) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510288969) (lf 792723701618835492) (lf 6510288969) (lf 6510288969)) (lf 3408215)) (node (node (lf 10268893321) (lf 9150539907251877609496) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957909018) (lf 9150539936938691559502) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638241477) (lf 83567380430872))) (node (node (node (lf 4630585349) (lf 837765199141748782) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 7084333437505344225310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 7231889365801174908940) (lf 57729259986953) (lf 57729259986953)) (lf 2023655)) (node (node (lf 11476787339) (lf 1117015863829921888) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 8264925065921484406828) (lf 11611234445) (lf 11611234445)) (node (lf 15101206735) (lf 1071946882005975076) (lf 15101206735) (lf 15101206735)) (lf 3162411)) (node (node (lf 7674638256168252833928) (lf 1008889885857382424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031301390908245950482) (lf 1116994970222805044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778333) (lf 8560172046994641551398) (lf 778333) (lf 778333)) (lf 3178857)) (node (node (lf 12550627475) (lf 954855485616750620) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244527) (lf 14161281132) (lf 35738356244527) (lf 35738356244527)) (lf 15503777959) (lf 92369915805724))) (node (node (node (lf 1105927) (lf 123156241842228) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 9150404802561591132190) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 801728704132038670) (lf 128107668971721) (lf 128107668971721)) (lf 16510730430)) (node (node (lf 25840603766799) (lf 7084261372214724771856) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 8264979109117012951084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 1071950180540858410) (lf 1728659) (lf 1728659)) (lf 3424567)) (node (node (lf 46732801187861) (lf 6862963498122637312024) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 8264979114614571089974) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 7010564485504485965872) (lf 6241820701) (lf 6241820701)) (lf 3408249)) (node (node (lf 105014166282395) (lf 927837185984806940) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911309487) (lf 7674512142180183867400) (lf 105015911309487) (lf 105015911309487)) (lf 7315742763) (lf 123156241842204))) (node (node (node (lf 13745036271621) (lf 1116992774085738550) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637815465) (lf 6862963506918730334248) (lf 15637815465) (lf 15637815465)) (node (lf 13624713357) (lf 738678309751390228) (lf 13624713357) (lf 13624713357)) (lf 3293455)) (node (node (lf 7600770206283894702214) (lf 837748699420852240) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 1008901980485484590) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038938879508502) (lf 107762877825092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3342661)) (node (node (lf 3691175943) (lf 1008889885857579032) (lf 3691175943) (lf 3691175943)) (node (lf 16711606425) (lf 9150449853951027707962) (lf 16711606425) (lf 16711606425)) (lf 1892547) (lf 954870333050617872)) (node (node (lf 123708011454617) (lf 864793387331960860) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 8560036922513145774088) (lf 12953575585) (lf 12953575585)) (lf 1958119) (lf 1116982328389730334)))) (node (node (node (node (lf 1204359) (lf 878304193461829676) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 7084306415907579953182) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181895) (lf 882793497290637324) (lf 5302181895) (lf 5302181895)) (lf 16577880243)) (node (node (lf 7379382255801213173892) (lf 1116998271643877440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 9150422822457658785832) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071970524325265550) (lf 792714905525813268) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3490079)) (node (node (lf 97317584773263) (lf 8265096187314162008080) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460911) (lf 9150539919346505515054) (lf 12953460911) (lf 12953460911)) (node (lf 5973286937) (lf 855774096402137124) (lf 5973286937) (lf 5973286937)) (lf 3539287)) (node (node (lf 10805780617) (lf 783713199668314140) (lf 10805780617) (lf 10805780617)) (node (lf 12819325083) (lf 855765299436699668) (lf 12819325083) (lf 12819325083)) (lf 15369543845) (lf 837759151089598488))) (node (node (node (lf 4630683653) (lf 1008913530592428078) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 819741997224329246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 7231916387398939181068) (lf 57729259970569) (lf 57729259970569)) (lf 1693419988264484952)) (node (node (lf 15944059559947) (lf 7084234350616960499728) (lf 15944059559947) (lf 15944059559947)) (node (lf 792728653582860428) (lf 900814488306352172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399313) (lf 855775199403425830) (lf 14027399313) (lf 14027399313)) (lf 3326251)) (node (node (lf 10403094675) (lf 711652307498156056) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 1008911876090232884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 761883) (lf 7010555475006696325162) (lf 761883) (lf 761883)) (lf 3342697)) (node (node (lf 10478164980977407000588) (lf 819749693805658140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356146207) (lf 855780691794182192) (lf 35738356146207) (lf 35738356146207)) (lf 13282196222757368004680) (lf 10939170844))) (node (node (node (lf 2617368583) (lf 136350381572148) (lf 2617368583) (lf 2617368583)) (node (lf 11879653543) (lf 9150422816960100646942) (lf 11879653543) (lf 11879653543)) (node (lf 8560226109437932765320) (lf 87970460565518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3187075)) (node (node (lf 25840603750407) (lf 6346436645261274316816) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 7822284272944942678060) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544182333624451366932) (lf 936845490254381104) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3350935)) (node (node (lf 117108257235091) (lf 9150359763266782461976) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 9150449851752004452406) (lf 16577388723) (lf 16577388723)) (node (lf 1843297) (lf 7674701315354766327856) (lf 1843297) (lf 1843297)) (lf 3506553)) (node (node (lf 855771900802187414) (lf 100059182432284) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 801728703729385480) (lf 12819325087) (lf 12819325087)) (lf 15772246187) (lf 774708756708950046))) (node (node (node (lf 40134926082057) (lf 900827140340645946) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 7822194198753371848744) (lf 32438747504683) (lf 32438747504683)) (node (lf 13960298636) (lf 801728704534691860) (lf 13960298636) (lf 13960298636)) (lf 3522833)) (node (node (lf 7600842271574514024582) (lf 1116971880478572560) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 7822239238048180518958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777815) (lf 6494001601647080685604) (lf 1777815) (lf 1777815)) (lf 3457353)) (node (node (lf 12282175639) (lf 8264961083723387158552) (lf 12282175639) (lf 12282175639)) (node (lf 16711491737) (lf 8265096210403906191418) (lf 16711491737) (lf 16711491737)) (lf 1990851) (lf 1116999919636250640)) (node (node (lf 1008911880453079192) (lf 900825483422728220) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 7010555456314998652936) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 92369915904040)))) (node (node (node (node (lf 1335435) (lf 954870334929666092) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 7084324430306089467934) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 6493992581253686394892) (lf 13893165191) (lf 13893165191)) (lf 2040021)) (node (node (lf 7379454317793767399556) (lf 954876381639639118) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 9150539916047970631720) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 765702107344224292) (lf 53331750412305) (lf 53331750412305)) (lf 3227941)) (node (node (lf 114908697043081) (lf 774702701744455704) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751733905) (lf 954863182198259764) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711885013) (lf 8560054953404329705510) (lf 16711885013) (lf 16711885013)) (lf 3375457)) (node (node (lf 2080612379) (lf 900806791724777500) (lf 2080612379) (lf 2080612379)) (node (lf 105015911211163) (lf 90170691674148) (lf 105015911211163) (lf 105015911211163)) (lf 7047274535) (lf 927848735823216664))) (node (node (node (lf 11074084997) (lf 102265520603188) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 927828389891833886) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 882782500026875916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2040025)) (node (node (lf 9887652997286160605188) (lf 783705503086903312) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26941189349391) (lf 1116987273641361452) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206729) (lf 1071947981517602854) (lf 15101206729) (lf 15101206729)) (lf 3227955)) (node (node (lf 1220629) (lf 7600770210677578252312) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 954876376337989684) (lf 29140480991253) (lf 29140480991253)) (node (lf 614427) (lf 8781442906086034505770) (lf 614427) (lf 614427)) (lf 3309933)) (node (node (lf 1279072873654419468) (lf 927836086473162780) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 34638307647519) (lf 6272523563778688778248) (lf 34638307647519) (lf 34638307647519)) (lf 128108608430249) (lf 102265520603164))) (node (node (node (lf 13355786375) (lf 878304194132918326) (lf 13355786375) (lf 13355786375)) (node (lf 15637749927) (lf 8265006123018195828766) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 8560036925811680657422) (lf 1663051) (lf 1663051)) (lf 3350935)) (node (node (lf 87420906365067) (lf 7084324422609508073488) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221931) (lf 9150485875051465343020) (lf 131403519221931) (lf 131403519221931)) (node (lf 972894631594852500) (lf 855781796473192498) (lf 972894631594852500) (lf 972894631594852500)) (lf 3473729)) (node (node (lf 116558434312338) (lf 7600842268271616311320) (lf 116558434312338) (lf 116558434312338)) (node (lf 12282290327) (lf 9150512902146787754038) (lf 12282290327) (lf 12282290327)) (node (lf 15101198496) (lf 855781792983531570) (lf 15101198496) (lf 15101198496)) (lf 3416479)) (node (node (lf 88521357598865) (lf 116553870114844) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819226783) (lf 6272631650169745866760) (lf 12819226783) (lf 12819226783)) (lf 1639370194860933164) (lf 837759151492251678))) (node (node (node (lf 79791760605869319544422404) (lf 1008908582051905594) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 8264925063722461151272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523106831) (lf 87970863218708) (lf 44535523106831) (lf 44535523106831)) (lf 3424537)) (node (node (lf 44531361898505) (lf 9150404794865009737744) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 7822257252446690033710) (lf 26941189365777) (lf 26941189365777)) (node (lf 2023623) (lf 6567806592340562624548) (lf 2023623) (lf 2023623)) (lf 3539279)) (node (node (lf 6715326495144419672198) (lf 8264979098121896673304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136351657033880) (lf 7822347334334842257472) (lf 136351657033880) (lf 136351657033880)) (lf 1876069) (lf 107212584484888)) (node (node (lf 319523) (lf 1116998268757737500) (lf 319523) (lf 319523)) (node (lf 11953868501719538221060) (lf 8560090965708674318344) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16040927441) (lf 864783498371137576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783720904101576748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1117005965339246620) (lf 1400995) (lf 1400995)) (node (lf 13490495621) (lf 6051198665889813790732) (lf 13490495621) (lf 13490495621)) (lf 15973810352)) (node (node (lf 92918464454789) (lf 900827140743299136) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695816810658) (lf 6863008542915004121128) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644899552838074382) (lf 738671709997269012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3391773)) (node (node (lf 10035389090457605750796) (lf 7600923328666862616592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416572945) (lf 8265006131814288850990) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288981) (lf 6567833613938326896676) (lf 6510288981) (lf 6510288981)) (lf 3490133)) (node (node (lf 1261056275853262856) (lf 7822347312344609701912) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 67623924949035) (lf 9150512912042392404040) (lf 67623924949035) (lf 67623924949035)) (lf 7315693605) (lf 878297595049787416))) (node (node (node (lf 1089541) (lf 95668450787374) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 783713200071098398) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 747674511205515276) (lf 40136939708425) (lf 40136939708425)) (lf 2040055)) (node (node (lf 10403029131) (lf 1117005970372755534) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 7379481350381815316524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 936838893184614436) (lf 1712335) (lf 1712335)) (lf 3211559)) (node (node (lf 7674638247921714299016) (lf 864774695634042904) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 927843783054671924) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 7010564480006927826982) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 10671579283) (lf 774711497837576220) (lf 10671579283) (lf 10671579283)) (node (lf 12886425772) (lf 116010423418930) (lf 12886425772) (lf 12886425772)) (lf 16040911047) (lf 1116982327987077144))) (node (node (node (lf 11074183301) (lf 116559171977268) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 7084369466302363254814) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 747685508603494414) (lf 128106595147913) (lf 128106595147913)) (lf 2015422)) (node (node (lf 11610988677) (lf 1116971880478375952) (lf 11610988677) (lf 11610988677)) (node (lf 34637904994319) (lf 8264961094718503436332) (lf 34637904994319) (lf 34637904994319)) (node (lf 1745107) (lf 936842191719497770) (lf 1745107) (lf 1745107)) (lf 3522869)) (node (node (lf 29139004497941) (lf 6420241640352802766872) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 1117015860944044084) (lf 34638307680295) (lf 34638307680295)) (node (lf 14094516378) (lf 855777394937020458) (lf 14094516378) (lf 14094516378)) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 819750793317302300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691307167) (lf 7674485120582419595272) (lf 106115691307167) (lf 106115691307167)) (lf 15638012073) (lf 113262784528412))) (node (node (node (lf 7305658333200028598407) (lf 954870335600754742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749925) (lf 6420241649148895789096) (lf 15637749925) (lf 15637749925)) (node (lf 15772278987) (lf 7010564466812788293646) (lf 15772278987) (lf 15772278987)) (lf 3293453)) (node (node (lf 113810124972175) (lf 8264925050528321617936) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971431) (lf 837765192095268910) (lf 131403384971431) (lf 131403384971431)) (node (lf 679959) (lf 1044939577892864062) (lf 679959) (lf 679959)) (lf 3195205)) (node (node (lf 2080579607) (lf 864774695634239512) (lf 2080579607) (lf 2080579607)) (node (lf 16711688375) (lf 7600923351756606799930) (lf 16711688375) (lf 16711688375)) (lf 1892581) (lf 864780748316999696)) (node (node (lf 123708011454623) (lf 954863182198259740) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575601) (lf 6494001586253917896712) (lf 12953575601) (lf 12953575601)) (lf 13503516619794991923246) (lf 954852741804097566)))) (node (node (node (node (lf 1335429) (lf 819749701120606252) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 6346436652957855711262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 747685508469276684) (lf 1630279) (lf 1630279)) (lf 1990771)) (node (node (lf 110512261177481) (lf 954870336271843392) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 7084387486198430908456) (lf 1417261) (lf 1417261)) (node (lf 936862535504150670) (lf 7674611227969055965204) (lf 936862535504150670) (lf 936862535504150670)) (lf 3408159)) (node (node (lf 97316511015053) (lf 8265042144118633463824) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702701) (lf 8265069182209072152622) (lf 11879702701) (lf 11879702701)) (node (lf 8120967257) (lf 7010564478907416199204) (lf 8120967257) (lf 8120967257)) (lf 3424599)) (node (node (lf 10805780629) (lf 9150593950447406153752) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 9150593983432754987092) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638241445) (lf 107212584681496))) (node (node (node (lf 2483134469) (lf 864786796906020910) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 7822203200455068467230) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852101) (lf 8560054939110678544396) (lf 48933703852101) (lf 48933703852101)) (lf 2023607)) (node (node (lf 11476885643) (lf 1117015865977405536) (lf 11476885643) (lf 11476885643)) (node (lf 11879686309) (lf 9150368781461153497132) (lf 11879686309) (lf 11879686309)) (node (lf 123709085573265) (lf 765703206855852070) (lf 123709085573265) (lf 123709085573265)) (lf 3195179)) (node (node (lf 1204243) (lf 1116976278524887064) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 900825483422728244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761939) (lf 8781532975879558823974) (lf 761939) (lf 761939)) (lf 3211625)) (node (node (lf 12550627467) (lf 1008898681950502940) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 950356289404665892) (lf 35738356244511) (lf 35738356244511)) (lf 1908841) (lf 94568939094044))) (node (node (node (lf 1006706695) (lf 123151745310772) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 7084387480700872769566) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 855771899660582926) (lf 128107668906121) (lf 128107668906121)) (lf 8120967233)) (node (node (lf 43432789811215) (lf 7822131135164449013776) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049810471) (lf 9150422824656682041388) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 801737501433020464) (lf 1744981) (lf 1744981)) (lf 3506487)) (node (node (lf 46732801122309) (lf 7084324427007554584600) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503480342) (lf 9150422830154240180278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794719) (lf 7674647272159237783600) (lf 794719) (lf 794719)) (lf 3424633)) (node (node (lf 105014166282383) (lf 954858784151683100) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911309471) (lf 738678308946083848) (lf 105015911309471) (lf 105015911309471)) (lf 7449960491) (lf 123158389325852))) (node (node (node (lf 22541666230281) (lf 1116999922186387510) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 7084324435803647606824) (lf 15637749897) (lf 15637749897)) (node (lf 14027366541) (lf 747685509006147604) (lf 14027366541) (lf 14027366541)) (lf 3326223)) (node (node (lf 7600842263877932630150) (lf 864770297587728400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1116988373152989230) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777875) (lf 1044949473497514064) (lf 1777875) (lf 1777875)) (lf 3162439)) (node (node (lf 10268893331) (lf 1116976278525083672) (lf 10268893331) (lf 10268893331)) (node (lf 12953395353) (lf 8265042167208377647162) (lf 12953395353) (lf 12953395353)) (lf 1892515) (lf 1008895936393117712)) (node (node (lf 123708011454609) (lf 954865381221548060) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581233) (lf 6494019600652427411464) (lf 1581233) (lf 1581233)) (lf 1958095) (lf 1116999920575774750)))) (node (node (node (node (lf 1335431) (lf 864785697394393132) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 8264898036627138740254) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217785703672605851654) (lf 1044923083876270092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040051)) (node (node (lf 7379454313395251101828) (lf 1116999922857476160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 7822284270745919422504) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 8560145015501272629268) (lf 1712209) (lf 1712209)) (lf 3522847)) (node (node (lf 114909770817679) (lf 9150539902853831098384) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879702673) (lf 9150593962542034059310) (lf 11879702673) (lf 11879702673)) (node (lf 8120901657) (lf 936838889694953508) (lf 8120901657) (lf 8120901657)) (lf 3359067)) (node (node (lf 14563877001) (lf 86864908501020) (lf 14563877001) (lf 14563877001)) (node (lf 12550824107) (lf 950373880517230612) (lf 12550824107) (lf 12550824107)) (lf 7449944167) (lf 878304192119652376))) (node (node (node (lf 4630814725) (lf 1116988376039227438) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 837756396002246686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 8560081960708442816524) (lf 57729796874249) (lf 57729796874249)) (lf 2040055)) (node (node (lf 15944059559941) (lf 7822104113566684741648) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 927836086473228332) (lf 1433647) (lf 1433647)) (node (lf 1843409) (lf 882796797167697958) (lf 1843409) (lf 1843409)) (lf 3359023)) (node (node (lf 12013707411) (lf 6715326495137909162008) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 1116998268757737524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 680011) (lf 7231916403891613597738) (lf 680011) (lf 680011)) (lf 3178861)) (node (node (lf 1279072873654468628) (lf 837764092583575580) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 34638576148527) (lf 855780692599488560) (lf 34638576148527) (lf 34638576148527)) (lf 13282196222757368004648) (lf 13086654492))) (node (node (node (lf 9597689991) (lf 136347495456820) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 7379562407478526738462) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 1071944681774759950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3260675)) (node (node (lf 43433863667727) (lf 8264898028930557345808) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 8265006130714777223212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544200348022960848916) (lf 1044931881311469616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3375425)) (node (node (lf 117108257235077) (lf 783709901536215064) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292327) (lf 8265042165009354391606) (lf 12819292327) (lf 12819292327)) (node (lf 12986944728738600517712) (lf 882802291236175920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539321)) (node (node (lf 855771900802187406) (lf 102258474123292) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 105015642808479) (lf 855771899257929736) (lf 105015642808479) (lf 105015642808479)) (lf 130857655943338) (lf 878296495940796446))) (node (node (node (lf 79790579942186610048679940) (lf 927848738104918074) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827026571307) (lf 8264916056523206393896) (lf 58827026571307) (lf 58827026571307)) (node (lf 13557596300) (lf 855771900063236116) (lf 13557596300) (lf 13557596300)) (lf 3277077)) (node (node (lf 1187857) (lf 7084369458605781860368) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8264961095818015064110) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 6567788577942053109796) (lf 1728711) (lf 1728711)) (lf 3359055)) (node (node (lf 10671546515) (lf 9150404799263056248856) (lf 10671546515) (lf 10671546515)) (node (lf 105565331456152) (lf 9150539925943575281722) (lf 105565331456152) (lf 105565331456152)) (lf 1990819) (lf 83565232750616)) (node (node (lf 1008911880453079184) (lf 927847081589604380) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630403) (lf 7674638242969750470664) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 819747502097350696)))) (node (node (node (node (lf 1597579) (lf 1008900885470511148) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 7379472335485979164702) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 6567779557548658819084) (lf 15503777927) (lf 15503777927)) (lf 1876181)) (node (node (lf 1006739467) (lf 954876383787122766) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 783720896652492844) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 792723705108496420) (lf 53331750363153) (lf 53331750363153)) (lf 3260709)) (node (node (lf 97317584773261) (lf 783709901133414424) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953460905) (lf 1008906378532012084) (lf 12953460905) (lf 12953460905)) (node (lf 14564368537) (lf 765703203366191142) (lf 14564368537) (lf 14564368537)) (lf 3408225)) (node (node (lf 3959660571) (lf 927828389891653660) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 116009886548010) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040927463) (lf 954852741401444376))) (node (node (node (lf 13221568645) (lf 107214866432052) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 954849988058710046) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 1044912086612508684) (lf 128106595147973) (lf 128106595147973)) (lf 16712016089)) (node (node (lf 9731940491) (lf 864770297587531792) (lf 9731940491) (lf 9731940491)) (node (lf 61026184060971) (lf 6863008545114027376684) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085524113) (lf 792727003643379754) (lf 123709085524113) (lf 123709085524113)) (lf 3375413)) (node (node (lf 15944596496403) (lf 7822131139562495524888) (lf 15944596496403) (lf 15944596496403)) (node (lf 169328347856932) (lf 1008919572671742004) (lf 169328347856932) (lf 169328347856932)) (node (lf 1007643) (lf 7010564482205951082538) (lf 1007643) (lf 1007643)) (lf 3342701)) (node (node (lf 1302559) (lf 954857684640038940) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 6493884492663606050824) (lf 106115691405487) (lf 106115691405487)) (lf 15638241449) (lf 107214866432028))) (node (node (node (lf 11208351879) (lf 864791194952532022) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 9150449838557864919070) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 8781397854696597929998) (lf 5302214667) (lf 5302214667)) (lf 3547567)) (node (node (lf 87420906365063) (lf 8264916043329066860560) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155303) (lf 8265096202707324796972) (lf 105015240155303) (lf 105015240155303)) (node (lf 778329) (lf 1044932980823097394) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 954846693886673028) (lf 7822203197156533583896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577388711) (lf 8265096208204882935862) (lf 16577388711) (lf 16577388711)) (node (lf 876647) (lf 936846586276347954) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 106113677910169) (lf 123151745187868) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084410014100092207262) (lf 6493992579054663139336) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1639370194860933164) (lf 878304192522305566))) (node (node (node (lf 92919001325703) (lf 1008913531397734458) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884532267569981440010) (lf 819747494782468136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028331806735) (lf 1071944682177413140) (lf 61028331806735) (lf 61028331806735)) (lf 3473689)) (node (node (lf 44533509398543) (lf 7084387473004291375120) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622121) (lf 8264979110216524578862) (lf 35737416622121) (lf 35737416622121)) (node (lf 1630359) (lf 7010528450110397169700) (lf 1630359) (lf 1630359)) (lf 3244369)) (node (node (lf 1253401) (lf 9150422813661565763608) (lf 1253401) (lf 1253401)) (node (lf 1116998272919339160) (lf 9150512907644345892928) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 7315726437) (lf 878288798956634136)) (node (node (lf 352291) (lf 1008916274136809500) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 7674728314962298044424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040927409) (lf 954855490918711336))))) (node (node (node (node (node (lf 1106053) (lf 878297596391964716) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 1008922871206674460) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 6493920523659648335884) (lf 117111478853765) (lf 117111478853765)) (lf 130857454665904)) (node (node (lf 110512261111941) (lf 927847087293972544) (lf 110512261111941) (lf 110512261111941)) (node (lf 8633859947400709554314) (lf 7822239234749645635624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967695) (lf 6567788569145960087572) (lf 131405666967695) (lf 131405666967695)) (lf 3440925)) (node (node (lf 10035389090457605750792) (lf 7822284257551779889168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132681343016) (lf 9150449847353957941294) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120901717) (lf 7674638258362913259556) (lf 8120901717) (lf 8120901717)) (lf 3539285)) (node (node (lf 1261056275853246472) (lf 9150512885654113337368) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11584834533905444192282) (lf 8265096218100487585864) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6778560549) (lf 83566373658648))) (node (node (node (lf 872488965) (lf 819750800632234030) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 6715398556030482104350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 6494019602851450667020) (lf 57729796874311) (lf 57729796874311)) (lf 16712130743)) (node (node (lf 11476770955) (lf 1008922875703066708) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 7600842279266732589100) (lf 11611234469) (lf 11611234469)) (node (lf 14027448465) (lf 1044925284241702948) (lf 14027448465) (lf 14027448465)) (lf 3326247)) (node (node (lf 7674638256168252850316) (lf 927825091356753944) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 32439284441139) (lf 954865381221548084) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564270233) (lf 8560090982201348735014) (lf 14564270233) (lf 14564270233)) (lf 3539297)) (node (node (lf 10671579275) (lf 837761893560287260) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 104464342736958) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 1116999920173121560))) (node (node (node (lf 13221798021) (lf 116561319460916) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 7822239229252087496734) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906181) (lf 765699907113009166) (lf 128107668906181) (lf 128107668906181)) (lf 1949886)) (node (node (lf 774698310208405636) (lf 711647909451644944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060943) (lf 9150404810258172526636) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 1044928582776586282) (lf 1728707) (lf 1728707)) (lf 3359031)) (node (node (lf 46731190542357) (lf 774702702281457688) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437260579116744491030) (lf 7084387493895012302902) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321749) (lf 882798992701292586) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 10551960982613777367054) (lf 837765192095219740) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 720657313366704136) (lf 12953575599) (lf 12953575599)) (lf 9150634525732254580904) (lf 116559171977244))) (node (node (node (lf 1122313) (lf 1008906383028650038) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 774711498374479912) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 7674647253467540111374) (lf 15772246155) (lf 15772246155)) (lf 3326221)) (node (node (lf 113811198713999) (lf 9150368766067990708240) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746027) (lf 864786790262145070) (lf 131404458746027) (lf 131404458746027)) (node (lf 581655) (lf 104464342941758) (lf 581655) (lf 581655)) (lf 3227973)) (node (node (lf 3691192343) (lf 927825091356950552) (lf 3691192343) (lf 3691192343)) (node (lf 12282306713) (lf 7822284280641524072506) (lf 12282306713) (lf 12282306713)) (lf 1925349) (lf 878307490117713936)) (node (node (lf 106113677861009) (lf 1008906378532012060) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575585) (lf 6567788562548890320904) (lf 12953575585) (lf 12953575585)) (lf 1648378493627121710) (lf 1008895937332641822)))) (node (node (node (node (lf 1597573) (lf 878301994438541356) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 756691602306826270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 765699906978791436) (lf 5302198343) (lf 5302198343)) (lf 2023667)) (node (node (lf 110512261243017) (lf 1008911880586788928) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131685) (lf 7822257249148155150376) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416656526) (lf 765693307761541140) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3440927)) (node (node (lf 114908697059469) (lf 9150485859658302554128) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524493969) (lf 9150512897748741242926) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510288921) (lf 7674647265562168016932) (lf 6510288921) (lf 6510288921)) (lf 3473751)) (node (node (lf 10268876937) (lf 756691601501437980) (lf 10268876937) (lf 10268876937)) (node (lf 12819325107) (lf 950349690724188172) (lf 12819325107) (lf 12819325107)) (lf 1876165) (lf 819744752580083736))) (node (node (node (lf 4630618117) (lf 954858789453594670) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8264925058224903012382) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 765688909715030028) (lf 57729796874309) (lf 57729796874309)) (lf 16577781943)) (node (node (lf 13624500363) (lf 684626310076760080) (lf 13624500363) (lf 13624500363)) (node (lf 11879686285) (lf 819749693805723692) (lf 11879686285) (lf 11879686285)) (node (lf 14027448465) (lf 792724804620124198) (lf 14027448465) (lf 14027448465)) (lf 3244331)) (node (node (lf 3422724115) (lf 6346391613663047041048) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 927847081589604404) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 761931) (lf 8781695105466144456742) (lf 761931) (lf 761931)) (lf 3228009)) (node (node (lf 837756402512576650) (lf 783720896249823260) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211759) (lf 950373881590972452) (lf 35738356211759) (lf 35738356211759)) (lf 66527500738633) (lf 107213926793244))) (node (node (node (lf 2617319431) (lf 123158389325876) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331929608) (lf 7822257243650597011486) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8560262142083443769540) (lf 936836692953399310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 25770590272)) (node (node (lf 43433863553039) (lf 8264852992934283558928) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743823) (lf 7379562415175108132908) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544200349672429731908) (lf 855780696961564720) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3359035)) (node (node (lf 83418980840614172431630340) (lf 7822194189957278826520) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292339) (lf 7822284278442500816950) (lf 12819292339) (lf 12819292339)) (node (lf 778319) (lf 801737497943359536) (lf 778319) (lf 778319)) (lf 3449251)) (node (node (lf 105014032031887) (lf 1008901980485435420) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325111) (lf 765699906710355976) (lf 12819325111) (lf 12819325111)) (lf 16040943819) (lf 136350381572124))) (node (node (node (lf 40133852274697) (lf 864793393975787578) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 7379472340983537303592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13960298692) (lf 765699907515662356) (lf 13960298692) (lf 13960298692)) (lf 3440913)) (node (node (lf 7600842271574581174410) (lf 954842291477315600) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7010555477762724118670) (lf 6863008546213539004462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777863) (lf 127554087125096) (lf 1777863) (lf 1777863)) (lf 3342663)) (node (node (lf 10671562903) (lf 7084369463003828371480) (lf 10671562903) (lf 10671562903)) (node (lf 16711688361) (lf 9150485882748046737466) (lf 16711688361) (lf 16711688361)) (lf 1990891) (lf 1008913528579162128)) (node (node (lf 864779649745617040) (lf 1008908577555300380) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1581217) (lf 7674611221371986198536) (lf 1581217) (lf 1581217)) (lf 1958063) (lf 774711505823563816)))) (node (node (node (node (lf 1597575) (lf 878307491996762156) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102818) (lf 6420241643651337650206) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893181639) (lf 87970326347788) (lf 13893181639) (lf 13893181639)) (lf 1990869)) (node (node (lf 7379454317793297612932) (lf 1008916280780783688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 9150449844055423057960) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 936830093601931284) (lf 53331750412361) (lf 53331750412361)) (lf 3178789)) (node (node (lf 88520417976457) (lf 9150593946049359642640) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879686313) (lf 837769590141796404) (lf 11879686313) (lf 11879686313)) (node (lf 15101272277) (lf 6494019617145101828134) (lf 15101272277) (lf 15101272277)) (lf 3539291)) (node (node (lf 7969714099905612644488) (lf 819741997224149020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824091) (lf 90170691575844) (lf 12550824091) (lf 12550824091)) (lf 7986815079) (lf 864780748853870616))) (node (node (node (lf 9463472261) (lf 100066497314868) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 864777994169122846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 792710507479302156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16712130793)) (node (node (lf 24740957921293) (lf 9150269686876188377104) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349415) (lf 954857684640104492) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206673) (lf 936839992696242214) (lf 15101206673) (lf 15101206673)) (lf 3211569)) (node (node (lf 12013756563) (lf 6862900447727854010392) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 1008916274136809524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679963) (lf 8560081977201117233194) (lf 679963) (lf 679963)) (lf 3195245)) (node (node (lf 1279072873654468620) (lf 864785690750451740) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 34638576148511) (lf 950373882530496562) (lf 34638576148511) (lf 34638576148511)) (lf 13282128667113555558440) (lf 100066497314844))) (node (node (node (lf 10134560903) (lf 136352529055796) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 7600923336363444011038) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 6125057700878335901710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3293443)) (node (node (lf 81604190059559036492267526) (lf 6420241635954756255760) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 9150449846254446313516) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564368581) (lf 96767761547312) (lf 14564368581) (lf 14564368581)) (lf 3408193)) (node (node (lf 83572884127876) (lf 6715398552731947221016) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819292311) (lf 9150485880549023481910) (lf 12819292311) (lf 12819292311)) (node (lf 15101264080) (lf 1044931877821808688) (lf 15101264080) (lf 15101264080)) (lf 3187075)) (node (node (lf 855771900802154638) (lf 105557411659804) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292335) (lf 936836692550746120) (lf 12819292335) (lf 12819292335)) (lf 200118431989860) (lf 89620801290270))) (node (node (node (lf 79791760533807327459983364) (lf 954865386523361338) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 9150359772062875484200) (lf 58827831894059) (lf 58827831894059)) (node (lf 13960249484) (lf 882793497827508244) (lf 13960249484) (lf 13960249484)) (lf 3375385)) (node (node (lf 9346855575561) (lf 7822239221555506102288) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365801) (lf 9150404811357684154414) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 3440975)) (node (node (lf 10671546503) (lf 7084387477402337886232) (lf 10671546503) (lf 10671546503)) (node (lf 136352328237224) (lf 9150593969139103825978) (lf 136352328237224) (lf 136352328237224)) (lf 1597603) (lf 89620398440472)) (node (node (lf 1008911880453030032) (lf 954868679756480540) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663171) (lf 8560081958509419560968) (lf 1663171) (lf 1663171)) (lf 16040911023) (lf 837761900606865448)))) (node (node (node (node (lf 1335443) (lf 1008913530458210348) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7822194193255813709854) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 738667311950757900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136355684057300)) (node (node (lf 2885787659) (lf 1008919577168183374) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 6715398563727063498796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252492816) (lf 801730904363253796) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3309861)) (node (node (lf 114909770817677) (lf 83566373601304) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879653521) (lf 1116992771199516724) (lf 11879653521) (lf 11879653521)) (node (lf 15101272265) (lf 6567833615037838524454) (lf 15101272265) (lf 15101272265)) (lf 3440993)) (node (node (lf 2080595987) (lf 954849988058529820) (lf 2080595987) (lf 2080595987)) (node (lf 1581243) (lf 96767761342512) (lf 1581243) (lf 1581243)) (lf 16577798375) (lf 954870333587488792))) (node (node (node (lf 10000375941) (lf 105564055535668) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1008893184392462366) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 720657313769357326) (lf 110514274869385) (lf 110514274869385)) (lf 8255266875)) (node (node (lf 11610988683) (lf 927820693310242832) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994343) (lf 7084369473998944649260) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027399313) (lf 801734202898137130) (lf 14027399313) (lf 14027399313)) (lf 3391797)) (node (node (lf 46731190509587) (lf 8264852997332330070040) (lf 46731190509587) (lf 46731190509587)) (node (lf 169328347856916) (lf 1117005965339246644) (lf 169328347856916) (lf 169328347856916)) (node (lf 104576584825608356753915930) (lf 7674647268860702900266) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162479)) (node (node (lf 34636696838159) (lf 1008900880973791260) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691405471) (lf 7674476113383164837896) (lf 106115691405471) (lf 106115691405471)) (lf 128108474212521) (lf 105564055535644))) (node (node (node (lf 13355835527) (lf 878307492667850806) (lf 13355835527) (lf 13355835527)) (node (lf 11879653541) (lf 8265096195010743402526) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 6567806580245934718990) (lf 1695947) (lf 1695947)) (lf 3178761)) (node (node (lf 96216999387271) (lf 9150359758868735950864) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 9150539918246993887276) (lf 97318524477583) (lf 97318524477583)) (node (lf 729159) (lf 97867273175090) (lf 729159) (lf 729159)) (lf 3522881)) (node (node (lf 116558232961156) (lf 9150368770466037219352) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 942183) (lf 3244417)) (node (node (lf 123705863954585) (lf 136347495333916) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 7674584199774221926408) (lf 1581121) (lf 1581121)) (lf 200118431940652) (lf 864780749256523806))) (node (node (node (lf 110511187370119) (lf 1116994973108994106) (lf 110511187370119) (lf 110511187370119)) (node (lf 129204361732267) (lf 864783491727261736) (lf 129204361732267) (lf 129204361732267)) (node (lf 100948774286038799349235726) (lf 6272631656766815633428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3490073)) (node (node (lf 26939175837705) (lf 7822257235954015617040) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189333009) (lf 9150422825756193669166) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023575) (lf 7674611236765148987428) (lf 2023575) (lf 2023575)) (lf 3375445)) (node (node (lf 1261021641035644936) (lf 7822284261949826400280) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136352328122520) (lf 8265096213702441074752) (lf 136352328122520) (lf 136352328122520)) (lf 7047258181) (lf 774708756306296856)) (node (node (lf 417827) (lf 1117002666804314140) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 936823496532164616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040730801) (lf 1008898686447255592))))) (node (node (node (node (node (lf 1138821) (lf 94568939159596) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1117009263874179100) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 666609717912698892) (lf 14295801989) (lf 14295801989)) (lf 15973613744)) (node (node (lf 92919001391241) (lf 927848738507571264) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 8264961092519480180776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 6494019607249497178132) (lf 131405532684431) (lf 131405532684431)) (lf 3522845)) (node (node (lf 79724190736521) (lf 8265006115321614434320) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215908654132547092496) (lf 8265042160611307880494) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5973385241) (lf 8560081973902582349860) (lf 5973385241) (lf 5973385241)) (lf 3359063)) (node (node (lf 10268893333) (lf 8265096191712208519192) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 8265096221399022469198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1908965) (lf 89620398637080))) (node (node (node (lf 2483101701) (lf 878301994572759086) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 6862972508620426952734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 6567806579146423091212) (lf 44535120453641) (lf 44535120453641)) (lf 2023667)) (node (node (lf 13624254603) (lf 1008922877850550356) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7822203208151649861676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 90170691780644) (lf 14027448521) (lf 14027448521)) (lf 3457321)) (node (node (lf 7674638256168252850312) (lf 954846689523630104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 63225610018867) (lf 1008908577555300404) (lf 63225610018867) (lf 63225610018867)) (node (lf 16711884953) (lf 801732000385220646) (lf 16711884953) (lf 16711884953)) (lf 3309923)) (node (node (lf 12550660251) (lf 864783491727163420) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 104464342835262) (lf 35738356244535) (lf 35738356244535)) (lf 16577781927) (lf 89620801110044))) (node (node (node (lf 7231862348606289805445) (lf 123151745187875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 8264961087021922041886) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 792721504877281294) (lf 128106595131529) (lf 128106595131529)) (lf 16510730430)) (node (node (lf 1171471) (lf 6862900443329807499280) (lf 1171471) (lf 1171471)) (node (lf 34637770743847) (lf 7084387488397454164012) (lf 34637770743847) (lf 34637770743847)) (node (lf 1990867) (lf 93469226663978) (lf 1990867) (lf 1990867)) (lf 3408183)) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 7822257256844736544822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321693) (lf 1044928579286925354) (lf 6510321693) (lf 6510321693)) (lf 3375481)) (node (node (lf 86441664369572064459407374) (lf 864786790262095900) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 6272559592575707807752) (lf 12953575583) (lf 12953575583)) (lf 7449976939) (lf 116561319460892))) (node (node (node (lf 13745036271623) (lf 1008913531129298998) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879653513) (lf 6715389554328785485864) (lf 11879653513) (lf 11879653513)) (node (lf 14027415693) (lf 801718806245687310) (lf 14027415693) (lf 14027415693)) (lf 3211535)) (node (node (lf 6420178585566483398790) (lf 819734300642934800) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 954858784151732270) (lf 131403384971407) (lf 131403384971407)) (node (lf 974871) (lf 1071961175657136190) (lf 974871) (lf 974871)) (lf 3293509)) (node (node (lf 3691241495) (lf 954846689523826712) (lf 3691241495) (lf 3691241495)) (node (lf 16711606441) (lf 8265006138411358617658) (lf 16711606441) (lf 16711606441)) (lf 1876131) (lf 954852740864573456)) (node (node (lf 123705863905425) (lf 1116992771199516700) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575601) (lf 7674593206973476683784) (lf 12953575601) (lf 12953575601)) (lf 1958123) (lf 1008913529518686238)))) (node (node (node (node (lf 1138823) (lf 837764099630121004) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 6862945487022662680606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912860231) (lf 792721504743063564) (lf 6912860231) (lf 6912860231)) (lf 1990835)) (node (node (lf 6198790635083801870468) (lf 1008913531800387648) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 8264979106917989695528) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416623758) (lf 7674638249566820237332) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3473695)) (node (node (lf 97316511015049) (lf 9150512881256066826256) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702697) (lf 8265096203806836424750) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 801730900873592868) (lf 8120901705) (lf 8120901705)) (lf 3490135)) (node (node (lf 14563877013) (lf 774706000279355420) (lf 14563877013) (lf 14563877013)) (node (lf 12819325099) (lf 116009215361044) (lf 12819325099) (lf 12819325099)) (lf 1876133) (lf 878301993096364056))) (node (node (node (lf 2483200005) (lf 1008901984982138926) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 9150368773764572102686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 6567833600744187363340) (lf 44535120437257) (lf 44535120437257)) (lf 2039929)) (node (node (lf 1155085) (lf 684626311687372816) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 864785690750517292) (lf 11611185293) (lf 11611185293)) (node (lf 1712329) (lf 801732003874881574) (lf 1712329) (lf 1712329)) (lf 3309867)) (node (node (lf 10134659219) (lf 6420178589958019465240) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 954868679756480564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1007709) (lf 6567833617236861780010) (lf 1007709) (lf 1007709)) (lf 3309929)) (node (node (lf 1279038238836817932) (lf 94561490010140) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 116009483468836) (lf 35738356211743) (lf 35738356211743)) (lf 66527500509225) (lf 95668450738204))) (node (node (node (lf 4764803079) (lf 136347495333923) (lf 4764803079) (lf 4764803079)) (node (lf 11342766245) (lf 8264979101420431556638) (lf 11342766245) (lf 11342766245)) (node (lf 7969930299079227113608) (lf 1044923084010487822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3162371)) (node (node (lf 25840603750411) (lf 9150296708473952649232) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810447) (lf 7600923344060025405484) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544200349672429731860) (lf 882802294725836848) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3391803)) (node (node (lf 83418980840616371454885892) (lf 8264916047727113371672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282388647) (lf 8265006136212335362102) (lf 12282388647) (lf 12282388647)) (node (lf 778271) (lf 8781451916583824146480) (lf 778271) (lf 778271)) (lf 3473785)) (node (node (lf 720663361889681550) (lf 1116988373152940060) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325103) (lf 792721504474628104) (lf 12819325103) (lf 12819325103)) (lf 16040943787) (lf 136352529055772))) (node (node (node (lf 40134926016521) (lf 878307492936286266) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 7600833269868454576168) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 792721505279934484) (lf 114362766885004) (lf 114362766885004)) (lf 3457297)) (node (node (lf 7600842271574581174406) (lf 1008885487811067920) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 7084369475098456277038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2023641) (lf 6272640672762163413028) (lf 2023641) (lf 2023641)) (lf 3424585)) (node (node (lf 10268893319) (lf 7822239225953552613400) (lf 10268893319) (lf 10268893319)) (node (lf 16711688345) (lf 9150512904345811009594) (lf 16711688345) (lf 16711688345)) (lf 1925315) (lf 1116982327450206224)) (node (node (lf 1008894837821472912) (lf 1116994970222805020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 565315) (lf 765686710691774472) (lf 565315) (lf 565315)) (lf 16040714415) (lf 878296496611885096)))) (node (node (node (node (lf 1204363) (lf 954857689941966892) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 774706000816341022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (lf 2040037)) (node (node (lf 7379454317793767399558) (lf 1117002671837872200) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 8265096200508301541416) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523123217) (lf 747687708834709540) (lf 44535523123217) (lf 44535523123217)) (lf 3195173)) (node (node (lf 97316510998665) (lf 711652306021744664) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 864791188308672564) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 6567806593440074252326) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 1269787) (lf 864777994168942620) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 116009483894820) (lf 12550758555) (lf 12550758555)) (lf 7047274567) (lf 878307490654584856))) (node (node (node (lf 10000343173) (lf 107214597963828) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 900806791724957726) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 801717706734059532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2040041)) (node (node (lf 9887652990688889487364) (lf 774698303697944592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994347) (lf 1008900880973856812) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712273) (lf 91270203408422) (lf 1712273) (lf 1712273)) (lf 3162419)) (node (node (lf 7748434236364146507923) (lf 7084261376612771282968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1117002666804314164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1007691) (lf 792727000153718826) (lf 1007691) (lf 1007691)) (lf 3244397)) (node (node (lf 10478164980977407000588) (lf 900814488306286620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576082975) (lf 720652915320127496) (lf 34638576082975) (lf 34638576082975)) (lf 15638257833) (lf 107214597963804))) (node (node (node (lf 11208302727) (lf 837769597188259894) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 7822284265248361283614) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443753096) (lf 6567788565847425204238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3326211)) (node (node (lf 81605370723237347941498886) (lf 6715389541134645952528) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 8265042159511796252716) (lf 105015240155307) (lf 105015240155307)) (node (lf 14295802005) (lf 1071953479075741744) (lf 14295802005) (lf 14295802005)) (lf 3440961)) (node (node (lf 954846693886673028) (lf 6862972505321892069400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454263) (lf 8265069186607118663734) (lf 16577454263) (lf 16577454263)) (node (lf 15101264032) (lf 7231979458684443410482) (lf 15101264032) (lf 15101264032)) (lf 3219847)) (node (node (lf 855771350710796430) (lf 113254932578332) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 6125057697579801018376) (lf 12819292319) (lf 12819292319)) (lf 1639370194860933164) (lf 107212987334686))) (node (node (node (lf 79791760605864921497911300) (lf 954870335869190202) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267570048622626) (lf 6715398561528040243240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 936836693356052500) (lf 1695823) (lf 1695823)) (lf 3408153)) (node (node (lf 26939175854089) (lf 8264961079325340647440) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 7084387489496965791790) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728663) (lf 6494019616045590200356) (lf 1728663) (lf 1728663)) (lf 3457359)) (node (node (lf 12282224791) (lf 7822257240352062128152) (lf 12282224791) (lf 12282224791)) (node (lf 136352328237208) (lf 7822320312737077985344) (lf 136352328237208) (lf 136352328237208)) (lf 8929278100447367282850) (lf 83567380234264)) (node (node (lf 303139) (lf 1008911876090232860) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 792708308456046600) (lf 1613893) (lf 1613893)) (lf 16040714415) (lf 878304193193394216)))) (node (node (node (node (lf 1597587) (lf 1116987276527599660) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 8264916051025648255006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 6272640659568023879692) (lf 1646665) (lf 1646665)) (lf 2023543)) (node (node (lf 2885804043) (lf 1008919579315667022) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 6862972516317008347180) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 855774099891798052) (lf 14027448521) (lf 14027448521)) (lf 3326245)) (node (node (lf 114910844559501) (lf 819738698689249304) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460881) (lf 864793387331960884) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 8560081975002093977638) (lf 16711950553) (lf 16711950553)) (lf 3473761)) (node (node (lf 2080595979) (lf 1008893184392282140) (lf 2080595979) (lf 2080595979)) (node (lf 1532077) (lf 116010289201200) (lf 1532077) (lf 1532077)) (lf 15638257863) (lf 1008895936929988632))) (node (node (node (lf 11074117765) (lf 107215269134388) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1116979577059967006) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 6124985643284297842702) (lf 128107132035271) (lf 128107132035271)) (lf 16577847487)) (node (node (lf 9731940485) (lf 954842291477118992) (lf 9731940485) (lf 9731940485)) (node (lf 26941189316623) (lf 7379517379178834346028) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 855777398426681386) (lf 15101206673) (lf 15101206673)) (lf 3424565)) (node (node (lf 46732801122323) (lf 9150296712871999160344) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347742228) (lf 1008922871206674484) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728715) (lf 8560090984400371990570) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 10551960965571011592206) (lf 1116987273641295900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575611) (lf 630578721870413832) (lf 12953575611) (lf 12953575611)) (lf 16712016073) (lf 107215269134364))) (node (node (node (lf 11208417415) (lf 927848737836482614) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289445) (lf 9150539910550412492830) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925323) (lf 6567833601843698991118) (lf 1925323) (lf 1925323)) (lf 3227913)) (node (node (lf 113809185431687) (lf 7084333429808762830864) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221927) (lf 9150593961442522431532) (lf 131403519221927) (lf 131403519221927)) (node (lf 974937) (lf 882809991307231294) (lf 974937) (lf 974937)) (lf 3547567)) (node (node (lf 116558434312324) (lf 819738698689445912) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953510057) (lf 9150593966940080570422) (lf 12953510057) (lf 12953510057)) (lf 942187) (lf 89619861569552)) (node (node (lf 106113677910161) (lf 837769590141796380) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926223028272) (lf 8560027915313891016712) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 878307491057238046))) (node (node (node (lf 110512261111943) (lf 1116999922454822970) (lf 110512261111943) (lf 110512261111943)) (node (lf 129205167055019) (lf 1008898681950601256) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 6493992585651732906004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3522841)) (node (node (lf 44533509398541) (lf 8264979093723850162192) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 7600923345159537033262) (lf 35737416622097) (lf 35737416622097)) (node (lf 1108004269683425430) (lf 8560054952304818077732) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3391829)) (node (node (lf 1261056275853262868) (lf 9150449835259330035736) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1531963) (lf 9150539929242110165056) (lf 1531963) (lf 1531963)) (lf 7047258149) (lf 878296495538143256)) (node (node (lf 1351843) (lf 954876376337989660) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 8781587002582412951560) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638077617) (lf 1008913530189774888))))))
set_option maxRecDepth 524288 in
private def p21119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38da0f2c1df03ca282a0edc1db141607944688a6514e607a44a087ef14ea144c0b381990a9e19e40bf86750eb61a246af81bf074a0ee40658df30c8929960cc854f0fde29d428585471c5a13e453285530e321d6c3448d5f074a0ee46fa864494cb124c24c8e0f14dd07960b381990a9e1fbc53a81eb03ca29cc4a0850b0cf2382c0bf8a690cea0efc3ad86450d1217b46af83b914c519e60a18a6483b71fbc53a81df03c6076c4688a731282152c285854702ca0f1c321864509ea177c2f685eb14c629bc24c80cd0aa61c6438e875b0e9a1bcc33c848102fe103409c814514da36fc5384e259c4a1fbc53a8a6b0c9629cc290837a9c4b1fbc53a8a6b0c96384453943379346299c19b8a0b1c66389271bca730a4214544a08e2914e138d62a48dd89c6738cc53584ef033238b60b3854f0fde29d432183a5077e357c7168a689c6714040b387ef14ea35ac344875b0cea192c53985210a2a25045388e31828a05fa712ce25134538be22e84889c4b1fbc53a8e2514d6059c0cc854f073a29a41da8d5f1c5b1a343a686c914ca389e3108d649c4b1fbc53a864b1c490cde4d18a67066e389c53985210a2a25045388e2b82ca38a62a481451bb1389e2778deb1c4d1fb625f8558866f38a41e38e2b14d2299c3f686430c8a13f431385ed03a2298c0d183b3066e33641928a649c570f1c70fce1f0c8538a67128e278fde29d43258a6a9c4b155c5394389864a0e226b4c3d11ad1388e0578102891f12b424742158b160852710c5090936154a70fc4fd077b0ef46b446938dbe1a4a70ec68d0692386e3a686c89c3305fc70bc71d1c2b1d3433c4e138a3e384625985549c1f1174706c5eb0911382e0b283b51c1537966f286889c1714342a581a11bf60702704c6db1b9e070a703c0af03691c8639187209c0b0f5c3214e03833606ca700c1b31bff1a0c33b4dfd8332058c6e381c09bf735d40bf4df982c6376a6fbc3d9013317b43234097812e001404c4df58bda298a2fac5f30bea15da6f4c6231bd11fbe31187ed0fde37a630986171bd137ce53185f714dd37c60a28dd38982374a6f7c6230c8537b63118deb878e190a6f4c6411bcf179c2f485769bcb1d6c38c41a5834a03640e74dd98a0e13046ec4de38e42378639186da9bbf13042838163028e05fc33a86770eb61d6434486ff038214c4267422d845a0d726eec3cd1b5d376e2a783ab03420702380c74d0e013766267817f0dfe1d6433b4dd78c460efc3214dd58dfe1d643454dd3899e1c043a686850365374630986170aed373e39186909b9b360c0d946838eb21a0a6e5c6890eb61b4a6e4c1991ad6371e0d98dc58d121d6c3404dc38a1a154a6e0c1a503a1082e019820a9b7f100426c45a98a26060a2d3c5a90b4e13fa6d7c62b0c851cb610085a90e5935c61018d711b220a1233ec7230cf91ad62c4843b0b8909de0fb8381052a09da2e5c10b01890aee15d869685af029416b42dd8b4a173c6d7823484f3172c167809f04f1095616e85a104aa1ad26dec4ef0c811a660e583da87ff0fbc1ff45db8d321d1439b85da9b6b0f741ba4db3872a2fea6d4c2050c1e0cca373c7170dcd2ffe01e815497f711a42a14bf3882e00825f6c5c70bad1cb6030823283571d1439641a9835606a40104be786fe0e8a327c64f00050a9e6da82a697870f741bb46b7807e086e0ff821a854f36cc153467f8eaa1ada32dc65b0cfd1cd603084fe860b175c18282bb0e69084e0ff803f055e084a35ac05b04610aee3ab86b4854f0aec6d382a7177b163c0ff8db7043119460ff82148577163c0ff821517da2ff42e482bb03f60abc6dd8bbd17f602742c0865085772fb46d48bf317ce0ae415d805b17850aee5f68da917e607fc1598be7057608c42d28bfe9b3307fc6cc46518ca209e239dc5dd0cb3196439d46a18eaa1a826d9c1ff051636cc1094dbb83fe01142c882189b7300fc23a4db7808a11d26dacda904c6182202ec3f300ba121c2d1841c84ef172413b4db3807e2ef46d48bf3053a2ff2354c1ff0b1e183c10d80090665194635486510e6635ba6d4c2ab1b511aae3ab86aa9b630fc40228591081136be00782849b5b1ce4331c7170cc51b963a286e49b57183c19a4da984ba369e0ff858f04290b5e16b82809b4b07fc1094da383fe01142c882169b431cdc6cfc7450d3136762c1802f041d366e2e880ad050d36662c7860f066a002410d4d9783f60144164822481df1d6c34440ed81da003c0774d9591e225ac0368b369b2701342cc82249b2302b42a14d8f8e861bc25f3cbe717e60ad45f64d8d802a00142c6840897bf090411c8bde9b17147c2ab4d89894211742454445814a0a8c062443b888a10ec27f4457834a0082228c45709da114249cc2b3019224e22e6c5cd0a8524e649780cd1271361e3ac86fe9b0b151c0d885531b071a0c3ac871a9b03328412e8cce9aff302412e8c0e893f105422e849f091535f620a848e9af711742364d798b9e0a226bbc54f0a26058c0e281831aeb1a243ad86748713066c1c44d738ba2150a6b8c39701560a1a6b7c5c90bad178e2c985cb0bc535b60b981a303ad0bae17582349ad7153c0cc8d609ad3069c0e84d67874e359619283489ac70c9419e4d61875e357a294c195010e0dd226dc4c109b614a42674d5f82ce0702051c0a3014e150a6aec1f70415) (ReplayFast.packedGroup 6 0x37c2398c54b1b0917862a78dde8b27164c2f04727894e24b2391c54b1c41082e2c2820a85af0a8c16b47178b020ffa16ec20305b908fe11f8bde8e2b090c6c946df83ee36720e1c54f03850bae10082ea865b07f4196432983fa0ca2195c1fd065508960fc8224845307e4114427b83f609ea1fdc3ef07f50ff61f783fc87f30fbc1fc44d189821342107c1f7041d11f62a6847c899f130426744cd89821332269c4c109a5071e2a781c6837f153c0df41c58a9e0712241c54d090512062a6848088ff153423f420d83ee0832361c6df0d851bb639186ec8cbf1d1432f46e38eae1b8a34bc7570d2d19be3a1866e8d4f1d0c35347098e9a1c22386c74d0e951afe3a686be8d7b1d6435e46d18eb61c32366c75b0d991ace3ad86b28caf1b4432b47138da21d02388c6d10e611ba636886e88cd31c5c33446618e2e1982339c73f0ce5104e3aa84128c9f1d54327470f8eaa1cf22b0c7270ac114f638a853c8e1b1c4c29e44e98e1a13a2385c71109d11c2638584e88ddb1c3c27446eb8e1213a2209c6eb0825195e37684128007195c00146538ca6000a113c59903f2089a71dc1670383153c0e04dab8a1a154e2a585529ac3153c6b04a738a4a29ca13cc1fb04f135e61028daa97bb080c6bc421983fe0862204c3f1081104de2648136842f07fc10b4233840208ca11ac20104690a06101828084630804118422f840208ba26cc4c309b110761f9841c8513080c144428384060a0a143c203050d0a161018284854f0a9c5ee4335840a0cd2199c20506650cbe102832e8663081419843cb879638ea12ac20104a9366e1018d9a9cd315146ec4e619cc205fa70bc1bf0a7211f26e1c50d0a96060c70b8dc29ccf00d40474e658c3618546f34e638c4637da730c16515791bfe37f87590cee05f26facdf50c61396e06c80db0041392e6b48a189c1705b46b44e099c0205f26f0c54f02c607026bbc549028a380a10ac1ff04291bbe3a686ee8d231a446f083de957f378c1ef4ab38cda0f7a558c2fb14df153453746878dbe1a1a539c16d03b202240ca4a6f81a638224a0c3d914d51ae63a286b8903307843f644ab9c6e2aba082c4ab074501be037810481cb17ac320864509f218ac1ed80e5091d1f4e2d586308d9317ac071864109f2123a344c0bf004112ae3e981bb1032382c53781db0956382c3e98819037612e437884ef0a0214543648e4b14e61a244a28ab11282190403885eb1aee034c55946898332153c1ef86d30daa1d6c3ac86890dfe070455f816312991b2617d89410d92392e1d286429c93058c71ac1431c691b263648a729283394454d46c983321b246ee89408d9306642a78d6102ce1884344868d0eb61d3433a86fd0d922afc1a5894d047e16a2539ca7315711bc6378855694e7153c4a88add028615246fe466d8d061b52082ca73020a1bbc3a6866c9c1338241ef44ab90321f4c0dd81db1c1612ac56a8a6f9b16147c378c1ed0cf712fc2aa44ab9296058c0cc854f0376144c72586750cf61d6c3a186890de207041d2894b0a2629bc2558e4189de190a255c94b0aae15540f68493097612ac5668acf00e2103421c4e0b9c8a206255fc5491c1520666ee881906e525062a78abf128e01c40b18941030520663e98e5b1c92206455b8e410c322b6c2a48dc91bba2b0a40cce490fa6396c1b488191013201c4048de89033151c30c8e5f1b92052440bc819102e37a272fc80b101a37a272ec1490365357e2a78d5f074a37ba72dc813102a37a47244e598d1a395e70d834a8cab000c38b86549cab058c0bf4e53811212f40934e51879e29aa727c06b030539366ee8abd0a9e390c6af8aa1074a29aa725c163134539266ee83749c87153c1dc8d5e9c171304705492d882a38323e9c7d31c261f4c7218e45125a391e0f68a1b89661562496c7d31c862884722892d1436076a381c7230e05286e28984b9097e286c2aa80710a2a28742608549028a05f433b87590dfe133a722c5211c2119c636f86709c87384c72146f38eb61bca721ca6d06f9061601a80c482fb0614270817c94df16bc25c8acc94db077453347d394de287c53687d30fa237a2536ca6d143139060a4861915b538fe25784749c7b0f446f74e31892618226dfc4c10a0a05242a484ce94eb130c6df4a738b5e143c037840d092e10e2538c2fb075a0f7a537c3d11b5e0f446f7837494db192c5104a6b8bda1912534c1970365298e07081f49417141c71849a382fe1fbe0a18aae8def087c1a541db8fde1bdc1f28daf03b525066ba81c08def268c53581db1c7a282c53a8a69075618ac320864307aa298c2ef81990a9e29cc25c85eb14da29bc20680d303861a24347875b0e861a0437b8e1109061454290852d14e225040a281b29c7b076c702c62b1c0937ce6ff817e94e737cc5394e3b82ee38e60d381d69c6f066c0a181b29c6711742a14e2d8c3618542bb4e258292374e2a48dd29c1f058c6ec47ef9be61fba705c149099d29d66ee81da8fdf1fbc1be8a6714e729ac3f78a750c9629ca6facd870e9137ce0ed83c18c560f0432146cf8eb21b3a362c75b0d89299e290855694cb17cc36e48d182ea028401047078eb61c1c27446dd8c4e18a42bb44b9897214742aa46798dbe1b7219bc7430ded079625b847083b7299c4d183371c4a076c27781e511a237ac505816714ca)) (q (ReplayFast.packedGroup 6 0x187273cc32511ed39de4b58b1d16822d0c734c1651cd139d60b2817e9ce7058c524470389521562360c7030d8119f6365867d02fd39c60cc868101de38ec72183a514d6237a737c14302fd1bfe37f84ce9c5305946ec4de582c638a2374c19b1c49057e6f28acc82b3057c0048158889b148c2df844c816312dc091400381620fec37480029cdb00fc06248d797be235a5e4cbc9090139ae05282849ccf1b1433a4e6180ae399a726c3f50a8537c640d8de895ab10843184acf8e22000a566c5450aa52af62cd85870aed28661dc80c9038926d60d083b7038516f61f48dee8b7316e42de85768caf195c00148d98ac21b9c1fd42a781960a9c23f44a1894225342868ada8943141c281894e88a31ba434f40e381c6114429084a10aad204e31086308943038c22889b5020a077450c81e711b214842aa84a1159e032c25c8acd081a124c0cc854f10260d9456a8abd0a1e18840b38df1037e1c243478533066e11f2569c6410c86177c1d28ad3090138660cc81c09af7107427f4ad38df21a4c0e1481581de070a409c0e306e20412228c0e31026205456984511c3226d40828e4b0272399432084fd074635ec7058681143203bc0cc8e4c9c97146c732864109fa065413582670c053866071818b102a204c07184510a3613642c68e650c82191436e83a3071e174e22f85d29b3b02840624d7b936a151c1d18aaf1c952b4603d816f03292abe0cc81b2934713bc27e81948eb712dc304445188a22b4c5668ad10a8a140c4da875b0e36154c2498495159e11743a584710082252e2c684088eb715142818d87099e052455742eb80b60baa3aac40d1b391d2e2518d7a8e6337942a9471f8c46190224fc1c90a8511464da810515a62b4424f8ad50b86038c04685250a8a140c2a584af08aa13e41b28abd0c4211440b38e1914311bae19b871e893f0dc40714403876a068471d42a78a7206fa071c2a71436038c46c8ad308062b4424f849b0e96145c566449f936a2b4c4a580e311b21d3438e8e151346127c566806d02f9127e071840315a2145c2578a7508021baa201cad301c623643ad8493093612645668acf093e1174238846d0142100c06240f58e9a1c64077850d02c606640df80f50e611d2e07188d90e96124c24d8499159a2b3c2e186ef88021d5220ac4a7082910de37784368a3b14742ab42a781c60a9c25981f49c4305140be4d9d81961d026c4c3d10c852ff63218641074a177c0e2847f17930cdc34745dd828e3762153c0e31b3a36246c98ad11296236425c8acd00da1d2c11b89b5028a0a9c13582670c110a9e1538bc917fa160c2ee87371b3e3574011815e9c33190c70bc3d1074536262aa84ed09722b3446c8497159e11746c4847108da028402080c48dd711b423a846109d300f4062443989d2363c21c445189821154228840b07ee1bac6c384cc9bfb005c0aa4df18d1a1bd43a04d9d81c607d220ac415091511be230846e8fdf05940c142bb881a11f20d8c3f70999038e07182bb0926156407182bb0926252c0f08a19136a06646c28ad50a26155428a873d15a1038e3a5831d15a60aec249894b1b3a2b3424a8acf08ba37f44da80e308e2041c6f840e38a8e04a409380af018e038c50c8163033206fc34586830fde06c26fec2bb15a636745668495159e117424981f101c637c62f5848c9b3b1d2c18e82bb092633ae2e18608958f1c6407781be8b5b170418e860889570874136430d8a2a155a183c71d1c2a14340bf42bb896e0c342ac8ad3057636744a58ac702f90aee6ce84ab15aa0c343a580f3046e2f54135826104ce022c6758ca319a22b342d6802f1aba0aec1834d9d861a2b4c4d18d9d143201944a5850d0e9626d43a687190e3a1bcc70a831d02fe04a409384e5015e031c0718731159e377e29c847c9b3b252c286816302fe2b1e70a871d0e9a26d24d1c94b0fde26d23adc94b136a05142a2894b0a1a12ee2a9871b1b0e133a255c75b15a50f2e0b98136861b0c3425f83ca861b12ac4da830d1b3a078450c8199129615240a28e0889572b4c4a589b50e9a1c7470a830d0fde05f2186c9b50796078450c8d9d1296058c032874b0a92051450581990cea19dc077868306190f2e6ef8ad10986252c4da8ad30e9a1c6c34187190de6151c0f884bb09ca059455e83cb09562b1a1e5c1a70796150c06380e308b211f456744bb929626d4569874d0e3a385425d8ad50a26268a6efc94b136a2b4c3a6871b1b0e12ec56a8dbf155d36765688d938a2a15526afc5cf050d2a86022892d8b22086a3acc5eb0c811d362a38daa897726d44a5874d15421d6c56981e109762864566851103321d2c1b38759157a19d40778d5e8eb726d4550894b0a8e14346d5871d1c2a1d663a5894b06ce39823a6c94b0e9a2b4c286875a8e9b1d343ac475b92961d2c49689b50eb2252c3ad8dab1c322a863f7894a8eb714642a3855515a50c360e081bf0362031c0578123061a2a841dc83b7157a37745634759936a252c568874b0eb612d4569892d0eb11d6e3ad8ad31b0b147c2aa475b8eb62b425efc16514151d6e4a5874b0eb624b60b2836715791d6e4da894b0eb315246d5871d0eaf38545054755882a11323a6c5190aa91d2e08289b48e8b00dc01d84d88e87016427f47418a9a385a037c49700dd039636480e48e7f153c6fe473d8a92) (ReplayFast.packedGroup 6 0x12ae2578608891719d450544539d3a03840598ae90d8a3a7405980e1167e05141af8b1b02ca0db45a1862106d6108c42688491d0e0f7411b839d078e37ac3228b270c4e0ecc6f38b91069615e42dd82230c9a324c0c0875d035616d2210c1a703a50efe27884fb08a503860598e9d06da0dac1af80e1168227740a28e7681c302cc07089d901c202cc18d83bf14760d7c58c86210a1a151c1ce8b2508061a34077870d0e3210664998630877f0d7c05980e11632188442188450a1a276418d839d12820f1c6f58b2515ce191431383b31bce16ec2c786ff077e124c38e874c827f37ac27e83c714d2074206fc41901be122a070c0e1028a04fc1f083eb073a0e8405989af13a61ecc3d8842114d6190c32289c10c4e179c1388de7050634c46a1858f053633ea210c0b30c8a17b41ce89c10766274a1dfc1651c2a386c0c1834b00ca12aa09fc0e1028a02cc1af89d081c3151428684cf1b0e1c6c09f8dd8816703844bd80b3028e15146ec897301c20dac74e842312f602cc0a38545099e361c38d813f89ce37d42d586ff09262b32059c39d027e0dac059835f1242247c192831b14d6190c48d864509ea189c1d083b30bce0cc46ac89191ae235241488d3a827f25ec1b58e9d12e6108c07080b306be10841df85450846152c1e383c5027d10861f38545028e376426784e71291052e2b6861c827f130449089170ee61ddc48f891b1d0a22d40b386210d8e1b2c36280d101a6033c6c386ed0e8e133c2668813029604fc21085970cad25ee4b980b306be25ec4f18c71073a27aa638ce9b078e26724bdc0b306be278c3218627073a29ac4f5833113960c941d983ed19b125ce059836d140e0384059836d06d63a644b94173834605cc0e8497386da0dac495835f1cd2279a4b7c32514a103860598e9d06da038450443cb83460f2a45ac3b502ce3a140d086cb1b9e071a33ec173077903860598e9d06d624a40598e9d1d0e0dac1af80e1073a28142118147116a0e941e38a47149e059433e8e26916b051c32189e513da189c19283310ea70fb463840e19d3a02cc1af839d13ca3a6c4f640b39d3a0dac1af80b301c21d4c1ce88b502ce3a6c4bc8e3516e122d64b88e4916b51d4e1b58e9d01c2108c059819906be1d4c45a8e2512dd22d60708753016606641b581671d3622d41d281c10d16361c6df83bf12ed25266c38df50e3624ce2d58e310aa522d605980e11d361d4c0cc836b14d60e744bb89571b7e375472147538166151c1b58e9d01c2108c0cc816302861d4a37fc31b0c110386059836d06d60d7c74c80e10dfe25cc2148b5c8dff0dac1b680b303763a0407085471d32066437f850d0ea738040bf46ff86d60db405980e10a8e3a640cc8dc706da0dac201839d12f503861b5836d01663a741af8b5f13162e2c74b83a5077229ac58940b39d3a0db41b5835f0dfe3a6405980e116be2e2c2a48507073a2dd407fc753099d03861f083eb07da02cc1b5836d0dfe3a64743835f0a1a31bc07f83a1073a038447c8df312010386070816102ca39cc1e18dc1158a2d2c57a828104e231b2070cc6f0a1a151c4a6817f159619dc34181b9053a31e2059c36b06da1bfc49f83e101660fb40ea84fd0c8502ce1b5836d1d0e0d7c4b98e99063602cc45a83ed074231bc4a882f914d62572059c0d901c225741d0839d12a225ec140827107663222001c0b300051bfe1b58e9d08460d7c37f8933078e0efc4a48a5d149a29146f9c165129925262a48dbf0e0a196c3438e3717be2902499c3c7077e24ec4998935128f36fc0a48753864a1b0237fc36b1d3a3a1c1af83ed07d61d4c2a48dbf02921c143618687067a0cfc37f839d0c860e844a4819b064a06dc56a8946929313f449a894903a2065c0db8ad585320a7c64846ff86be0dac7438e9d07da0fac3a98dbf0e0a196c5ef86fe91af16d403b86610e5d1bfe1af836b1d0e3a741f683eb0ea605246df87050d860cfc6c3871b0d0e196c2a4842315aa2b3437f8c6f0372124c0328101053202bc09483a111ad2b565238e1f1c6e2d224a6c1430a8e05f23a9c4230c860e841ce84fd0c4e19141988ad512de24ec4a689771b820c944a0897712b62f743a94ad5828637cc56a8c709be7050c32286430c5213f46398c6f18e203fc6f98a4511ea2d1c6e083c307022f746364df398e60c941a18a4d18d60754535805b046905f66f98e3681ff151c07f817d020203f42a98d83037103fe2a386771c2a1a0c38e81b901fe1d3274ec3ed14353a6e7428e89080539ce0b28e729d333a64503814712553a660a1814913113a5e0a28507033237ea74ac5050a1e2602749c16502c626521e1c3c31d2303840ea4e8f8aae13bc6f546ff8a0a1bfa746c5ed0c0510e62a6840d087137d62828df5099d3a2e289806d0fdd3a160b38e849d13373c3654bc99792071a743c36b02b13a161da8e269bf7059c6fd8e3a9d07133c360c6c10679383e173828095ab2dc41928b5a8ea70ecc1388d3a89b7010c224c58f043510a62a28e0e8847142c22441818982108c37e87051b0e1c1c32d8749030210a431844d182c637ec6f044238982136c2688423030219d432d87070ea62b52211c42308621c1c3a386309d03059c0b2893e889314142898986887f112421f84fe8b3f167c2ce84fe9cff15142674e7d931214345c54e7b8b1e))) (q (q (ReplayFast.packedGroup 6 0xf0c2f982eb06be05540d68bfb09b1102e205881b10161df440787ab081f142c6f943f9878219141d0839d00fe190c27783eb016613d41df822307f2102e2f688051cc90fe62f68802877f028c24480c4877b1414712435f803a007c36e431b807a0572175c00b001a1b72111c223184e30bc1488c368447088c14782971a99088e697829d1a8106e636386cf070906be2d282ea830706bc29881b880d3055401083f109b1013e02780b303061f5c3ea8068830702cc1b581830446007c00683f1078e190c27781df82aa13620c1c35f0166060c10183c714d6208c18d81df073a20e41d083b3033e201a18dc3c70c8a17ac32184fd14d6006400980eb07da075218ccab915d62ca414083b3033d0afe23f82b98a5a154a111c3e10339074e34286830e1a1c6c20c419f84e232fa0cec19d0c8a179c36e8dea833b186c0594183906e20d41e3814f8c3603820a0c5330e1104ee021804509b103d611a86290b4a1922067c4a30821019e7328606809f02cc1b5804f0f0e1e2c034404f8276013c03380cf0c42142c0dd80b307ba08dc18d80f507da0f841ce83a114d619142f585e70506050431885ab0eb603b40a783b519ca333465f8c4b0af60a442e482b90609053e1ce883b107201a20a0c7470ea203bc390840316462c844e984950e9903d618d854a81c3190c32285e70db9033e1af8835106e01a40594077878a29aa034ce6507c21912033c3e106da0dac4b5806900ce01dc6f080ef0e3227741b6836b12d604ec027840f0e9901de1b6835f163a0ee45358aea80d30db40cc89dc80cf04ec027836d06d625ac286835f037639cc4278853163a02cc26588f101ea01dc0a080cf01c214c40cf819d0aa6370c38e806900ce3854329817f0ce6053a067c5170a1a033a070ca191c7606fc57583a5019603820a0c96b0a1a06ec6ca8dc3030614c433a814101de0e9471d40f58926126c24c8b37167a170c28b86ee80ef06ec09d836b009e151c1b688f112d60d7c73980b31b8603d403b8d94828323c451f896b166e365428881830cea03bc3798a190eaa2bac070c0e11679045634783370d1a153c08a413b81a202ca08ac0cb081a1c24084c53308f903862fb864481a3145470840858a2605fa03fc3310c22190a027c3e1009e29ac57440778272020a027c3e1009e23bc1b5896906be2c6c0b2836d16861884289807707da2e945d3807f166a01b43f78bd30cea099c12b826b0e0e33346588ce3081a0b0415f84251676339c625848519c101fe1f68077009e23bc1b5896906be2c6c1b68b430a26213442480b301a201fc0e98c4b03aa101404283bf17a609a407b8ccc80ff0fb4059836b12d20d7c58d836d1686144c027807701a205cc426884901c22f4c1338257010a01fc6668cb100420ad40548cbe81c3107c03b83ed174e2e9402788ef06d625a41af8b1b02ca0db45a186210a2608dc0348109069632c4365824f04b21bb464f8ce30b2e15fc070410986d625a402788ef00ce01a41f680b306be2c6c1b68b430a26188403b80d102e6145c20f8ba7174a0acc0b2884b0996088c53a84010272055466f817f000a001c1fc867501d61b8438384770825034628b88ef02ca28f450c80cf8d1a38540bf813914e902fe2d382348107145c53a407787da0d7c58d83b908a628f2027c4b707c20fb4041835f16362134424845b147a0ee405f836b12d20d7c58d816506da2d0c3108513009e05fc33a80ef0d8a071415f834a809f0dac4b4835f16360db45a185130c420c6405f83ed0166276c5d38ba519c203cc1598165109a212411b81990276050471d868d1c2a386c384818306960d24205804f084e019416082b5166a01dc093812919ce32fc28b84550cba02845ee85cf0b7219fc1bf860b065502fe18c836b12d20db45a1835f163602fc1f68129019e334205fc08306be2c6c4268849017e0e941dc83b3147a2c9c0ef867d077a23440e940bf86320dac4b4835f16360db45a186210a2608dc1f080be819f2e745d081650c42144c032826b01161fbc6698b350cea109438340bf81e605944258847176235446668bb303be045408489db147a2fc4630819901a2033c6fd8e3b028204ec346864f0e121974213807681070fb40418319017e122a2b6c2bf1971122e25b8128891300f402084d888b705cc72d81d382e607540e9817508ad114e1d98e1f164d103e249836d081e2cdc24a8b3d082317ac22e848909f21902207c493063233aa0f7c64314ca1912070c20d0b6a1c4434f40b386d602cc070891d06da25ac1af895f0c423a744b48967084608dc22988af03de15143c587870f121e141e38deb1282191431389530bbe17ac6f389650af212640668acd0e321c6c38e86f31b0e1c3423f8481099a133c318845b081a103c2088031027a2b3c2da41ef86d602cc74e80e108a622bc18d835f12be24c40f7839d12c20ed41f083a1199a29ac4a282f912a5114e1b580b301c2114c1ce896088a70c6c1b580b301c23a741b6896b08460d7c4af84531262077c18d80b306d603843c587870eb612dc1358129024e02ec05f80db07c205cc01044538c42100c346870d0fa61d6a070c0b31d3a03844ed80b31d3a038424584531479122e1af80b31d3a038458d8b3f1d2e0ed41ce8b2688a73a7405980e1167e0d7c58d816509162504229454b8b86) (ReplayFast.packedGroup 6 0x90627d84430329016e02d80f48103146c0408153032906be0d782470482092c5eb41af835e092411e8be2835f06bc5ed42f596ba087c58842eb85d6092411e8be485d7349411d8bf885873274657823d19b50ade0c6815884e3140c25d421b8ce21c920afc50302bd07a60f48556833f02cc1bc404f809e0de20cec0a51abd01a61f68068827f360c0da4069873a0e8432283c1033e01a40ce8b150bda2b840e98271027e1094518413f833e04fc03483c1033a29ec32286430bda2b8417a839d162a09c41d081d30c5208bc3138837106a379c27e81d10a82161c2c6821b056e345411e8d34843717f4236419d87d604fc034819f0c860e741d086450c520f041e1819d04122a0c2f6822f082629da0cec3c10c86191409f8def06f20b0c1d0839d033a067c03483f90786189c2f385ed05d60af410d861b06320adc41388250db90c6642b88591bcd0bae034839d0782277c15b89c2857b36fc0a487050d860cfa15bc643074204fc6f783c106f20fe40cf827119ee33ec15e831884372a145a38af104e2109a09fc069033e190c277839d074219141e085e70bda0a0c1b580b30c360d7c175815509b20fc436e8201104a104c42b4069827e013c09f819f00d2190c1ce83a10c52189c3228def078229ac11781d304360d0c18c838115c620e441d82b707d6379c2c78d21052a33c218cc3a107d60de468a83f919de0a6c68d421b8c8a0e841ce8a6b03a60f04321819f1bde086c1f583791a620fe467d829b1a85086e1f583a10c86067c1e08def06f20fe4666828d052234420e9c5cf050504fe0348325033e190c2778557073a0e843228def078204fc0e98a8f07d60de410483f919360bd42f68afa83a704fc0348325033e190c322839d09de155c4f683a1043504fe0348325033e0e741d086430c8a37bc1e0813f0f761ee40e980b30bce186c36e41d3864a26941f5837904120fe464d82f50bda271209fc069033e190c1d086290c8a37bc1e08319027e08241bc83f9193e0d0c64b85ed045d04fe18c819d00d20c943218645073a1fd43fb85470a16189c30f83eb1bce186c546814903a62abc09f8a0e863301a4192819f073a0e84321864504370dac05984ef0bce17b430d828306be0bac10d815509b20fc47328791028631b46348239852a31e20cfc643073a0e8431486270c8a0f040cf823903b60e741d08811101e02cc30d8de684732aec11b85e70bda0a0c54f822f043e0fac6568cb1056e32aa0d7c24319e1067e0ce83a10782190c27785571bde1914034819f1586142c4d8819b1016203455686271bce186c7128ac0833f0fac192861f09fa013c1bc83f903b6067c50b83b50806059c6668c9f0d1a08e472b419f864a07540d7819f0bda2a6a0cfc3b3043e32c20cec069073a0e846f783c1033a2b2c5628325157106761f58def0782191432184fd07420e74034819f063210642f68afd10fe21f40ea81af08a60bd40ce8a90863310646e083250bda0c62229cccd068632b2213c2f519ed10665a58dc103aa383c0d784130bda2bd2209c271197e32ac15e83eb1975067e1e08def073a01a420c86430742191420985e70bda0a0c0cf8b4b15ea09c4212c3b7197d067e0cc86450bda189c6f7819f165221f443f8afd1bce390c1dc861b19ca1a2c65f8b73052e1a0c0a48182833f0c941da819f15d510664ee89ef064a279a209ca3f12de2922208cb4316ea0c945af4069873a0e8432280690787173c2f682828373068474283b5037101a61f580688447356c69e82951a1901a6034864309de155c1e0839d00fe0e846f783c306d602cc027861b08220b1c35b8222882325444df8acb15be2b14207c165081714344a643c38c860f041ce807f074219146f7837907f20b0c16381db199632bc11c8c9c858f0b1c1e18d4d051a343a1e1c291052a340a182c01702b90b1e6a08d2f053633e2161c62909fa13bc100822f046617cc0028011002a015c16386dc80d3190c31484fd09de19146f783c100d20b0c100822f046617cc0028011002a015c36e8379058f065430d815c858701a41e0839d00fe0e8432182c307d60fe41638cf91a8234bc68b829b07850b1e32183a107f20fac1e0839d00fe191416383051a9a349c687828d07850c161d083f907d613bc2ab83dd06090fe627e84ef1b4a00e40218194860b17b42f3861f060a327414a8a9b1552200c40289ad0dba151c30d8aa7029237d2182c5c90af60fe46818cf30522090418243f9852a076c123823d1a390f0e11c81da858701a41e08def06f101a632184ef0aae0f041ce807f074219141f5836b0166013c30d80691a76350469782c31a2e0af420582230536122410d8cf88587093c0d78cf918ba0a6c161840a80d30f04322839d00fe190c27e83eb0166186c1b583c305660b1c10081af01ea0754008800f09ea01a40d685cc858f0fe415b82c71a390fe66a482b51a450f0e1e0864507420e7403f864309de155c1f580b30c36013c1b584f507f2102c11180a30786103c034856f0be2173424484111a920a446ac4411832e116c0d68011026203c426c846b024e01942088a2d15e60ed457d44118826270c20889548827104c2088991076a2712209c92f076a255a208c54702863822034c4ef05d60d7c36e801500d1103e41287af105220bc2078780878713d405184fd09de)) (q (ReplayFast.packedGroup 6 0x12c62c485c488df079c533444f8a4a20d4010807d089d011e04485250802020c2588047089e054441a80bb08dd1b4647f8e7911dd118e23184908c93004400b80ea843704c40d641038436040a242ce3308ba13d423884850c91092e1e881a70c86191427e824b03ad1996282850b167d198e26484c302b90f2628d81530f6d0b4e307833082eb36fc0a487050d0e060a07ac00701d5016e07a805b02ea075a15bcaa915562c6450a420f843e315a05cc21f05a502de2f5871e805b16041e4826b005a026e01c858b043100b62c0802d0cca171c2ec87370e72367c37286630da202dc05c84cb013631541078149056e30fa332c58112ae1cec33249579a56316c016809b016d0f266968c591a52171c04d802d12ad0eee1dd83c906ed2f5e18585f50c051cfe0a1873e97a704c40aa46f78c421bda027c04f06ed2ece29a81c689bb126427982bf07fb1c6426e407980f2051c1fe4bb18d462e9e37183fa974b10c41fd4ba18ba20a1258ccb1915352e765538b91828a134258ccb911632250a5c8c9ad0332142c0a1856509a12c661e38a1502f62a6c1ce8a9f1d362a741b0894294f706841d581c294eb0da442d44dd838a070c2708a74854f1bcc07782a6857f1a3c15f833709ba12020cfc19f06ed1fde2818e7e8eab140c53d408b897a022a083c1070ea91c5629287148a2317443fb41818a2206021dfc4c3077d045624b811495ff142424d80cb15fd2c2e1d783b115e90f0e24c84f3078511fe32183a50196126423f84e109ba2ff429c8bc8894717ac2514ad98a122b6257fc40d057113ce24c84f295e3034c23f47418932032c2848723081a1c6415c86f30e812bb62f6871e95c313242638332959f2cf40698aea89e71bcc07780cb038a070c2728dde8947117425184f31c5d252631583d5135e2522566c3b716892aee2628e4c955f19042f585e90986146c73284ff00261072556c4af08d92a16263861c950709943044a7b8a8a1332203c40709b129de371872a854f032c15386eb89ca120215cc68f01de0cdc38c82b908f911fe32086430bbe0e9415f81c30a6214e42a986eb08fd06c60d8847494eb14c42a942bf8d1e03bc19b8719057d29a622e84a31c191c9e22e872694cb047408d86088853051c2144a199bba0e8a50bc3b9033238ea116c3c90459283e0a284ce8837146c56884d9080e0082031c41b00c5282e14f8cd4929b0ebc4a649d980e216a24e9c167075e0712023c52502a6011a4d7c20504020d724d2c3130bda264625b860692f706640a184d092e703bc6ed493386a6190a0d4c4b11265037e06f81a892df37744f046f782ce0ee437b496782ce0ee4721821f1cb1022e27c84ef0b86022a4b2c3230679256625b847492af02dc6d685d892ab0f54321494d87622bb23a2c0b50369011e2028745091204ec02349498bea20a24a2c065032913ce2798542926703040944437886e1c7240ac8150da5248633c8704923b1afc34248d1897a182242bc50510a70664712484f8bd617b4585484b8c560f34324483b8ea20f6c32148398196256241bc4f50c8120d61f98bf2905318ac1ea8648895317ac2548dbd0aa9209e315864088ab0ec41d78af28117022c22a448d8bd61232411c3b107562bea408c5a70465203602182189017028407347f7815a0a223f7c62b0c8d1f5e2c78218891b12b424647d381de1bb2388c5910d6d139e1db84e6894f129c3884565874a01a20a5c56502951f1e06481c28f6f1d140ca45a98756058c2738d750b511ed61ea8dae8f130fcc26284fe8f0b13bc27e862b0a511e0627584f703291dde3bb829d051e35123bbcd53052e34ca09bc16b026d1dce0b780628ebb301c601829b1809105e20b80628eab014c01a80928ea317b4320408d8a4a065404683748e7b1f143e380208e2f1edc3da80208e2b05bc03e81948e2317bc6be46ff8c56189c19944138402104a015c29f005506e619281b889db059473742718a8a09c2120c4ed04811bbe2118e7c8ddb059c50c45338a8e2aba129c2530a65082e2898e9483ef07dc10542d784060b5a368c02d0e2d0b7617182dc8d9f145426c41e98a4207a2319c1e31d1d16f62de8d8a89c7138c36845f3834e150a122c4c507e6149c319423f87520e9c41341af835e17cc11f8cf5048a2fa231cc4c507e618e4319c63309fd1b2e2e186028d8f003400d80c50cfb12dc326467182ce219a1ccc3990a85197626283f30b7318ac2dc465789461932329c4930c9b0fc41fa846c8c230fc41fa8472812b003400a8095097a023a2f9c1af17ea341c11d8d1e889b0fc41f9844c827f151409f836a8be312dc06245db8a4e13141f986250b7305c427f43c7878e01a22cbc74d1b0638da2bfc14702861f1a0afc15f038114ee0a485491b910e1e1e78642870b0e1c29d83848adf141c39e424b8152173c125454b800a001c07841f983f21c52299c1171cc114b61a985a1045d145e32589be89f7161c2e244e783423782229c58b04ca00e410b425b84b6114a25dc18b03e111de2d0823288a7168402b8232884f1694117442595fe032c46f441988f6178a209c231002a15da1fcc0a917b90f0e38c836b8a062b321afc225068f16d41a2c7110d490d0e1a384e706890cfe0138d5c8057160c2ed802b1ab9092e1738284848f103424a847c8077111c2c4803b0811) (q (ReplayFast.packedGroup 6 0x111615985ab088a32ac1afc23d0b3201441af444585be1802195c03500e720d4062402785360a5465d820700e619dc0138583065617ec2ff8cc91986171c126432b8ce6081c039867708620924013858307f61b9c39c872f0b6a156c2ea407385161a6c14d8295053e30342e58027197601cc11c83eb0b060e8c1bf869d197a0ce4096820d0d2a1a7c33f8659088a0caa039c69b05360a5414f8c0d0b9601cc0bd804117a62fea2e5c4690b9501ce14a829f181a01cc636869b08d3010426b846902ba04c42a14073852a0a7c606829b1976160c34d828b00e60ce465e83eb0d3b36cc1d140738082009c14580730419172e124823b005a3312039c69d0cc2172c03980f3008236742358c4501f2330a2e5c04b188a02842e546778cee3282353c28b1b4e163c35b86a704ba18ea353c25d0c691a6e5cd8295175119de6748295198108e611c8c6c8ce7331414a8cec8c8f099c0c6837c8c7718ec14e8297197518ee663828f19a918d66078c150522303229ac3ab034214d2228c45103ed18ce0fa81f302da38e22f2c3ab0d22100a2ecc40d092e1202123c459048d16f617b83de8b67152450742bb892e0aea2d0c0ef1c3115b655981b48acb0ec43e3455f87be372c6fc4535828e1342295c7570d0914962c7880c896315f45d2449d844a0d142d942fd880211b20a0c68f066e1a342a7840d01a6050424140b985fa02e2243c6dd0ea111de1d783ab1695114e009801901d5111e1028203073511061338194866b131c19a443f82da073a217c42f086e29041d48a24886f0e9c1d68a2682df05bc3a1442f87562532215c29719ed107622080590839102e57b8a29076a2bba194c17102da0f6a0f1caa903c639144a141e39552078c7098aaa83c7078c25c8aa283c70ca40f183c11539078e50d81eb11aa26b40f18a1502c63a2c33a80ef0aca3862194c51309722a8c2548aa50a9a10341948a9f1bba2a7431089ad1536059427681430cea19dc38386830a6a14ac0d94329935a12e455184a9154a10342a6851303360ca454e862102ca102c0688aa6881713046bb86870e150ca6289817b0c5638143218a150de20e9428a8b9c84bf141c0cc814909a1085612f821485b7103424b80cb17910b5e27089730d010b562a48e5c858b121c076427983b2382a13bc5471b9109a65478a910c962a2a105c20b120a0e74134820b07822412134c2691196082c1e3890484d323d447e826911da082c4828e9b06de244a134c8f511da23f410589051166059413488cb117e102c74d89110b7a244a134c8f5116623b447e88bf02ca082c482840b0c662442105c20b12221da43b3864b04d1082e10588cb045f08bc50d42699bd2244a12dc54f0dea1be438486931765082e10588fd04ab0f44321824189de3842105ce0511ea384c489894111c20eb453688b302ca22fc25c820b11da389c73384ec84670f5c6f741c5875a0f7c6e581c482fb050c0be422f87ba06ec72281ec84331a4471d41d18a12103424a84370aa5030e05e80c3004105de0bb81d114c6075a0a6c3ef11b102662c48408805b09a40168219013208cc2d08637029a08c41f582c506f905360a685a106220df41ba81710b0e08bc2e24233995e18dc2fd83eb06ea0d343f7422f8a4a090427f414d97460d3c570409984d200b410c8233013231a46358c7904aa30f45c785a105ae160c0a6823100ae01845e284ff004e18ec2ff86b518ee31d421780f907f61b9437d82db0bf631ea0a6c14d06a631cc2c182b305aa0b7c6368c7b052a09dc358865917d9053612a8c3d0b42096c1178477178a0acc16a82df009231b463d85ff052a31dc07c847b04f10266134802d043202640a642cd9882327c1668c9885b711ec24e42d789e20d6422340998bf60264296864681330b6c04c414d996e0864134802d07d608cc64b8339064618dc2c3837506fa0d040bd817106ba05344ab86df19560a7c1c782d71815053619c802f025a1a5434d867f0ce60ca40a6860b09961872119c58b0556194210cc02d04d232b4215843f0b42162c1198005043110fe2c585a10c6e17145cf83590d6a10fc6dc8218885718dc21544478e5a08cc02f84fe885731bc64d802f195a16845cf802d04d210ac1a08359069e1ad46658ccf067204b42c285870b8a107c66a83fb0dc21b9c33f8739065211162af85d4885716841198379058b1c5427d402d84d213bc27e8635005a0d6c39d819506f100b631a84fd09de09a4656802d032a0fac1be424d885e0fec087c6e70e721752016c269195a31ac01684470bf609a42ce8635195a32dc65c85c705660b146598031005a1604032861f0b5617fc1858cb508a6325c0878bed03b61ccc39b824d0e1e1b9435385e507f61d3c24b842b0c622372087c29f052a302c2228caa805b18d42ce82c5196632dc2d580f3021e045c60585fb062e00b4229829f192d111e63584470bf632e2223c6350b3a0b146598cb70b0200c41f58321051632dc2e385d90e6e1b941fd841f09f509a6134825919590b1622384b085830b0466b856d18a50b0616082c505a232b2160cc470582310a4abc2950dbd20d6007800701251ede0078007011d145e28b89bc86af0d5c31a826b078a0dd239dc35b04b5111601a84448897064c2258096829b04b40a64279813e09e406b86690d5d071606981670389) (ReplayFast.packedGroup 6 0xf04028406f8a9237d2028c051004e076c07181050c9626f425c8ddd0f6a12a470289b71366078c4dc898f05f6034c4ec891908de01bc45b407f902a0f7a028c027078204144df402780a2009c6d740738b9200aa028c0511c8a01cc709805080eb141c29a407380a203440cf406197be37fc6bb4051804e08dc02880e300c2190c3158ac314d6078c1d6881b103a053c56d80e11bde2b7c3138645156e01cc4de81490a7636fc50f8705034e092c3618965073501ce55b8579158601fc56481d3064a34ec6ac8d6f1cf6163439b8d0b1aae367c0fb4061804e190c3158def00a2038c3258377074637bc55c881f1042053c56e86450bd629ac321862b158a189c27e89bf0a7628840d3824b1c7209e41cd864906650146034802787c2009a01ac19909a1009e0138035143239141bb402781c600d41d2802706ca0f34702882700a2207c4108ab915be25445658a210a1a14d47328adc80a3192c55b894f103a206c50f8e650bc22b6a013c03501c60ddc013864b00a22b1202bc2ff093201561ef8de306d5014655c8821103e038c1d289bf0a8e385c5108277033235ac29d8139043203bc56e8e4b05e61c640f98067092612f456c855280970b5434086830d8a1b3436a8343070a0ad41ef4027806a009c55b8e1715be2b0c40d881d01c60e9450f89bd033235ac29d82190d1a2b6c17982ff0e1a236c73286410116180c56b85ab0a1e204a01ac371006a1dfc3be8de8806b0db41b38371006a147c70b86f0806b202472f8165005e00c42a285dc8063186440b402f903a37c2013c02715da20144018de8804f009c0f18aab0aa2192c07183c7056d009e013802f078a038c32583d507b20f3c55b8ac3143e2b2418785ed116a06e4063860304de0964177402f957200bc1e280e2805f0f541ec83cf158a2884565875102ce187c6ed802d9d12359a014c4ef0de1009e014802701c500a605983e90619009e1ee8e4507aa0dda000c02901420a5c1488027051600040168c111afe368a016c6b7042616446c04001805a326c6048ca1000211ac6514001805e01045cb80011796099c02a8031192e015c1298093032610f427f835b102100c613383eb06420d1c62080410af617240188729006a107c039403580a2166404f82b307e200d411486a30d4a1aac389827b083232a41708c9f070232742c682050c1e17d201ac5990b6218bc13383eb06820dd2018cc4105661c3c2f684191951000601780410af617241ab8065018e027c02580f9000100be2bd85c901e6045c085811f17963104651809f009600060008ca9059e11ec2f1803501ad00065e58c41086600bc64b82510096027c5ca8b99172e0b7c2d2842704620d041ad834f06b20d4c0308c9d193e0b3427f83810a0209ec35686af0d7206ac32f866901ae035423c81bd006215742ca832d0e0e0004096867502fe01d2018c04107d62e5c2d8862f0b1a13541be84690e2a1022017c599048616d41a28d96805b00b40178c09194a00c465040358e2619aa018cb970b9200c402080a3018900c664d83eb0bfe328c079810b1882027c02585fb19520b3c23d80d70cce1aac5f3827a805f029c6678711181d00a605082970522009c1458031006a00a40538c0f005e334a053c25d042a084c6094029805216042e48c9b194a17fc1268ca2806b00c405082970522009c145802d83f62e5c64d8c09179632941f58267006a045c02a844b06420d1c01680970126015c053816e805b0fac2df8647005900c605082970522009c1458031083e10c4216814d03f707ec1098da500722eda0fdc25d04c1053664d8c0917960534133832a829b045c08f8bd48063028414b8291004e0bc40188c9b0426303a018c6a7006104ae1218224821f0d4c2134031804e028414b8c090256325c2c0810f05660b7c654814d07f600a40188bcb18d20634129414d8b920534370410f8142009c14b8c090b0217240fd8117179600a408784b083f70a2c17883eb0641053638785928257009c2cc835102562f2c121823882570d442cc802701420a5c60482f10b5616042e4828b022e00d41f5832105660d1c62080c50f6e04ac0c68c688257014404f821d07de07ec0a683fb0c161b84350864f1b2e08a4095812d05860d0419943579b3a31021a8c02701420a5c60482f10516008c0148031179631a408b80c5031a1eda178c0a1004e0bc4014835106ae099c5e5435784ba0d461488c9b04c309845e742f181420a4401382f10b320d5c12e802705e216641a843579936093c656435184a2325a1a3c035022e3672178c2370b0216d45d3872a847308e439586e3096108e62c085b4844b16642188581041b0d1c0fc4189808a0a2c49640a1804e3264050825d004e3264083c28b1b4d02861458027193218ec31a8059807e1122024c029096100be2c586b6804f0a2c34d829b0b060a5414f8cbb181a009c5e68035022e0fac1338321056601540508093012e041c024805900ae06340c984ff195608e401780a70ce608f42cc8225093a1a8c3178697041a0ce41ba83511979029e2fd82f0814300d465d811705160284062405580aa062404740a1883e32ec133811705160fac19082b30d36003c05380a10f6e10546228189031a064c016867306be32ac40885a706b613fc20e8444805b17ec221802d09fe0874178c35705e1))))) (q (q (q (ReplayFast.packedGroup 6 0x384c074400d81d219f400f800d003618441cf80c4803f19f4028823110e21eec3b08551001a007c00a841f03f621bc0be879303be02440fa806d02ae21dc0a28bc482fb151c391871901de0da442c8d6b02fa1f6a0fdc1fb06de1e4a0fdc5470e461c7470a817b00da077c710887683af188c1c340e98cfa07dc074415b8bbe1762074c05110fe03a40e987ea81d31dc407487a51156056c24c80cb02c61f3c0cc8ac70e9903a6028887f02b6006c00a81d701d207dc3f581fb073a07ca0fdc8ab0f9e151c3b88499019631340fd8741095e225a0fdc7710f9e00c42ef8167109621aa018c5470332126406582bf054e00c20ebc05110fe05b40d3801b002a0f440eb8e5101d5014604f805082bf06ec038405180a20fc41fa8aac823f07640b683d91d2101460fb8050822b12dc0608474812b13141f9851b0b71014604a805102b6045408f864b112a2504702823f1062192c33e876d092e0bfc06683df0db219bc7118610823f22ac44b8509092a1f3c0cd854702bd045604a805102b604540fd815b00a2025408a864b0cfa1db208ac11f0c9622543f3850f081a125c1d581a10196070c569861f0c5619c408a411f91561fac44b84990756047a119c317004d07ee33e8770812b025433e8764812b02540fb888e812b0144449815b0932142c04a87bf0336057e2a9871b0d06381c30840958a8e1efa028c623048a07ec709809502b637bc38f83a50bbe057c44787a1078237b443387e700a205940d0852305b622520afc15b048a12640fd861902be1e2c3ce85450ef2066c0a4823282bf056c12284991c2602540af8253107e165c3df4253893218641298dab0e36361c28682610b661eca130c499001a007c00d80150b2e15fc130816506c61c5a130c3071b55094e006801f0036005439e85971089091604f8244849b103424a82b8848b02543b281fb012a1e5c709888f02b61efc122824d1105091624a86191116051413842339b9a0daa0fdc36f012a056c70981fb0cfa1d94119817d0fbd08ce4478499076a047c4418231895e11320fdc09506de176c42e417f8e6238620afc15f0f96152411c415f8a8e151411940959c2607ec0bf815f012a1e840d083ab02b619f43b680cb038603bc36983710ffe0c0c1ef41fb82be02540be81fa842b1b1c30841fb9c261e820bfc15f1c261f9a0afc17f02be0fcc26285270b72188c1ee837f1075057e04a817f0ef606841d5815b0ca618643ce850302be188c6f7816715e21e3c1ea878282ff02540be87790c32194c0cd879d03f604fa0bec16d048902561298e13012a05840b2823102fa219c10a88a7033615ba0bec253012a0594118816102fa35dc341871b0ca60daa0bec6230f1214647028862812b025411980951c2608e4286854702fa186442240958a0e132c70980950f96194c1b5871d1c2a05fc2bf87b283bf0fc4006801f0a32077a129c37f00e1093625e844c847318644534233801a007c00d80150c321cf2118c00d003e006c00a82330e2d08a61f8800d003e055436742258332380472a42158a3218943c4415b82b61f0a0f4c2ff07bd056e0ad888703d21e640fb889f0a1a192c2a388a30c32194c44d8dab028a1c6c38e86831c2a380c73a88731bba217a0fbc4b30c9907a60f4889f0a4207dc0eec1dd0aad07de1f984c503d2227c29085b910be1f0c0ad888707e21f846b5868b0d0607dc44d86cf0272060c0fdc0af0c2107de0ad888707e613140f4889f0a4216e442f81fb0f8507a60ad88870f8607a445181f710be091430c816d113607ee420853b0fc107de0f485db114507a60ad864b110d076e28d84d883a7069c55d415b873a2104439815b0782217a0adc15b11463a6c1e387e082b7056c1b1885e8137099404d415b803e15c41a083331082186444d800d1bae21cc192836f0f32056c0a387528383160c2eb8da1067d040e0818552837f151c2cb41bd89ea174414083970a8503d60ae800501e906e60b28d648357051c0c04193828e39520bcc3b1014104ee09d844882df06642998dc5038105366b9839a823f032c57f84f307f9035e3628d6681ab36fc0a486c0812f151c0cc87311c8502562958d76811f13f4728824b034e0f4413c8e390c8a0e6c2f586490dfd014600a801f02f21e22018c1bf0e3213842a9402f87be372c6b5402780a2009c017836f020a1eac3d68de8805f014431b802700a2023c01781db1bde1c7c04a810f1b4e06bc3ad8096805f37bc1f380d506e638141aa871f0bd2179c30b8613005e00c431c85770efa201c21487d0811f009c02880d50e3e37bc30c84a1011e12ac1f380e306e6179c2f48031089a37747028dd1101e1f443be8535100d02561ea83c506e5023e31186170ca2184c38f81db0ea2179c2f484bd0bfa104c0d780951bd2004c005808e81ab076c25c8d850e3e17e46c58d851bde0fa438f86170ca20dcc1a984bf0bfa025c0d740a18332141c5c8408b82ca393a028c0510142027c04540a7831e061c27f40a1804e041404fc3e100d101c600d801f035a2aea028c02700a201c40f4837880df0524037407180e2009c0824071813e0144013807107ba299c1bd407181c6027c028802703d226fc0ed851d136e16bc2ac8493061a26ec28284c11362188448c816500e210e438189b8813f014401383ed06e9022e28b80e280a3) (ReplayFast.packedGroup 6 0x14fc23080b108763632016c37f05e220ec30f815f06de192c214841f1682059c016436f94ae2cbc74d8b7e85e3188c41d4125896e19f418b80c1022a181c21986090b1217b4094812305e20e04070403b8252049401d81730c090a061ff836f006901a61bf807707420a041f68069079e2b7450e8ac11d362ad221bcdb1056110ce25b8115007618221b7c36f06fe01dc0ce83a107da01a40138281079d109e3668388883f2d742018a5e87ff109c2a883c107fe107c70282310c56209c0f887590bbe10cc10584370852295a21bc643074a151c39f847f167110ce25b811501820c5c3ad803b0251107e1e083ff0a8e37bc2108e05074a1cfc20f43ff92fa192c1ff8988884f00d404f815f084e10b6215840f1682192c597442b9312192c4be442782be0ffc207842087c70f8c15844219086099a1ffc79b04cd057e0af8b4c806b00d44f5839d01c727d43e2864b04ce281a01ac0e3006a17b438f8b7300ee192c5b2403581c600d41ff8421078e2932210c3ff06c22be45a38a170d1a386c1b78b730dee02cc54640e3806a0e740718421084e0e7c04784298c96297a213ca5708470e7c047c08f1b11108671e841f8fc6099a071c035073a39446ee84210332038c1cf864b004e2d745888b0b083d038e0cc8547169a2c045bf8a170a1618844b3868b0d1a025c54986830e1a124c318839f0b56038c3048745063a082a210c369073e009c0cc8def074a099c4448861105a107e17b821888331a2c3418744806b00d420c83fe806b377401a441d86261d6a20cc3c10069105607785648827058c1d88e18881702ec34443fd948a13b451d4035806a0ff420583ff96ca192c1ff8b72881715440fa81f11b1238f41e884fd0c4e38e430e81110b0e1d6a01ac19f006a07ec1ff4409816a060a1fec3c7006b00d40cf871f0bbe188c1fe820b04ce02dc3f1847f11310ffe43a826687fb12dc1ecc5ad06e500d61fe850d073a2d1c4f58a4d164a0f6403b8af9077200d21fec39d12ed07ee0fd8d6887f70bfc03f4351819a11f2019c4510065055600e800b031605521a2c351068a248a1c0c20303fe0e8c18b82b0863f306c681829d1a1d06761d0802707f60fb40ce831f07010fee1fd83ed033a0c7c07d802687f70c7c35b858b0eb50fe6026859911ad06761d0831f073a12dc6cd8607033a07921f9c0b313510fa6289897a87cf181c2cd860887cb17bc00685f487c7048c0b9860686c70d8c63f43e1801600740ae4005802200140ae406f8b5601ba1ecc149028625da1e7c00101f60e045d480a31cd90f1628d813a872b0a0c10d438180020e541c08cd4872b00046634381851a329a0fbc38103ee329c14c8c148703326c5058c0e86f72b9c4e0814512a50a4e073829286f302ac0e7436d86da0a3c14b8c9086db30141488c0685270a4c1b6829f08550db660c829518490d8e04c829119050c162cf85c4802f005c00480c48507001c1824037806e055209ac30d02690a066cd82830502052c055835f8986150a196c295192104d609a854281333234643829b18f90106020809881eb192407a429381ce342469b829318690a9e23b8a49074e294213bc32d14fd01a61f18068820327745a18a3f04ee2c7207dc63b0c6903ae21782a701d60ecc1dc8a4a81d72b3452140a9815203aa07cc0f901f604045e040f9979e03e462340b1816204a40e580f086b72c0c5168ae9161e2bcc29d89cc86b3000460a8cc70526329a1abc6ef0846140c283898a86ab1a0427085a086a7066c1de43518292050c4be434f800e37f21a3c4e30d0100561f9800d0cfa00542f58490868b051c4fa433f8b0e180a19ac5470e450cbe064807e80bf169c02f432d950e0c94547432b828608e20dcc4ed09be06e2186c4c906690c1e152802685f3131c2628abc85e30f9434c42e994ee16d2090c1210233046415842e18562009a16fc03d0cc50b6e275854281cf039c14c829d051e3402073c0e7183a0a3461640e785220a6c60b401b85320a745d74015802a006c07342cf80a207ca166c011002e039a15cc82707b50ade31583da854f10bc205427b8a2639d2133c2451bd109961d7843684c3032c26e40338b0a00ca087c2e9021d096628385b284a7096429640ad815a2e82122c657001908fe17f82f901c5000e1f780028473144c268423187822862116c62d045900ce01983fe84530644136405f846a017c39a417f8a8e05fa10ac16d0102116a09ac395026a35e20fbc29b053a30220efcd4d1a120ce4648417385ce0fe20afc86110c6192c6f48b5c82af05cc1978cd881d3034c1d881c2801b055c00680e902be0e7c071415f873a03a20abc28b042900360fb800c80a315642aa852103d900360748051001a3774728864b0f96219c41884550332358407786d30b7a0e7c40e40e982be01460ef80510462055c43d80e90f761e4c1148e0510ee38ac42c423183a603a20fdc4fd1b11077e07481df02da006c00a83d104f238e44a080ea83bf03a40ab805114da21ea0abc15701d1059631081650e0d05f6319842082af003402883f5098a192c1e385f310dd03a600681f700a21f6c3f3839d0c961f7a048c1990385007e1cf8026801b007c048800d01d2014443d87e71bae223c0be83cd10ce08e40ab87ca82fb37bc07441578a762132048c00d003e01440e9887a803f)) (q (ReplayFast.packedGroup 6 0x1b448082ff00aa01ac24c819709462dba195c5030dd22bf20c1c4230141012e192804a823f381417a814900da2d7c08f818316ea1044090804b12822c4a0c1c91512822c4c17f83ad07be1b543418183016a0ca61cf8ade823f0bd4702806d16be028408f8279162605f45ba84110097066c02543199c061a040afc6c50d9a057a184c5c311a10bd6050806d1686250457582d711e2108c594819b048f091c178c0cf1679091e2818549093203342a9813f0e321c6c05786f31b0e1d541fb8e3f08e6091c59b42d78142132c1ee827900620e8a16ac06d150214ec5444281833210646b5424d9ad60ebc348417d821e2d2c1d68afc82432d7c1d38b748223044417f83011555044647282f711b9028608880a107ba132c090817c81d328bc1d48a50814301b4088862b0f6a02844c5896b12ba05247028759127e26140cc85331b8a03a2050c1110c56132c03683570242377432183a5014228fc0d9c6e914a10486702811180da2f0a087c3a9074e2bd2082c1110171035e1e88644817336241e884fd1c71024e1e881a7073501b670981b306e2149c31183dd1bde1c7c1d285df0bd617b41b4810f04ce01b441d83290c6e024c17985fd01ae0c5c15683df01720fdc23a40d787ba0e8a049c4cb07c2080c0ff800b00260f742a48609020a04842558093035e1fc43f980d70fe904860ec8121032901b61ee871f0bda37bc1d283710c46362431b824d073e0bcc1ee854906420f7c36a8683050202bc2b68183033201b2140c2f307be1b546c3828107ee2562140c5490eaa134c0a48848849b18241cf8105840607fc0058019020a17c4149424197ba05cc1bc40b98daa361c36986b30a921d54269814911de2cec58d8ae914fe033405c416b88ce150a008c01102d635ea107c29305c106ce70983dd099606cc07981f502b237bc38f83a50bd617b410781bb014203b41268149187a24e441c420f87ba1c7c2f685eb0996056407981f5041e377470280ed04821c7c2f5800d1bd215bc0cd87d8841f0f7438f85ed0bd6132c0ac80f303ea188c10782d71b1203b4120c931125e052449c8c3c841f0f740798373099605640fa820f028a0f7438f85eb001a17b4265815901e607d41d183151bd231bc71582ff1049083e6f78145048106ce6f783a5041e02840d9824d8e3e17ac00687871bd1083e6f784cb02b20f741268ddd07ae07c4107836705020f7438f85eb001a17b41d182d50dd21f646f442d5918a288c506831705f631ba126c24d05aa0b5e38f85eb001a15246f487870f22035c3c642d58e3e185c309856f1c56066c18c424d8996056431183dd1b1207c4126828182920514498424d9bde09061c7839f004e08e60008c7881af052406b423181a60934074401587ea0052107c5030a0e24f20d9c19905aa0d5471241a98612009a0afc343056a0e1206bc3251ac63a0c35d84e109be035a08dce030cda29c2058c1990a9206cc16b8dd280db05243ea406b95660b52020cab31c0500ee3488dda806b00ec058898900da01ac5888a5f0762104c07786d3006a16f41cf8adc806b00ec01a80b1041d00ee058806d00d6027c0af893b12b606643258987095212e44c186f1130203a406984ef081a1a3c020864115a60cdc10585df0926120c3f6845903ca046c01d415f816201b4035815f0c962c3c52e819907620cac59f415f8a2601b4058806b02be083c6ee81a9073e009c2de86d30dae03bc70a841307f9083e04f802902fb1bc4278817c83530eb41d88a4482fb12cc034805082bf027c51581990de213bc32183a504720cac1bd40b19c0a02c2036c06b013e2dfc580817d14ae057c04f897d0332144c6ee8b4d077201b4268415f813e295c0cc815f013e295c25484b900522de43788b770c5613c40208069041505f604f817d16fa06a46ee80b083532d94702842d169905f6035809f16022dfc4be84a916f2381425c8819169a2ddc1058109819a15342898e8b092e103433a86f302120592035c06b0f6a394404f817d005300a441d417d848237da036c345165d01ae4a0809f0bda2694105817d1ca21ed40d480350116192c52e8b710b521794035806d05e62a5c3658b84835310ac4c34035806a2e2a0bec09f02bf00d45be4129833606d2071c3d102f902c604f83768117057c5ad40418196103424b8ad280771824236804108e100d601a802d0075022604481a880d318ac3ac87b5046202c4321403b81c60f1c0ce803b06c206743e2826700d100ee105899d124e143401d83c113c500ee201868d1c2a022c1f9402d807638140164031896e0c5c06081d902520634018412584fa174a01dc03505020ffc01d802c806312dc18b811503b229cc018403b97ce057c01d864b074e066c2a3837f12820494169820b041e2d04588832505fe0f7c2b686d30daa02bc36286cd0d7a0d0c1c2833b05ea09bc1038a99062a0ac2107c20b04ce02dc1b884210402114c44c882d0ff60c94066820e80772f9c0af854706fe00ec5bf8941024a2c04597820b05e2033c5bc42f1864a0ecc2858499019a154c38c86c50d9a1bcc7138343070a1394165848080772224133402d806a0ffc140802c806300ec21b402d805a08c43da862b02e20da43ac86410c86177c058820b05e2192c214803117110bc652b803116f102c625b83170182045423884330c12) (q (ReplayFast.packedGroup 6 0x20c0dc851b014213641f8807102da2abc30f84f901d20994080810f12820fdc30d808d0986151c534811110662c24586814f0dba074422f80650a8607240ca4111864a151c13282ff07be1b4c36d86c50d9a1bcc390834907121c8c272853703662e0a074c265020201c40878941014200bc0dc851b05a60f2c26c83f10c3602342a383dd10d22bd40a78e6505fe190436e807d01d22d52050c08d0a8e04e470186830e361c8c34286bf005e01c413283dd128202846b18aeb10aa214459b811b1cca2a0408883a2814309940808071021e250404685470272380c341871b0e4600bc1ee886910d62bd45aa8e6501420e8c5448111862a1b2a046c1b9020201c4020854704ca1dbc3b888f911e2053c4a0861b11ca0bd409c8e650c8213e408886dc80fb146c26c816d0986023420281cb0392150c232802100fa105c1ba82510229044628d84d907ee05b4261808314d2117c486890f0a8607440e489448203381403840e9957e1c8a073c4af04f20bf2038c265005e060c1ee804103e6151c0dc80e7054e01c443e887f14a22d2c48082191b920c0c09c8e4b04d101c6017826501ce0a9c0dc83dd008207cc28d883b09fa189c038833101d218fc0808139032a0dd413584410c05040601783dd01ce20ec132804103e60a9c0388627066203a431f861b0306151c0808e030d021a1407786bf0222358c524411189f2358453d886911f2031c06586dd08c62d62074c14f04623362073c265005e04440dc851b008200bc132865d0f6a18ac3ac82b301d219043f488a10ede177c130408181920fea020c32b037208540b681d90102069428d8265134a00bc073817d07ba0bc40a886c9001a055c0208afd10fa3994010837501b60c74160811584a6180a020c3dd01ce269413282150372146c17886c9001a04e408a826515ea20cc57580411cca0bcc4c8411587ba09940dc821501ce146c17881390a8e380c34186d5134a00bc0be85bd004e135c08a415788b6055c43e823190d20c94428421587ba2694073802f07b609940be867d029e0394009820500321fa4419887d114221a442880f101a60c9463140e780d600b40dc817101ce0764040867d0c560f5c4d7845a81cf00bc13280e7022321f443f82b281cf099401781b9030626941ee80e90cfa039415987e910662284069836500fe0bec40040a18a8e0282023c26500d62e2c45588a9122a011c159802f04ca22a4455806b17160f7419b81b900d609945c5851b115222ac1ee816d03b2085404081a505e20dd40a8818d063a399401086410c06036c27c82530ee5011e1328915115222ac0358b8b03720c4c25b8047083a26441f384fb0b7618542fa402f9bba039c1ee823103e609940dc83190a36394430d839f027604441df83290a8e009c0178a4911f22bd40cc84190ac900be728801504ca00bc14087e901c20e3c1ac402f84ca233c1a8802e8653099411880e716be245453083af0332086472882ff162509e62308083080212bc0a8844e84630c640e9c1a707a2111c0e9814e81cf06e419482791ca20d5c1328b0b033219f42a381b90632146c1cf80270276039c4348af5008e053c5aa83910a12128c1188b5881cf06646b5868b01de1a0c36981b5015e12dc23880ad01ce0f7a1abc67d0632130c13287e9029e186c1c885431cca190422f86dc865306e41328b5f04f229846b583af01de39443698b130b7a0ca2195c06b00590c66132806b005a2e2a0dcc06b04ca00d418c832b0f6a00540dc87a3056506e60358265006a0cac18c87b5002a18ac0dc85470c860e9415987e90e7e2142159c62b05650d5629c8482821f2504087435191f20ebc46741b984ca01ac01a81b90c5622a445582b39cca19020dcc26516be0cac5308d6b01de1b4c1d7806b006a0f7445488ab03720acc2de8adf073e0cde1ed814e837309941958a6116be35ac3468e1b1c2a0ebc4c58b131ca22dd40dc8b428657381418cc26517850bd619283a906320102074c3ab01d10bc60b681d90a510996709826485af05342bb42d5875e0862132c61900d600b44528266848f054c20341c38c9235b2020c3a707be0104369852f084d01462598050836712641a841838332066c5284177862a009a08fc30305fe29e2058c115004d028617d8040812f1024013406d87a605da035c0a11c8a01b403581c3012e02c428188530a0606ca04bc1c30292025c036811f1ca237740c181990a7614cc47c8af5082a1a020c1c06d00d6047c0e181491ca237742818a2f030629220e1c09700da01ac5a18a3f11e2070c59483ab07860bc20e1c06b00da28fc0cc8b43012e23c4728824715d5025e036806b014202c42818097038626941328853099629240b8806884cb14ec1328a2f009629420e1c0970162140c036806b1bba070c4298a48838701b403580b1012e052472885030a7628bc0c1c3ad0a920e7c01384cf124216f204bc0b100da01ac1ee8a3f0332269457583b1012e039456781c30d16361c1d1875507ee045204bc06b00da28fc0cc8ddd163a358407786d30d161a0c05889a515d6140c04b84930142152426581b514e202bc16a8087063a048c18e80cf08ea0c242a5894a816301b40358b4314c2052408f80b116e9047e0368b4300d6298429d8ddd16bd01ae03682f51c0a047c28182d7030625040be832b0dd2) (ReplayFast.packedGroup 6 0x7c368408b805200cc00188cd134a00a40198a2d005e291c51e808f05ee0bec50f8a13011629744a3839f149d023e0148033148e060c0148033147a28b41d6802f011629746df87050cf20f7a045c31d0fce1f94032ce651321010628781408007000c3da80290082000c31588270c860e94032819900c200a403f8365023d019606480cb109d01060018065005200cc5278a3d005200cc0cd802f077a29743f387e50565000e032802900660f74047800300822c6c43388650242022c30d84870bda04941d14041805e00a431083af049a01ac181830104ee009c014824d05e60f7441d85ed0c0616ec0208849109a049436e4041805200bc74d812110f221ec0208b7080070664014803307ba03cc21783a30516000c0408af2811f00bc014803307ba01940878a4f148e1f943f38a3d128e297430d80e107b60e8c020837480cb39446ee80f30052023c03282ff073e078a047c03300520344014808f0066025c523819908aa0cba04bc02f006600a41ee80f303e6018412683ad0fca1f9c51e83df0daa1a0c6c38dbf14ba392c1cf8139012d0346516824d15e5023e0878ddd1b6900ce4a080328083186c30a8bd707ca16dc020403380660184145808f009d019617b830111c5013e1ee804b85160e8a019c1111c0a0184019802703b2043c1ee8375010e0142019c01f00c200a40018af311ee0bfc0148b490752066c4328867005e0f7458d83df077a1b4c04586cd0de6186c732864109f21b7408a8a690ba6039c5ab826f16a603341c585370575000e0178621004e00a40018245105e238c5748afb064a251c1d38b0f0c36399432086dd00ca0f7c179811f0606019c30184930b56170c583850f0c621d1c3a4874f0d8a1af46c78349067613940198434800700a40178621075a042400182f301a20bfc3b6876b0da223bc06a820b1cca180c2d585c31216143c318815f0e8d000e1d68029005e0f7c36986c50d9a000c3b6876b0da223bc06a8343070a082c10f82cb1cca234c16983151a9d000e01783ad0c4200a41ef86d30d8a013c36b870d0daa361c34186f303060c540b4804b108e2cfc33280cf0a922cec0948e030c621334066813d0b5615f4301815b0005012e37986cd0d8a0eb4017802900960c94713838906860e142728537019e0b241658483170d05a611b802f00520f7c36b870d0c42186c169861502d2212408086cb0c062cd42d5850f0c6105a61ef86d50d7a1a0c36986cd064a0e246a6833b0a5e18f40b4419f843e0d0a0c1c10f1b6905a6015812882130eb40178029021e0f74593887b10f223fc17f83df0daa1b5c6c3870d1b7e2dc47328375062a180c2d585c31026143c5b541058c7a09d41c540d185fe0bec469404f8442013a03ec10503f50186017806100fa192c014810f0f3e1e844bc80d1056600d4090896881a300a401789711d3625a203ec02f1bba01f2030c029005e192c0c1893c80a30c5c060848a809f05a41a5402980a20344027806108de06ec1ee80290de213c40344051873e067c01380d1021e013c030846f006a15240288109049a372472882f706f5067e068810f009e01842378de5006904266ee895e80c308bc027c04f01a20f7425f88190aaa13bc278806106fe020e034883a80c3013c3f681e7103212a4068810f006a130425c8051005e28cc4988a37147237742a6840d1462020c33a8bde809f067c7228109009e066c068810f006a01440d9404f8212013c068810f006a0144457806103490426027805111d1013e068810f006a0144084819b009e06ce702856f1261013e028810f009d042602883dd036600a44a084a909720144084802e83673814519410992c22b8c58a8b2102122c8a0cfce4507ba09547234161886603041f14085855a009a038c45905750146068810f00a2048403840519c8a06cc01780d1021e00d46df87050cb60524282805107ba1ba40cf8935118e0214014816100d1067e702819e836700bc068810f006a36fc382867902920af40ac83dd02ea0e7c0138299053e0f7c1d28c79036607b4720867a836700bc068810f006a36fc3828679057a05d401382990a0a15240a48e8306460ef40cb83df074a092c1cd40519c8a043c1ee837701e60f747028050834b28c440c88e6832b0bdc0e24183821e0f740bece0506ed05961ee810f06ed055e18e830881cb0674072412190ae00ba08dc09f13e9045628d82468223192c017410f8c5e0992080c5e90bce17ac0068576804b00945d840e98c9639c2050c1bd05090236311878480cf193403340838a26059203ec62f178501ae0b38e1d1ad5011e30f8d66805f00bc132806b008e01c67228034808f03440174041824a38b2017c265008201ac5c5802f16ea011c45588a907ba0acc30d812108220e8c73286410dba01941ef82ff024a2c4a032c6d30d9a0e1413785d2808301ac01680410a8e00bc0dc826500e20404032890101060b4c1e5861b10fe21f41ee8941029e399404686410db61b74390807d0e462db2041c02f04ca01940dc80411202040403880831282023657e817d03d1020e0a9887f10fa151c36d87210e46039c5b64065814201c401781b90202146c16983cb09b20fc430d808d0986151c13283dd128203a40328aeb10a2053c73286410dba01f459b87230e4a19e45388a8108be127c72540658142)))) (q (q (ReplayFast.packedGroup 6 0xf1c001886d04cd00ae03783c70006151c00a819b17ce07fc101807d1122381441e885b064a251c444851b01721d8c4a0882b040a00ac2578727110a114c24c80cd18c900ae03783c70006151c00a819b17ce07fc101807d1122381441e885b064a251c444851b01721d8c4a0882b076615d4102816d11022abc19a84f90e321c6c53486c50d9a1a0c35e888508a6067c08281b5067603340158c6681730c5c17882b1027202bc19e891d036d01f60378201040a0f1c00a800314ea20f419286191cc622241f0882b0292321410f83710ff101be1e38be706fe0054037861900e3146c30d8615020219144a084c302da039c12281110542144415486030a8611cc18281c909ae392a037c3c700de2504038802d0a061ba2038c19b00062cbc03885030a8e000c39384af165a12641b5813f0e3602bc6c381b080e3000c59583350e36361c38c86f30936140c07985470006133409f83f7015e1d2c2398b2d02ea01c2037c3c71c0a099c03780031212082c475894711e501be1e3837f17ce00c400a403582da073c3b98456802b0f1c0be80350aa200541e381f51c0a01bc0fd807c80df00d42a88015078e07d40fd806e80fb14342a3807d0e0a18640dc407d8006196c34384ed1c6e2d12037c003028e151c4ba8e030d0a1c0430c87f712f900d61e38e0506ee000c41e826680530e840134015878e381400a8e3d06ed0056014806f028638141e3854700060e8c00a8493006a186433e83170c0e3994448819310b6066c0c14035878e00a40378e050006051401a807d168a05e45b4407d8006066c20783bd16a101be01483c700061e543cb80ff1c7a0f4432180b900fa07ec4bf861f0226038430d860900de25f207fc3c71c0a00a407f83c71c0a045630c837681ff000c2a3834512fa140c4b680ff12e900a61e3817d078e000c4b185471c0a2c5c0148619022906e612c802c828b005424983d8802b1434001874d037e005208ace29165d005638e8015168900a600181450051039e122811501cd004626480108367090c1fc41ab857219120d2cb4f000627920caca590006267a0c9c2050406024c43641839c0209ea0c0c72716c105e600189471c5625d20bacb2d11d6033457241698fa61a020b1c62f06ed056e34886ec829f0eac2af41478c320d12092ce45024905060d089e8824b053c3f6867b03d6147c09281411256000c4bf4141824a053c33d851f0fda07840f584b51b2605040018035126e215c4b14141829e19ec27884ef0fda07840f584b51b26020c0a7867b09de190c3f681eb024a248c0f0891709d60e7c6ee83870722009c48f891b1c660bdc0e28924824b053c33d851f0a021fb40f081eb096a364c09281690282000c2a48145044a296a0a0c67b0a3e140427787ed03c207ac4ee89f9134201d40c989ef1c2a0e7c36b80271bba0e1c4e78b0b0b7904960a7867b0a3e1fb40f081eb096a364c0ac8125000600d40a08de50ade066c52541418cf614043f681e103d60e7c0138de5028a15240018a3502ea0af414c829f1d06081c104832314220c740ef4125829e19ec27884ef0fda07840f584b51b26020c0a784b51b2619ec28f84ef09d61fb40f081eb09720e7c0138141024a27544cb89f1028e153c0b181810c4225ba0a0cddd070e190c1d283911c6605040ad85e113c6272c0ca89fe82b727444e0819513ad0506749813d132605044ca815b133505a601a8a0682cb273c0ca8a0282b718842a681aa829f384c74e8a1b096605f4167414194ae000c4ce413d94a6000c4cc41298332292a092c0350235048631589328197032c3e440d5898e047c321400d8bee003410180d48197000c44640458fae0114065411f8a860e640558bdc822319042e986dc821f237c00188b882130a2c06240df9606000c4e640498b3210c402440d585ca07ba01fc03f008a11ca065c5251cf6076c1be409985b2173c04b404985d2012204bc2a31cd5023e2838192811703344f9407f811601fc4e283a71385022e4f489c70766278203fc3a9075a277a035c06b084a0324069890280d7232452a80cd1451019603288bd01a622e2032c0c901962722030c5110a8500ce1b18099051a0cb2017c4a508ba037c71940298c322cba00ace1509d9000e00a862b12aa00543158033005e000c0bd8029021e192c6ee8643074a0184574884d109228f40bc82b3006901860198015000600bc289817b0052043c4bd87e70fca293c159819b077a00d2019ce05002b000c0bd816480070444030800300ca0d9431589550c56066401980291bba00543ac806b00fe022c0908a7f05f62ba2045ca9705f62c3a03fc029104606640458121033200a403f8ae901a62cea045cb8714de2c3a035cddd104618ac3ac82b3105e227455887fc80cb000c0148033147a00bc01480330fce1f946ee82b3149e0d4c52e40038006022c03289a5005e00a447b8621075e01ac72886d080cb060c0478061010e00a401983dd002a0c7403283db012e2c6c4328121029e2d6a04bc3dd1076187c1ed80150052115401781671ad609343468e1b0696087404b814f01c20d6c2dd826d05ee03461088026812f21e474d884880cb0c7401980150052025c58d8865024201945ad4097863a005401483dd049a0e7c01382f7105e01941ad408f8052115401788f711c61884126806b05ee) (ReplayFast.packedGroup 6 0x244043815713f6143c05880b5011a1d643208a010bbe0104069840d038e096c1aa40b5800a0a0c25b80cf01e2049a058c13b1321023e17b8053075e0d0400183dd024a24a41ef86d71c2a023c08a8a0481230bcc00183dd024a037c0ad831d1181014e0928053013e0412029c1550122027c02988eb036604640c185470332377458b801f1ca202d457281690369014e0aa809f02462ccc0c18015023206642a38091003e37747288b1715ca285c345868d0d06386c0da86f7015e29f40f2831d00a605e2048c09f02aa024408c801513a902460aa81231666142c58f89d5009602443da8b1702ce0ed40bf84930bda05f4303409182aa2b940dd81ab02aa2c7c1db89d50a8e048c599804b0a16002c2ef80c9012203bc38c8553092617a42f585e7165a0514130849511d62cac0a780b102ae36ea064c1550192034c47580e5165906ce00a818382aa027c4ea4179815a0a4a0aac0030c962774091c00b04cd04660928a3d0016027c51a864b04ce28fa085c57b0b32090c2da40db8b9e05e206ccb6701a3000c4f6409b829a074a028cd2f02320a5c6174009896e002402882330182048c541809b00a301640c4895880130144004809b9b7602c2004c0510136002425b81bf030611d42c5810b0c11026e06c80db096e07fc01081551b6d014625b81b301a20c740ff860901c2026c0e5805083670c7402941758afa10c40d94117851605d2061c28b022d014e1458052804f030c013407180e2009a0f0c28b0789077e14584e883b30a2c1df405180a2009a0a7c14f004d0166145805883a70a2c6b840178516005a0e8c28b047d028614580a0815b0a2c05641cf851611220e4c28b09b5070e14582dc837f0a2c6d141bd8516366a0dcc28b1b3106de14586a883630aac013419f855e009a0c9c27d004d06161508026817b02f401341838516085a0c0c28b064105f6185802682f30a2c14340c18182009a0bac4e905be028a0adc3ad02b500ee1d5803a822f045c0c2416f93da0c944f240cb8002329a02ac33901960a7c02a41638b9e03ea089c2450225030e12280c2806b091401a4111848a0442017c245005d058612282d682ab091420540e1848a03820a3c245090d05161228e2c827f091420d413b848a399209cc2450db903ee12285768043091401040b381f60e846d380b3089200240038d9b078e04ec0d682da8233353461b828f1a81035e1b68c8c81970c7c6a68299186d031619c8cdc80b72b543ae401b9756006c5c64055853630ba00ecd15053a307a00cc7771851004e64582951901002e00580c50032216c0098891107a032c3de80150fba059c00e8889029237bc1d2816e803b031400580130c32224200cc0c50016004c448883d01960da43ca850d0f7a051c00a8547044a1f72009c00b018a004c00c87dd003a37743da809502710076062801302c5006600580c50032032a009c0c50016032c0098019802a1ef2009c0c500161f743de81990196151c41e820303fe04fc42d8e9b0c4221b4728839f1056009c50b89670d161fe434181b50e8a02bc02d87628017002c17980cb0c96000c062820303fe08043e68aed0f5e0bdc17f82fb004e1d7c06b85c10b5a0464136400b8196192c00187cd018a37bc1d2800315da1ebc05b87c10196080c0ff801d001600641028013028a1e9c30c80930e7a0e8c02a849309321d7c0a7c31702c10516001801d0016006400981c50e2e0da46ee8775029e1ee209fc5730ace02241b4861c827303143ca883d0f7a04e41f48890827303143de883d0f2a097c30c88888197049406580c58742009c1f5820303fe002c00c8293033a0312082cb310006276a073c1f306b102561d28daf01d5022604a862b02e202e41e081390ace15cc1b489af12920d941d283cd07ae04141d18125003a00640d6835f08b2035c07381ff04020814001886d10561f74446819b0a9e151c09f8089028a05541618b95192e0e0c29e82c90d2626d20aac125032207cc18b81ae828b0514161819105d505162a3854f03360ce41c18533068e05ba044c7dd0ace146c26185c50d6a06ac3ac84d90bbe17ec4428155011209843b1413f8fba20ac06b80e7040607fc00c8201040a004c28d84c3027e05d40a286b50eb2136444280f102aa034c6224175849208f4655819117c1051669f8cc51a320ce40c5819104762f1a09fc51b09863264677818b032213645ec86b5048633fa09cc0950172044e1e08e051bba1ed40d585e71c5904161e080950272044c3de8e051bba1ed408241398782025431581711bba38143da81ab155e12e43e48e64822737741b481130c961f32089c3c1012a18ac32183d707aa041673281aa81ff2da4079c00313dd039e41e80030f61035e3fc80030f5102e605c856b01cd02e60b8862d0ad22aba054ca110006263203ec2a91cd501be080864080b70c741494053954212dc4ac86090b761ada018c8c3002a2452015c9e5133e1bdc4e640158062074c00a803100de00ac1e3800310da01c41d1403180de00ac1e38551000600c4079807d034e064c1e880e31bba39446c480d700b6189c2f5810103860ccc04980a90496014c15082a506ea16ec136407d806200ac1e3800316ca2c7c0a4827100fa12645b140318062108c00a403180560f1c00a8003074600c447d407d89360602037ce3d0056)) (q (ReplayFast.packedGroup 6 0x4a204cc141132d018e2c3800b004a13d46b98138804b1904031803f0a220092046c133071a1bfc3214081800602043258a0480a313d40284037814600dc1704083824a000c01589a10c960652040ca0700062dfa009c0130102020a009c00b04ce020c046833900262e4c00b408d9bba0e741ba831d175a005c00040818016020430386090bce0be400b80330672344c1488cfc81072ed411180179ca20142000c08300f2097402581251bba000407380e3016e024c1e88059090a19246d4400180963774041807904ba014c0928017022e36a404981f3000208e406280ca8107012c0298125000e37741078017022e36a401982c701260ce40f980ca80ef04d404c406d8272018e0068640806f02ac6c8402195da008403b87b500960dd40d4807700161d44746859d0c4e161c07d819301190086010828300da062c01b801f03920e7403181df00b202344c884b705ce049a031c09d003d0086036818b003e072404e839d0c32020c1ba800b0c3601b40a981510c2a061c01b801f011a029413f802103be03ec11580dd00c5020e005861b0c2a01b41ce80b901f609fc046406d803e07241ce81250016056426186190c3618541bb83bb01362ffc04180b700d9020e041809d80b207da04dc131025e04cc1168160806f0e74005818d006e056409781330c32186c30a809b06ee09fc11680fa813704c40a883bb0735023600580590bda180c31b808d013a0df4005809d06ea02e404d409d80b2180c2db809b8ba60512046c0590bda180c2c386370016052c0a3407980b20602028c38f07260e5c04d403b9176022c46488f3024624243b18e9b11f6023410581250076007c0f980e90a66050c028851b03c2186c03c838f01c1023604588c90246242442b88ba8117023405088bb14da022a046c0a10a2a02340ee8050811b023470288f2811b05ec091834106ed022e105805104b21bf40778e2b11e61ed46ee8e0511be23ec27388c8810f0e4c025407983b20d6202cc311061e17b44148aed06e9014604f88b1000622b2026c1890361004e0098c94808b027c0224049833a023201fc203016900e6172811e804b189c06a40238116271a00ec0f919a2313407b8bd4803327e400a8b80800f001c00e80191bba06da00ec1cf007e163c0ff8086800f041c13181cf000e06e400c80db0c050066056810704c6093c11b81cf0072008c0c48059003201e40288777004a0a5c00e85811a6a01245f540258312016403c877707de07f40838263049e073c01c802300a6072406b8d3717ee34846aa812d013a10c402685990afa030c32a8025064e07e413985608033006414e828f018e03f45f74019803230b45df8c39184630ec15a84310afa166410640198522007400c8c2b177204ac0e88174815b01641f6839d0165021e2e881bd010e02b2063c28f0eee351c68d817517dd030e0838237039e00e40c4805900f22fdc6a98d211aaa0134113857d0862009205bc1a7009502d62cd816280f306246188c350b02073c01c8bbb039230140118107046e014c131824f18663084218804d02161cac39786e30cc201e2058cb4f002a2782050c907002a22ea04cccd9193e0ce4639409786ea0ddc0c6826c808f011c6204091931a00ac4d3408f800600b60168b7c810f04e41c34083824a12ea040cd051a960ce4647407593e600ac4cd4069805627da023cc3d06723122020c30d172e2e3c19c8ba280030fac000403b824a23340158906800302140258001014a0e5c1c78393018600ec3c0814d061e01f201dc251010a012c1c9838f072e029401d8377061e028404b835d09ee053201dc0990e3d00ae01d8047005601040d083ab00ea05c404483690c96000c4e7808100d2230a03ac03b008e18ac320802b0c96000c029800b024624ac03a85e90226281a020caed0f6a0102015c02b07ba049404187b50349020e1ee805300760dfc01581bb0006002c09281a5035617a40898a05010601d44944083824a0f74015803b0756013c0d2817106fe000c0d0808100ca06ec315808280cb0494460404f824a037a023c123008300ac00183dd024a069432589e68077049401d80d10016099c32580f3007701046ee803a808300ac001800b0c96377413389e6807700ac1ee8125034900ae015800300a6049401d804114123a6c00f89ec808300ec015805302ce0d040dd800307ba192c00f89ef08061a3470d8047107500ee311802b068206ec1ee801f107500ae09183dd00563944025402b8056192c001816500760ebc2f584ad0c8213e424780c713a603bc36983df05e6181a01dc02b0c960ebc02083df05aa1b4c36d853101de1c844e980c70076056c27987230006048c4fe89cf094e280a01dc02b075e01041ef86d301de274c0b3803b0c96002c02782671201013e00188c3016e075c03240418056192c180800311860f7418082f715da043a015c02b1ca2013a015c04107ba012c0158def02ce0ebc0dd800307ba049406f81f314120bdc0e2862107be0b5450086d3032e03bc36289d30692031c191839b015a1232015c167075e0d040dd800307ba04941ed838f01be07cc17b81c507be280436980ef0d8a274c0918a090c4200ac1a589ab05920b4418e85eb1a710106005826707ba0d041ba800b0376049400183dd01be0bdc0ad88c1141218840478167075e) (q (ReplayFast.packedGroup 6 0x17a40a28007003e17ac00d85df0c12124c01481251c0a002400980030102003c03f800100562822000c029000601fc000820700a6049432589cd140205bc0d280650676033400840138002081c0298125003202c401d8013004601fc4f989e9064a0cec008c6bb0d8a1bcc3758e2680130024000400f824a03fc32580d8801b00042c58007033e003430e860d0c8217e41318bbc801b00041318615008a0002003c005000e0002002c3eb0002001418e804d04262562002c00100f206c2000c001005204940918005001e381400884bb0c8e020c090862b0c821ed4042800d0bf608cc3ac806b01da30046218bc118a231146208c4f048601ca008c123000200a4002800f1c0a020c3158643069a19043da80530bfa08cc3ac82cf00d603b4023400f805205dc0074005802a008400a800b000a04c400b861b0c2a040401240058002007c00a8029024600441bb818b001a083c16f801d000a191415b843f004a026c0868606804b0034005861b0221001600e8629002a003410782df001600142e68144800b189c00a80010052048c0088377031e061c007800d041e0b7c0058005017e00b404b401d8002007c00a8029024600441bb818b031e061c007800d041e0b7c3208643014e017c1ed8097087e170c02e4011802a002c413801102760562008c123000200a4006820f002a381404181250976377409088270f6a18ac16f818d014e02241ca8011058a00940b5801d021d00460068001041e0054044800505060c6c41382df0c56029c2d1818f0052381409284bb0f6a1d640788e530021009616f800d058a38cc0358c47015a311200ac001002a048c01480250106007c70280271af20ddc0018125128201fc0058053019e01c4040802b00ca013c500816f05fe03346a48ccb0396317a015c003024a192c01889cf00ae280a012c001002a00a4092802503e6007c006820f0116048c01580af024a00a400c8e050162002c0298941019e01c400989f700fe27a44e3811b13e6008c2858545064a126408180ab06d5009e16983ca804b000400f802500560034107802f024604940008029003202c40078237001a002c02980bd05a60f2c013813f00f6004c4f4832519ba32f464e809d17a100be0008029001e0054006820f00160b4c41d84ef13462b441358257004e04dc2a0802f0036202a017c00100520034017863f05de0ada017c00d00a601dc17680ea804b005400087b51bba38140208037004a18ac321834d1c0a1ed400a80010052014c023875900d500ae00a80010052048c029812506ee07d431587b51bba38140208643069a00dc0128047019e01aa012c2cd01da06b47194015801a0004060820e8027014c092801501b2251c5be400182460034012809f002618ac1bb802b041e000401a811d0091000600680250056083c04f8123002618ac1bb800f0002189c005804914ca181c016c5bb020100ae04f80130c5600e2009c09f0c8600ac012800d00a61d64017804b000237746c4838d001e004c18e8157006600b403a8069092a028a016c053024a00b2017c00d013e19042fe85f90eb60002015c09f005618ac0178039801e0c7404f8035801a0002017c09f0246009430d800d0016083c07084c3009637741c8837717f6076a015c00b0c3618540374025813e009408b82df0176002c025803d005e048c6ee837703160634006808d0126003c010831d096e019c093800501e100960258ddd001e02340068025063a083a012c00d0096024c09280e6803701647464017801a0c6c021815c801f048c1ba400d8036048c00b801f060e06140148035004a003c006816d1c0a01440b981d505ca0902006c00f001a158c01f8025002e007c01a801b02460c1c0c2802900aa00ac0d783750322063431587b50c861444020803880ab003c0128017003e00d42e7801b060e0614114826d031a010401b85ed0511003e0068563002e007c01a82e317ba003c090823480a308a41ba400d802e007c01a800d17ba048c1838185014200da015c123002e00a402980a9012200ac0cc8a95077a2a4a012c0350b9e005c00f800b0b0e04e4012403f806a173c0058144806b006c02a8123002e007c014864500a20ae401f818b104e0dd413582530c82189c27c84fd001616ec031861d034607341e4803480ab005c00f80290c8a014415c803f0036048c413837504d614443208837093e268a028c0170c8206140058193067e04e200dc00b04ce005c00d8e0500520dda01fc017030a180a00dc017003e00fc1a781590436005c00f800b0036186c0c9806c807f005c014803f02460dda01fc017005204940f8801f060e01040c28037104e1ed45ee401b80c22f7441b4017802e016400d838f00a2190a00dc04b07d6005e00b8007013e002c03e838f1bde37743218645038618a431385cf01f6161c04b4017813e012c003803f00a6021c02a801b002d015602a805a810f027c043407d813e012a01fc03f013e012c1c78def0296394403e403f813e002c261861b0c2a012c1c9838f072e00fc24482db02c2119c1f3403f814a04244c8803f0eb501e612e80788083010402940b3857e26d2056c2b5188501a609280690329010e021820e8157057c38c40a3827a00ac4f8402d8006052401640a189862a1204ec5c90381026e18d81311c6603d204cc0990336) (ReplayFast.packedGroup 2 0x91800700520014092800d0c06177c00d85eb003e00040418095000627dc4cb807504c21d6c45d4003824a001c0148005001a182424986030bbe006c2f5801f0002020c00185e7001617a40a28007003e00a404c8053024a0ef4047400381fe2e0452d8b7b160a034c0594001800a003430185e70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21119 : (runProg 6 (evenMask 217) (s21119,get4 s21119 0) p21119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 30] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h92 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3205 u110 110) u118 118) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3208 u110 110) u118 118) u125 125) 126) u128 128)
  have u30 := (R u94 Z1519 94)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s21119 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4302,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1768 102),(R Z6885 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩,⟨⟨Z178,Z4554,Z178,Z178⟩,⟨Z1089,(R Z5349 u90 90),Z1089,Z1089⟩,⟨Z2021,Z7196,Z2021,Z2021⟩,Z3451⟩,⟨⟨Z372,Z4856,Z372,Z372⟩,⟨Z1215,Z5545,Z1215,Z1215⟩,⟨Z2242,(R Z7419 u118 118),Z2242,Z2242⟩,Z3710⟩,⟨⟨(R Z589 u28 28),Z5023,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,Z5780,Z1477,Z1477⟩,(R u49 Z2528 49),Z4066⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4360,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z953,Z5219,Z953,Z953⟩,⟨Z1840,Z6947,Z1840,Z1840⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z221 65),Z4662,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1123 94),Z5421,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u102 Z2077 102),(R Z7300 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3498⟩,⟨⟨Z398,(R Z4910 u78 78),Z398,Z398⟩,⟨Z1248,(R Z5599 u90 90),Z1248,Z1248⟩,⟨(R u107 Z2275 107),(R Z7508 u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3762⟩,⟨⟨(R u45 Z634 45),(R Z5070 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 (R u94 Z1560 94) 126),(R Z6247 u16 16),(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,(R u113 Z2605 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4444 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z5247,Z996,Z996⟩,⟨Z1870,(R Z7053 u16 16),Z1870,Z1870⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u102 Z289 102),(R Z4763 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1155,Z5448,Z1155,Z1155⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7325 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3569⟩,⟨⟨Z470,Z4937,Z470,Z470⟩,⟨Z1360,(R Z5640 u90 90),Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z7584 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3825⟩,⟨⟨(R Z747 u16 16),(R (R Z5102 u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1605 127),(R Z6732 u16 16),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u120 Z2672 120),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4490,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1029 92),Z5304,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7110,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z3357⟩,⟨⟨Z334,Z4820,Z334,Z334⟩,⟨Z1183,(R Z5509 u90 90),Z1183,Z1183⟩,⟨(R u43 Z2214 43),(R Z7371 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3632⟩,⟨⟨Z512,(R Z4980 u90 90),Z512,Z512⟩,⟨(R u92 Z1445 92),Z5708,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u49 Z2505 49),Z4008⟩,⟨⟨Z812,(R Z5128 u78 78),Z812,Z812⟩,⟨(R u94 (R u92 Z1652 92) 94),Z6793,(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,(R (R Z2809 u56 56) u63 63),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4320 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R Z5184 u78 78),Z894,Z894⟩,⟨Z1781,(R Z6917 u16 16),Z1781,Z1781⟩,(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩,⟨⟨Z185,Z4566,Z185,Z185⟩,⟨Z1094,Z5360,Z1094,Z1094⟩,⟨(R Z2043 u111 111),Z7219,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3460⟩,⟨⟨Z381,Z4865,Z381,Z381⟩,⟨Z1228,Z5556,Z1228,Z1228⟩,⟨(R u43 Z2247 43),(R Z7430 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3718⟩,⟨⟨(R u92 Z599 92),Z5044,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1489 u30 30),Z5840,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2551 113),(R Z4071 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,Z5225,Z962,Z962⟩,⟨Z1847,Z6964,Z1847,Z1847⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u65 Z232 65),Z4698,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1129 94),Z5426,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u120 Z2083 120),(R Z7304 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3517⟩,⟨⟨Z405,(R Z4916 u78 78),Z405,Z405⟩,⟨Z1278,(R Z5605 u90 90),Z1278,Z1278⟩,⟨(R u45 Z2297 45),Z7547,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3793⟩,⟨⟨(R u109 Z663 109),(R Z5082 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1574,(R (R Z6278 u16 16) u118 118),Z1574,Z1574⟩,(R u113 Z2617 113),(R Z4126 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4450 u90 90),Z88,Z88⟩,⟨Z1005,Z5255,Z1005,Z1005⟩,⟨Z1880,(R Z7057 u16 16),Z1880,Z1880⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z308,Z4774,Z308,Z308⟩,⟨Z1160,Z5459,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7329 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3575⟩,⟨⟨Z478,Z4955,Z478,Z478⟩,⟨(R Z1383 u28 28),Z5658,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2336 45),Z7635,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3859⟩,⟨⟨Z753,(R Z5108 u78 78),Z753,Z753⟩,⟨Z1609,Z6758,Z1609,Z1609⟩,(R u49 Z2688 49),(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z152,Z4502,Z152,Z152⟩,⟨(R u92 Z1033 92),Z5316,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z1976 102),(R Z7173 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z3388⟩,⟨⟨Z348,(R Z4827 u90 90),Z348,Z348⟩,⟨Z1192,(R Z5516 u90 90),Z1192,Z1192⟩,⟨(R u43 Z2225 43),(R (R Z7379 u16 16) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3641⟩,⟨⟨(R u43 Z532 43),(R Z4986 u90 90),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1449 92),Z5714,(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u113 Z2513 113),Z4028⟩,⟨⟨Z822,(R Z5138 u78 78),Z822,Z822⟩,⟨(R u92 Z1657 92),Z6801,(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u127 (R u120 Z2818 120) 127),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5198,Z922,Z922⟩,⟨(R u43 Z1802 43),(R Z6925 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z189,Z4578,Z189,Z189⟩,⟨Z1099,Z5370,Z1099,Z1099⟩,⟨(R Z2048 u111 111),(R Z7234 u118 118),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3465⟩,⟨⟨Z387,Z4889,Z387,Z387⟩,⟨(R u120 Z1236 120),Z5574,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u43 Z2251 43),(R Z7464 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3724⟩,⟨⟨(R u92 Z608 92),(R Z5059 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u94 Z1495 94),Z6203,(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u113 Z2558 113),Z4078⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4404,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R Z5235 u90 90),Z985,Z985⟩,⟨Z1853,Z6975,Z1853,Z1853⟩,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z249,Z4741,Z249,Z249⟩,⟨(R Z1144 u118 118),(R Z5434 u90 90),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u102 Z2088 102),(R Z7312 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3525⟩,⟨⟨(R u65 Z437 65),(R Z4924 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1302 u90 90),(R Z5612 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2301 45),Z7570,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3800⟩,⟨⟨(R Z693 u16 16),(R Z5090 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1580,Z6461,Z1580,Z1580⟩,(R Z2649 u56 56),(R (R Z4138 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4458 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1020 92),Z5265,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1886,(R (R Z7064 u16 16) u118 118),Z1886,Z1886⟩,Z3318⟩,⟨⟨Z317,Z4784,Z317,Z317⟩,⟨Z1167,Z5467,Z1167,Z1167⟩,⟨(R Z2179 u58 58),(R Z7337 u16 16),(R Z2179 u58 58),(R Z2179 u58 58)⟩,Z3613⟩,⟨⟨Z489,Z4963,Z489,Z489⟩,⟨(R u92 Z1390 92),Z5669,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2435,Z7661,Z2435,Z2435⟩,Z3863⟩,⟨⟨(R Z773 u111 111),(R (R Z5115 u78 78) u90 90),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u127 Z1614 127),(R Z6768 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2726 113),Z4194⟩⟩,⟨⟨⟨Z161,Z4520,Z161,Z161⟩,⟨Z1044,Z5321,Z1044,Z1044⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z7177 u16 16),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,Z3399⟩,⟨⟨Z352,(R Z4835 u90 90),Z352,Z352⟩,⟨Z1200,Z5526,Z1200,Z1200⟩,⟨(R u107 Z2230 107),Z7399,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3656⟩,⟨⟨(R u107 Z548 107),Z4997,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1459 92),Z5738,(R u92 Z1459 92),(R u92 Z1459 92)⟩,(R u113 Z2518 113),Z4040⟩,⟨⟨(R Z826 u78 78),(R Z5148 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6821,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u127 Z2827 127),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4348,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u90 90),Z5212,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1828 107),Z6934,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u126 (R u122 Z2984 122) 126)⟩,⟨⟨Z193,Z4650,Z193,Z193⟩,⟨Z1107,Z5405,Z1107,Z1107⟩,⟨Z2058,(R Z7294 u16 16),Z2058,Z2058⟩,Z3491⟩,⟨⟨Z392,(R Z4906 u78 78),Z392,Z392⟩,⟨Z1244,(R Z5592 u90 90),Z1244,Z1244⟩,⟨(R u107 Z2271 107),Z7496,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3758⟩,⟨⟨(R u45 Z622 45),(R Z5064 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1506,(R Z6235 u16 16),Z1506,Z1506⟩,(R u49 Z2579 49),Z4096⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4426 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5240 u90 90),Z990,Z990⟩,⟨Z1862,(R Z7018 u118 118),Z1862,Z1862⟩,(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨(R Z273 u38 38),(R Z4754 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1151,(R Z5440 u90 90),Z1151,Z1151⟩,⟨(R u120 Z2092 120),(R Z7317 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3557⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1315,(R Z5632 u90 90),Z1315,Z1315⟩,⟨(R u45 Z2310 45),Z7575,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3816⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5095 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1589,Z6718,Z1589,Z1589⟩,Z2664,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1024 92),Z5272,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1890,Z7090,Z1890,Z1890⟩,Z3328⟩,⟨⟨Z328,Z4803,Z328,Z328⟩,⟨Z1178,Z5478,Z1178,Z1178⟩,⟨(R Z2203 u110 110),(R Z7345 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3617⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4972,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1394 92),Z5690,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z7708 u118 118),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,Z3875⟩,⟨⟨Z808,(R (R Z5121 u78 78) u90 90),Z808,Z808⟩,⟨(R u127 Z1618 127),Z6780,(R u127 Z1618 127),(R u127 Z1618 127)⟩,(R (R Z2757 u38 38) u56 56),Z4210⟩⟩,⟨⟨⟨Z165,Z4534,Z165,Z165⟩,⟨Z1065,Z5335,Z1065,Z1065⟩,⟨Z2003,(R (R Z7184 u16 16) u118 118),Z2003,Z2003⟩,Z3434⟩,⟨⟨Z360,Z4846,Z360,Z360⟩,⟨Z1204,Z5536,Z1204,Z1204⟩,⟨(R u107 Z2238 107),Z7412,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3688⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5768,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,Z2522,(R Z4052 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5154 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1753 u38 38),Z6834,(R Z1753 u38 38),(R Z1753 u38 38)⟩,(R u120 Z2872 120),Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1770 102),Z6902,(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩,⟨⟨Z179,Z4556,Z179,Z179⟩,⟨Z1090,Z5352,Z1090,Z1090⟩,⟨Z2022,(R Z7198 u118 118),Z2022,Z2022⟩,Z3452⟩,⟨⟨(R Z377 u16 16),Z4861,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1218,Z5546,Z1218,Z1218⟩,⟨(R u43 Z2243 43),Z7423,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3713⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5036,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1484,Z5799,Z1484,Z1484⟩,(R u49 Z2529 49),Z4068⟩⟩,⟨⟨⟨Z35,(R Z4370 u90 90),Z35,Z35⟩,⟨Z954,(R Z5222 u90 90),Z954,Z954⟩,⟨Z1841,(R Z6955 u118 118),Z1841,Z1841⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u65 Z225 65),Z4664,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1124,Z5422,Z1124,Z1124⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z7301 u16 16),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,Z3500⟩,⟨⟨Z402,(R Z4911 u78 78),Z402,Z402⟩,⟨Z1254,(R Z5601 u90 90),Z1254,Z1254⟩,⟨(R u107 Z2276 107),Z7514,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3763⟩,⟨⟨(R u109 Z657 109),(R Z5073 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z6250 u16 16),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,(R u113 Z2613 113),Z4110⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4446 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z5248,Z999,Z999⟩,⟨Z1873,(R Z7054 u16 16),Z1873,Z1873⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u102 Z292 102),(R Z4765 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1156,Z5449,Z1156,Z1156⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3570⟩,⟨⟨Z471,Z4952,Z471,Z471⟩,⟨Z1371,(R Z5644 u90 90),Z1371,Z1371⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z7608 u118 118),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,Z3830⟩,⟨⟨(R Z748 u16 16),(R Z5103 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,(R u120 Z2673 120),(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z139,Z4492,Z139,Z139⟩,⟨(R u92 Z1030 92),Z5313,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1930 109),Z7120,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3378⟩,⟨⟨Z335,Z4821,Z335,Z335⟩,⟨Z1187,(R Z5510 u90 90),Z1187,Z1187⟩,⟨(R u43 Z2218 43),(R Z7372 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3633⟩,⟨⟨(R u43 Z519 43),(R Z4981 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1446 92),Z5710,(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u113 Z2506 113),Z4010⟩,⟨⟨Z813,(R Z5132 u78 78),Z813,Z813⟩,⟨(R u94 Z1653 94),Z6794,(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R Z2810 u56 56),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z5193,Z906,Z906⟩,⟨Z1784,(R Z6918 u16 16),Z1784,Z1784⟩,Z2893⟩,⟨⟨Z186,Z4568,Z186,Z186⟩,⟨Z1095,Z5363,Z1095,Z1095⟩,⟨(R Z2044 u111 111),Z7221,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3462⟩,⟨⟨Z382,Z4871,Z382,Z382⟩,⟨(R u120 Z1231 120),Z5567,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2248 43),Z7436,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3719⟩,⟨⟨(R u92 Z603 92),Z5048,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1490 u30 30),Z5854,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2552 113),(R Z4072 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4382,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,Z5229,Z968,Z968⟩,⟨Z1848,Z6966,Z1848,Z1848⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u65 Z237 65),Z4700,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1132 94),Z5428,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2084,(R Z7307 u16 16),Z2084,Z2084⟩,Z3519⟩,⟨⟨Z406,(R Z4918 u78 78),Z406,Z406⟩,⟨Z1279,(R Z5608 u90 90),Z1279,Z1279⟩,⟨(R u45 Z2298 45),Z7549,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3794⟩,⟨⟨(R u109 Z664 109),(R Z5083 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,Z6302,Z1575,Z1575⟩,Z2628,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4451 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5258,Z1008,Z1008⟩,⟨Z1883,(R Z7060 u16 16),Z1883,Z1883⟩,(R u64 Z3283 64)⟩,⟨⟨Z309,Z4778,Z309,Z309⟩,⟨Z1161,Z5461,Z1161,Z1161⟩,⟨Z2155,(R Z7332 u16 16),Z2155,Z2155⟩,Z3578⟩,⟨⟨Z479,Z4956,Z479,Z479⟩,⟨(R Z1385 u28 28),Z5660,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7637,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3860⟩,⟨⟨Z758,(R Z5109 u78 78),Z758,Z758⟩,⟨Z1610,(R Z6764 u16 16),Z1610,Z1610⟩,(R u49 Z2694 49),(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z158,Z4504,Z158,Z158⟩,⟨(R u92 Z1035 92),Z5317,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u102 Z1982 102),(R Z7174 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z3390⟩,⟨⟨Z349,(R Z4828 u90 90),Z349,Z349⟩,⟨Z1193,(R Z5518 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2226 107),(R Z7383 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3642⟩,⟨⟨(R u107 Z542 107),(R Z4988 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1456 92),Z5720,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u113 Z2514 113),Z4030⟩,⟨⟨Z823,(R Z5142 u78 78),Z823,Z823⟩,⟨(R u94 (R u92 Z1662 92) 94),Z6806,(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,(R u127 (R u120 Z2821 120) 127),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4330,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u90 90),Z5203,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1807,(R Z6927 u16 16),Z1807,Z1807⟩,(R u126 (R u122 Z2973 122) 126)⟩,⟨⟨Z190,Z4580,Z190,Z190⟩,⟨Z1101,Z5376,Z1101,Z1101⟩,⟨Z2049,Z7267,Z2049,Z2049⟩,Z3467⟩,⟨⟨Z388,Z4891,Z388,Z388⟩,⟨(R u120 Z1237 120),Z5578,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u43 Z2252 43),(R Z7475 u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3733⟩,⟨⟨(R u92 Z611 92),(R (R Z5060 u78 78) u90 90),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u94 Z1497 94),Z6210,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u49 Z2576 49),Z4080⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4410,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5236 u90 90),Z986,Z986⟩,⟨Z1856,Z6977,Z1856,Z1856⟩,(R u122 (R u92 Z3082 92) 122)⟩,⟨⟨Z258,Z4745,Z258,Z258⟩,⟨Z1148,(R Z5436 u90 90),Z1148,Z1148⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z7313 u16 16),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,Z3536⟩,⟨⟨(R u65 Z440 65),Z4925,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u90 90),(R Z5614 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2306 45),Z7571,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3810⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5091 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1583,Z6463,Z1583,Z1583⟩,(R Z2650 u56 56),(R (R Z4140 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4459 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z5268,Z1021,Z1021⟩,⟨Z1887,(R Z7065 u16 16),Z1887,Z1887⟩,Z3323⟩,⟨⟨Z320,Z4794,Z320,Z320⟩,⟨Z1173,Z5468,Z1173,Z1173⟩,⟨(R Z2180 u58 58),(R Z7338 u16 16),(R Z2180 u58 58),(R Z2180 u58 58)⟩,Z3614⟩,⟨⟨Z500,(R Z4966 u90 90),Z500,Z500⟩,⟨(R u92 Z1391 92),Z5675,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2457 u16 16),(R Z7669 u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3864⟩,⟨⟨(R Z774 u111 111),(R (R Z5116 u78 78) u90 90),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1615,(R Z6771 u16 16),Z1615,Z1615⟩,(R (R Z2731 u118 118) u125 125),Z4196⟩⟩,⟨⟨⟨Z162,Z4528,Z162,Z162⟩,⟨Z1046,Z5322,Z1046,Z1046⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z7180 u16 16),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,Z3417⟩,⟨⟨Z353,Z4839,Z353,Z353⟩,⟨Z1201,Z5527,Z1201,Z1201⟩,⟨(R u107 Z2232 107),Z7400,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3680⟩,⟨⟨(R u107 Z551 107),Z4999,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 (R Z1460 u90 90) 92),Z5740,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,(R u113 Z2519 113),(R Z4049 u78 78)⟩,⟨⟨(R Z827 u78 78),(R Z5150 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6823,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u127 Z2828 127),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z934 u90 90),Z5213,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1830 107),Z6935,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u126 (R u122 Z2989 122) 126)⟩,⟨⟨(R u1 Z195 1),Z4652,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R Z5418 u90 90),Z1108,Z1108⟩,⟨Z2067,(R Z7295 u16 16),Z2067,Z2067⟩,Z3493⟩,⟨⟨Z393,(R Z4907 u78 78),Z393,Z393⟩,⟨(R u120 Z1245 120),(R Z5593 u90 90),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u107 Z2272 107),(R Z7497 u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3759⟩,⟨⟨(R u45 Z628 45),(R Z5066 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1518 u125 125),(R Z6242 u16 16),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2602 113),Z4098⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4428 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5241 u90 90),Z992,Z992⟩,⟨Z1866,(R Z7027 u118 118),Z1866,Z1866⟩,(R u92 Z3098 92)⟩,⟨⟨(R u102 Z277 102),(R Z4758 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1152,Z5443,Z1152,Z1152⟩,⟨Z2093,(R Z7320 u16 16),Z2093,Z2093⟩,Z3563⟩,⟨⟨Z460,Z4931,Z460,Z460⟩,⟨(R (R (R Z1329 u28 28) u30 30) u58 58),(R Z5633 u90 90),(R (R (R Z1329 u28 28) u30 30) u58 58),(R (R (R Z1329 u28 28) u30 30) u58 58)⟩,⟨(R u45 Z2311 45),Z7580,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3817⟩,⟨⟨Z724,(R Z5096 u78 78),Z724,Z724⟩,⟨Z1600,Z6719,Z1600,Z1600⟩,(R u120 Z2667 120),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4474,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5274,Z1025,Z1025⟩,⟨(R u45 Z1905 45),Z7092,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z3339⟩,⟨⟨Z331,Z4808,Z331,Z331⟩,⟨Z1179,Z5494,Z1179,Z1179⟩,⟨(R u43 Z2211 43),(R Z7348 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3618⟩,⟨⟨(R Z509 u90 90),Z4973,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1395 92),Z5693,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u49 Z2495 49),(R Z7719 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3881⟩,⟨⟨Z809,(R (R Z5122 u78 78) u90 90),Z809,Z809⟩,⟨Z1619,Z6781,Z1619,Z1619⟩,(R (R Z2759 u38 38) u62 62),Z4212⟩⟩,⟨⟨⟨Z175,Z4536,Z175,Z175⟩,⟨Z1068,(R Z5340 u90 90),Z1068,Z1068⟩,⟨Z2006,(R Z7185 u16 16),Z2006,Z2006⟩,Z3436⟩,⟨⟨Z363,Z4849,Z363,Z363⟩,⟨Z1206,Z5537,Z1206,Z1206⟩,⟨(R u107 Z2239 107),Z7415,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3691⟩,⟨⟨Z565,Z5009,Z565,Z565⟩,⟨(R u92 Z1464 92),Z5771,(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R u49 Z2523 49),Z4056⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1754 u38 38),Z6863,(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u120 Z2873 120),Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4316,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z6905,Z1772,Z1772⟩,(R u120 (R Z2889 u118 118) 120)⟩,⟨⟨Z183,Z4562,Z183,Z183⟩,⟨Z1091,Z5357,Z1091,Z1091⟩,⟨Z2032,Z7204,Z2032,Z2032⟩,Z3454⟩,⟨⟨(R Z378 u16 16),Z4862,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1223 u56 56),Z5548,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2245 43),Z7428,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3715⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5039,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1487 u30 30),Z5802,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u49 Z2532 49),(R Z4069 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4374,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,Z5223,Z959,Z959⟩,⟨Z1843,Z6959,Z1843,Z1843⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z226 65),Z4674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1126 94),Z5424,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u102 Z2079 102),(R Z7302 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3506⟩,⟨⟨Z403,(R Z4914 u78 78),Z403,Z403⟩,⟨Z1255,(R Z5602 u90 90),Z1255,Z1255⟩,⟨(R u107 Z2277 107),Z7517,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3764⟩,⟨⟨(R u109 Z659 109),(R Z5077 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z6261 u16 16),Z1572,Z1572⟩,(R u113 Z2614 113),Z4112⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4448 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,Z5252,Z1001,Z1001⟩,⟨Z1877,(R Z7055 u16 16),Z1877,Z1877⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z294 u78 78),(R Z4771 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1158,Z5451,Z1158,Z1158⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3572⟩,⟨⟨Z472,(R Z4953 u90 90),Z472,Z472⟩,⟨(R Z1381 u28 28),Z5653,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2330 45),(R Z7614 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3854⟩,⟨⟨(R Z749 u16 16),(R Z5104 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1607 127),(R Z6748 u16 16),(R u127 Z1607 127),(R u127 Z1607 127)⟩,Z2678,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨Z1031,(R Z5314 u90 90),Z1031,Z1031⟩,⟨(R u109 Z1936 109),Z7122,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z3380⟩,⟨⟨Z336,Z4823,Z336,Z336⟩,⟨Z1189,(R Z5511 u90 90),Z1189,Z1189⟩,⟨(R u43 Z2223 43),(R (R Z7373 u16 16) u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3635⟩,⟨⟨(R u43 Z522 43),(R Z4984 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1447 92),Z5711,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u113 Z2507 113),Z4012⟩,⟨⟨Z820,(R Z5133 u78 78),Z820,Z820⟩,⟨(R u94 Z1654 94),Z6795,(R u94 Z1654 94),(R u94 Z1654 94)⟩,(R (R Z2811 u56 56) u63 63),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4324,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R Z5195 u90 90),Z907,Z907⟩,⟨(R u43 Z1789 43),(R Z6919 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u122 (R u113 Z2921 113) 122)⟩,⟨⟨Z187,Z4570,Z187,Z187⟩,⟨Z1096,Z5367,Z1096,Z1096⟩,⟨(R Z2046 u111 111),(R Z7223 u118 118),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3463⟩,⟨⟨Z383,Z4873,Z383,Z383⟩,⟨Z1233,Z5569,Z1233,Z1233⟩,⟨(R u43 Z2249 43),Z7438,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3721⟩,⟨⟨(R u92 Z605 92),(R Z5057 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u94 Z1493 94),Z6042,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u122 (R u113 Z2556 113) 122),Z4074⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4398,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5230,Z980,Z980⟩,⟨Z1849,(R Z6967 u118 118),Z1849,Z1849⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z239 65),(R Z4733 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1135 94),(R Z5431 u90 90),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u120 Z2085 120),(R Z7308 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3521⟩,⟨⟨(R u1 Z414 1),Z4922,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R Z5610 u90 90),Z1280,Z1280⟩,⟨(R u45 Z2299 45),Z7558,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3795⟩,⟨⟨(R Z665 u78 78),(R Z5088 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1577,Z6326,Z1577,Z1577⟩,Z2642,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4452 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1014 u28 28),Z5262,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1884,(R Z7062 u16 16),Z1884,Z1884⟩,(R u64 (R (R (R Z3288 u56 56) u62 62) u63 63) 64)⟩,⟨⟨Z310,Z4779,Z310,Z310⟩,⟨Z1162,Z5464,Z1162,Z1162⟩,⟨(R Z2176 u58 58),(R Z7335 u16 16),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3589⟩,⟨⟨Z483,Z4960,Z483,Z483⟩,⟨(R u92 Z1387 92),Z5666,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7639 u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3861⟩,⟨⟨Z764,(R Z5110 u78 78),Z764,Z764⟩,⟨(R u127 Z1611 127),(R Z6766 u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2719 113),(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z159,Z4514,Z159,Z159⟩,⟨Z1038,Z5318,Z1038,Z1038⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R Z7175 u16 16),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,Z3394⟩,⟨⟨Z350,(R Z4832 u90 90),Z350,Z350⟩,⟨Z1195,Z5521,Z1195,Z1195⟩,⟨(R u107 Z2228 107),(R (R Z7388 u16 16) u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3651⟩,⟨⟨(R u107 Z545 107),Z4992,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1457 92),Z5722,(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u113 Z2515 113),Z4032⟩,⟨⟨(R Z824 u78 78),(R Z5143 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 (R u92 Z1663 92) 94),Z6812,(R u94 (R u92 Z1663 92) 94),(R u94 (R u92 Z1663 92) 94)⟩,(R u127 (R u120 Z2822 120) 127),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4332,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u90 90),Z5208,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z6928 u16 16) u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 (R u122 Z2978 122) 126)⟩,⟨⟨Z191,Z4604,Z191,Z191⟩,⟨Z1102,Z5379,Z1102,Z1102⟩,⟨Z2054,(R Z7279 u118 118),Z2054,Z2054⟩,Z3488⟩,⟨⟨Z390,Z4895,Z390,Z390⟩,⟨(R u120 Z1240 120),(R Z5587 u90 90),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2269 107),Z7489,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3741⟩,⟨⟨Z613,(R Z5061 u78 78),Z613,Z613⟩,⟨(R u94 Z1498 94),(R Z6233 u16 16),(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u49 Z2577 49),Z4082⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4422 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R Z5237 u90 90),Z988,Z988⟩,⟨Z1858,(R Z6978 u118 118),Z1858,Z1858⟩,(R u92 Z3087 92)⟩,⟨⟨Z261,Z4748,Z261,Z261⟩,⟨Z1149,(R Z5437 u90 90),Z1149,Z1149⟩,⟨(R u102 Z2090 102),(R Z7314 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3546⟩,⟨⟨(R u65 Z449 65),Z4926,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),(R Z5620 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2308 45),Z7573,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3811⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5092 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1584,Z6510,Z1584,Z1584⟩,(R Z2651 u56 56),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4460 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,Z5270,Z1022,Z1022⟩,⟨Z1888,Z7068,Z1888,Z1888⟩,Z3325⟩,⟨⟨Z321,Z4799,Z321,Z321⟩,⟨Z1175,Z5470,Z1175,Z1175⟩,⟨(R u122 Z2195 122),(R (R Z7339 u16 16) u118 118),(R u122 Z2195 122),(R u122 Z2195 122)⟩,Z3615⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4967,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1392 92),Z5677,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z7678 u118 118),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,Z3866⟩,⟨⟨(R Z775 u111 111),(R (R Z5117 u78 78) u90 90),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u127 Z1616 127),(R Z6773 u16 16),(R u127 Z1616 127),(R u127 Z1616 127)⟩,(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z4202 u90 90)⟩⟩,⟨⟨⟨Z163,Z4530,Z163,Z163⟩,⟨Z1057,Z5324,Z1057,Z1057⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z7181 u16 16),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,Z3432⟩,⟨⟨Z354,Z4843,Z354,Z354⟩,⟨Z1202,Z5529,Z1202,Z1202⟩,⟨(R u107 Z2233 107),Z7406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3683⟩,⟨⟨(R u107 Z556 107),Z5002,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5744,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,(R u113 Z2520 113),(R Z4050 u78 78)⟩,⟨⟨(R Z829 u78 78),(R Z5151 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6824,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u127 Z2831 127),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5216,Z936,Z936⟩,⟨Z1833,(R Z6942 u118 118),Z1833,Z1833⟩,(R u122 (R Z2996 u90 90) 122)⟩,⟨⟨(R u1 Z200 1),Z4654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z5419,Z1111,Z1111⟩,⟨(R (R Z2072 u38 38) u56 56),(R Z7296 u16 16),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,Z3495⟩,⟨⟨Z394,(R (R Z4908 u78 78) u90 90),Z394,Z394⟩,⟨(R u120 Z1246 120),(R Z5595 u90 90),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u107 Z2273 107),Z7501,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3760⟩,⟨⟨(R u45 Z631 45),(R Z5067 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u126 (R u94 Z1549 94) 126),(R Z6245 u16 16),(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,(R u113 Z2603 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4430 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5242 u90 90),Z993,Z993⟩,⟨Z1867,(R Z7037 u16 16),Z1867,Z1867⟩,(R u45 Z3125 45)⟩,⟨⟨(R u102 Z283 102),(R Z4761 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1153,Z5444,Z1153,Z1153⟩,⟨(R u120 Z2094 120),(R Z7321 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3564⟩,⟨⟨Z466,Z4932,Z466,Z466⟩,⟨(R (R (R Z1330 u28 28) u30 30) u58 58),(R Z5635 u90 90),(R (R (R Z1330 u28 28) u30 30) u58 58),(R (R (R Z1330 u28 28) u30 30) u58 58)⟩,⟨(R u45 Z2312 45),Z7582,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3818⟩,⟨⟨Z741,(R Z5097 u78 78),Z741,Z741⟩,⟨Z1601,Z6725,Z1601,Z1601⟩,Z2670,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4476,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1026 92),Z5298,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7096,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z3351⟩,⟨⟨Z332,Z4810,Z332,Z332⟩,⟨Z1180,Z5496,Z1180,Z1180⟩,⟨(R u43 Z2212 43),(R (R Z7349 u16 16) u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3619⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4976,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1412,Z5695,Z1412,Z1412⟩,(R u49 Z2496 49),Z3889⟩,⟨⟨Z810,(R (R Z5124 u78 78) u90 90),Z810,Z810⟩,⟨Z1625,Z6787,Z1625,Z1625⟩,(R (R (R Z2760 u38 38) u56 56) u62 62),Z4214⟩⟩,⟨⟨⟨Z176,Z4542,Z176,Z176⟩,⟨Z1072,(R Z5342 u90 90),Z1072,Z1072⟩,⟨Z2018,Z7189,Z2018,Z2018⟩,Z3437⟩,⟨⟨Z365,Z4853,Z365,Z365⟩,⟨Z1207,Z5539,Z1207,Z1207⟩,⟨(R u107 Z2240 107),Z7417,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3707⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5015,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R Z1465 u90 90) 92),Z5774,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,(R u49 Z2525 49),Z4062⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5162 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z6870 u118 118),Z1755,Z1755⟩,(R u120 Z2876 120),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4318 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R Z5180 u78 78),Z883,Z883⟩,⟨(R u102 Z1775 102),(R Z6913 u118 118),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩,⟨⟨Z184,Z4564,Z184,Z184⟩,⟨Z1093,Z5358,Z1093,Z1093⟩,⟨Z2041,Z7215,Z2041,Z2041⟩,Z3458⟩,⟨⟨Z380,Z4863,Z380,Z380⟩,⟨(R Z1227 u56 56),Z5554,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2246 43),Z7429,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3716⟩,⟨⟨(R u92 Z594 92),Z5042,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1488 u30 30),Z5838,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u122 (R u113 Z2550 113) 122),(R Z4070 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z5224,Z960,Z960⟩,⟨Z1844,Z6960,Z1844,Z1844⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u65 Z227 65),Z4676,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z5425,Z1127,Z1127⟩,⟨(R u120 Z2081 120),(R (R Z7303 u16 16) u118 118),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3512⟩,⟨⟨Z404,(R Z4915 u78 78),Z404,Z404⟩,⟨Z1258,(R Z5603 u90 90),Z1258,Z1258⟩,⟨(R u107 Z2278 107),(R Z7518 u118 118),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3773⟩,⟨⟨(R u109 Z660 109),(R Z5078 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,(R Z6263 u16 16),Z1573,Z1573⟩,(R u113 Z2616 113),(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z4449 u90 90),Z87,Z87⟩,⟨Z1002,Z5253,Z1002,Z1002⟩,⟨Z1879,(R Z7056 u16 16),Z1879,Z1879⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨Z1159,Z5454,Z1159,Z1159⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7328 u16 16) u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3574⟩,⟨⟨Z475,Z4954,Z475,Z475⟩,⟨(R Z1382 u28 28),Z5657,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2333 45),(R Z7623 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3858⟩,⟨⟨Z750,(R Z5105 u78 78),Z750,Z750⟩,⟨(R u127 Z1608 127),Z6751,(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u49 Z2682 49),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z146,Z4496,Z146,Z146⟩,⟨(R u92 Z1032 92),Z5315,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u102 Z1973 102),(R Z7124 u118 118),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3384⟩,⟨⟨Z347,(R Z4826 u90 90),Z347,Z347⟩,⟨Z1190,(R Z5515 u90 90),Z1190,Z1190⟩,⟨(R u43 Z2224 43),(R Z7374 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3639⟩,⟨⟨(R u43 Z531 43),(R Z4985 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1448 92),Z5712,(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u113 Z2510 113),Z4026⟩,⟨⟨Z821,(R Z5135 u78 78),Z821,Z821⟩,⟨(R u92 Z1656 92),Z6800,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u127 (R u120 Z2815 120) 127),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z5197,Z908,Z908⟩,⟨(R u43 Z1801 43),(R Z6920 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u122 (R u113 Z2928 113) 122)⟩,⟨⟨Z188,Z4572,Z188,Z188⟩,⟨Z1098,Z5368,Z1098,Z1098⟩,⟨(R Z2047 u111 111),Z7232,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3464⟩,⟨⟨Z385,Z4886,Z385,Z385⟩,⟨(R u120 Z1234 120),Z5572,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u43 Z2250 43),(R Z7440 u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3722⟩,⟨⟨(R u92 Z607 92),(R Z5058 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u94 Z1494 94),(R Z6170 u16 16),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u122 (R u113 Z2557 113) 122),Z4076⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4402,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,Z5232,Z984,Z984⟩,⟨Z1850,Z6971,Z1850,Z1850⟩,Z3052⟩,⟨⟨Z247,(R Z4738 u90 90),Z247,Z247⟩,⟨(R u94 Z1138 94),(R Z5433 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R Z7309 u16 16),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,Z3524⟩,⟨⟨(R u65 Z434 65),Z4923,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),(R Z5611 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2300 45),Z7567,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3799⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5089 u78 78) u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1578,(R Z6334 u118 118),Z1578,Z1578⟩,Z2648,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4457 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1017 92),Z5263,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1885,(R Z7063 u16 16),Z1885,Z1885⟩,Z3317⟩,⟨⟨Z314,Z4781,Z314,Z314⟩,⟨Z1164,Z5466,Z1164,Z1164⟩,⟨(R Z2178 u58 58),(R Z7336 u16 16),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3591⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨(R u92 Z1388 92),Z5667,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7640,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3862⟩,⟨⟨(R Z772 u111 111),(R Z5112 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u127 Z1613 127),(R Z6767 u16 16),(R u127 Z1613 127),(R u127 Z1613 127)⟩,(R u113 Z2720 113),(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z160,Z4516,Z160,Z160⟩,⟨Z1042,Z5320,Z1042,Z1042⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z7176 u16 16),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,Z3395⟩,⟨⟨Z351,(R Z4833 u90 90),Z351,Z351⟩,⟨Z1197,Z5522,Z1197,Z1197⟩,⟨(R u107 Z2229 107),Z7398,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3654⟩,⟨⟨(R u107 Z547 107),Z4996,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1458 92),Z5735,(R u92 Z1458 92),(R u92 Z1458 92)⟩,(R u113 Z2516 113),Z4038⟩,⟨⟨(R Z825 u78 78),(R Z5145 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6814 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2823 120),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4346,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z5209 u90 90),Z932,Z932⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 (R u122 Z2983 122) 126)⟩,⟨⟨Z192,Z4612,Z192,Z192⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨Z2056,(R Z7293 u16 16),Z2056,Z2056⟩,Z3489⟩,⟨⟨Z391,(R Z4904 u78 78),Z391,Z391⟩,⟨(R u120 Z1243 120),(R Z5588 u90 90),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u107 Z2270 107),Z7490,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3756⟩,⟨⟨Z618,(R Z5063 u78 78),Z618,Z618⟩,⟨(R u94 Z1500 94),(R Z6234 u16 16),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u49 Z2578 49),Z4084⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4424 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5238 u90 90),Z989,Z989⟩,⟨Z1859,(R Z6988 u118 118),Z1859,Z1859⟩,(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨(R Z270 u38 38),(R Z4753 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1150,(R Z5438 u90 90),Z1150,Z1150⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (R Z7316 u16 16) u118 118),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,Z3553⟩,⟨⟨Z455,Z4927,Z455,Z455⟩,⟨Z1306,(R Z5622 u90 90),Z1306,Z1306⟩,⟨(R u45 Z2309 45),(R Z7574 u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3813⟩,⟨⟨(R Z696 u30 30),(R Z5093 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1586,(R Z6715 u16 16),Z1586,Z1586⟩,(R u120 Z2661 120),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1023 92),Z5271,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1889,Z7084,Z1889,Z1889⟩,Z3327⟩,⟨⟨Z323,Z4801,Z323,Z323⟩,⟨Z1176,Z5476,Z1176,Z1176⟩,⟨(R u122 Z2201 122),(R Z7340 u16 16),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3616⟩,⟨⟨(R Z507 u78 78),Z4968,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1393 92),Z5688,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z7705,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,Z3868⟩,⟨⟨(R Z776 u111 111),(R (R Z5120 u78 78) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1617 127),Z6779,(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R (R Z2756 u56 56) u62 62),(R Z4204 u90 90)⟩⟩,⟨⟨⟨Z164,Z4532,Z164,Z164⟩,⟨Z1064,Z5328,Z1064,Z1064⟩,⟨Z1996,(R Z7182 u16 16),Z1996,Z1996⟩,Z3433⟩,⟨⟨Z359,Z4844,Z359,Z359⟩,⟨Z1203,Z5532,Z1203,Z1203⟩,⟨(R u107 Z2234 107),Z7411,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3684⟩,⟨⟨(R u107 Z557 107),Z5006,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 (R Z1462 u90 90) 92),Z5755,(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,(R u113 Z2521 113),(R Z4051 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5152 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z6825 u118 118),Z1731,Z1731⟩,(R u127 Z2833 127),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4358,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5217,Z941,Z941⟩,⟨Z1837,Z6946,Z1837,Z1837⟩,Z2999⟩,⟨⟨(R u1 Z206 1),Z4656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z5420,Z1114,Z1114⟩,⟨(R u102 Z2076 102),(R Z7299 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3496⟩,⟨⟨Z395,(R Z4909 u78 78),Z395,Z395⟩,⟨(R u120 Z1247 120),(R Z5598 u90 90),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u107 Z2274 107),Z7507,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3761⟩,⟨⟨(R u45 Z633 45),(R Z5068 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u126 (R u94 Z1554 94) 126),(R Z6246 u16 16),(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,(R u113 Z2604 113),Z4102⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4432 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z5244 u90 90),Z995,Z995⟩,⟨Z1869,Z7039,Z1869,Z1869⟩,(R u127 Z3255 127)⟩,⟨⟨(R u102 Z286 102),(R Z4762 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1154,Z5445,Z1154,Z1154⟩,⟨(R u120 Z2095 120),(R Z7324 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z3566⟩,⟨⟨Z469,Z4934,Z469,Z469⟩,⟨(R (R (R Z1333 u28 28) u30 30) u58 58),(R Z5638 u90 90),(R (R (R Z1333 u28 28) u30 30) u58 58),(R (R (R Z1333 u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2322 109),Z7583,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3823⟩,⟨⟨(R Z746 u16 16),(R Z5099 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1602 127),(R Z6727 u118 118),(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u120 Z2671 120),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1028,Z5300,Z1028,Z1028⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7107,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z3353⟩,⟨⟨Z333,Z4816,Z333,Z333⟩,⟨Z1181,Z5500,Z1181,Z1181⟩,⟨(R u43 Z2213 43),(R Z7370 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3620⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4979 u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1444 92),Z5699,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u49 Z2499 49),(R Z3978 u78 78)⟩,⟨⟨Z811,(R Z5127 u78 78),Z811,Z811⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6788,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,Z2787,Z4216⟩⟩,⟨⟨⟨Z177,Z4544,Z177,Z177⟩,⟨Z1083,(R Z5347 u90 90),Z1083,Z1083⟩,⟨Z2020,Z7190,Z2020,Z2020⟩,Z3439⟩,⟨⟨Z369,Z4854,Z369,Z369⟩,⟨Z1209,Z5544,Z1209,Z1209⟩,⟨(R (R u107 Z2241 107) u111 111),Z7418,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3708⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5018,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1466,Z5776,Z1466,Z1466⟩,(R u49 Z2526 49),Z4064⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1756 u38 38),Z6871,(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u120 Z2885 120),Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21119 ok21119)
