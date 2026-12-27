import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s41085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050111280365750) (lf 7674692289463813898254) (lf 57349)) (node (lf 12550627475) (lf 13087703092) (lf 12550627475) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 950352990869733412) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 40133852274697) (lf 3375385) (lf 1098968479770247204) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 9371729694952907980816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638576082975) (lf 116559775957036) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956932425629850) (lf 116010422616114) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 25840603766799) (lf 3547567) (lf 1098968476816900132) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 7527091320773662916632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 116560715481146) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 7674512142180183867400) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944596496403) (lf 3252619) (lf 1044938474622779440) (lf 15944596496403)) (node (lf 131403384938639) (lf 927840484519739420) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1044957718492545036) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 882793497290637324) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597575) (lf 761917) (lf 1062937482922655764) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 927853686511222860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12282405033) (lf 7527082322370501181480) (lf 12282405033) (lf 12282405033)) (node (lf 1777815) (lf 1098994318561935396) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3522847) (lf 1098971778305130538) (lf 110511187435657)) (node (lf 127005338427527) (lf 9371864802941729341456) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 112161863598126) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1062965523153518652) (lf 794719) (lf 794719))) (node (node (lf 113811198697607) (lf 3440975) (lf 6567806593440074252326) (lf 113811198697607)) (node (lf 59926672416805) (lf 7822347312344609701912) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 116562057658446) (lf 15772278987) (lf 15772278987)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813))) (node (node (lf 954846693886673028) (lf 783715955024183312) (lf 1098976173398409266) (lf 954846693886673028)) (node (lf 1369121227708629008) (lf 927853678659469340) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750395921) (lf 122605076463630) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 765688905688498188) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 936830091722620948) (lf 4630683653)) (node (lf 123705863905425) (lf 6198790635077291409424) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399648939) (lf 7600977385056530694184) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 1062972118746890278) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476787339) (lf 3260715) (lf 882808891795603516) (lf 11476787339)) (node (lf 57727649128457) (lf 6346391613663047041048) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 112162266251316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714698912) (lf 1044951125180874820) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44531361882121) (lf 3440987) (lf 8781496947082539794470) (lf 44531361882121)) (node (lf 130304812884133) (lf 783718697226534940) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 950350789967396872) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 8707664918298619166728) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282224791) (lf 102265520603164) (lf 8707800054874742849596) (lf 12282224791)) (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 122605479002132) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 8707664920497642422284) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 79187223900077411688054791) (lf 3178765) (lf 8707745989688981749780) (lf 79187223900077411688054791)) (node (lf 55528894341157) (lf 6641539514444890226704) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064438813) (lf 8264952087519248678956) (lf 33539064438813) (lf 33539064438813)) (node (lf 614427) (lf 1071972721200316458) (lf 614427) (lf 614427))) (node (node (lf 81000834017453136398098436) (lf 3359031) (lf 8707610890496253411364) (lf 81000834017453136398098436)) (node (lf 58827831894059) (lf 92369177608216) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 112162400469046) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 720652915320127496) (lf 1876163) (lf 1876163))) (node (node (lf 114909770817673) (lf 3228009) (lf 8707664936990316838954) (lf 114909770817673)) (node (lf 34637904994319) (lf 1008900880973791260) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 1044951121154342920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 639588116121894924) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876937) (lf 918828887084204067) (lf 10268876937) (lf 10268876937)) (node (lf 12685058227) (lf 6863008537417445982238) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 122606553661476) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 846764700405825550) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 155655) (lf 8523833403) (lf 9002857862773317533710) (lf 155655)) (node (lf 33537050976269) (lf 12215148598) (lf 33537050976269) (lf 33537050976269)) (node (lf 11437260579116744491030) (lf 139648580960286) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974937) (lf 1004400584444756004) (lf 974937) (lf 974937))) (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 91270203031590) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 6863008529720864587792) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 7379508373079091216430) (lf 69823216672815) (lf 69823216672815)) (node (lf 794717) (lf 1044951123972915250) (lf 794717) (lf 794717))) (node (node (lf 81605370723237347941498886) (lf 3293509) (lf 9002812838871671652388) (lf 81605370723237347941498886)) (node (lf 26941055131685) (lf 9371765728147973521432) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 139650460008506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 87970057420808) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801155093) (lf 3391869) (lf 129749620342832) (lf 46732801155093)) (node (lf 130853629149326) (lf 837769590141796380) (lf 130853629149326) (lf 130853629149326)) (node (lf 8781650092566125297806) (lf 950349690858405902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 6125057699778824273932) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1335443) (lf 8523800687) (lf 738671705970737172) (lf 1335443)) (node (lf 8191075032088930599054) (lf 13826023502) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12282306713) (lf 7600878305864728363048) (lf 12282306713) (lf 12282306713)) (node (lf 1827015) (lf 122606686961702) (lf 1827015) (lf 1827015))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 107762877497392) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 9371954874934276915216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 123156980039726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 1071979319478042684) (lf 1843423) (lf 1843423))) (node (node (lf 7600842263877932630150) (lf 3375445) (lf 91263626248230) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 9371900836136794882072) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944167) (lf 7674593206973476683784) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 734173610880778264) (lf 882808885621538876) (lf 1237015)) (node (lf 63225610002451) (lf 1144027563506122780) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085573325) (lf 1071972719321268238) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 7231889365801174908940) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 11074084997) (lf 3260675) (lf 801722101693562900) (lf 11074084997)) (node (lf 303139) (lf 83572547584016) (lf 303139) (lf 303139)) (node (lf 138001394393259) (lf 9371864816135868874792) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 116009885630506) (lf 14564368537) (lf 14564368537))) (node (node (lf 7453250302387237781643) (lf 3178801) (lf 1098981673909780540) (lf 7453250302387237781643)) (node (lf 11342766217) (lf 7526983234382605828120) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 9371873829932193398836) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 1098994320709419076) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 9003074048749571244070) (lf 10035389090457605750796)) (node (lf 1062952877763674276) (lf 900812289282998300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 116007603929096) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 8560136001704948105224) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1261021641035644936) (lf 116559171977244) (lf 8781695117560772362300) (lf 1261021641035644936)) (node (lf 33538661834789) (lf 6715398556030482104350) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085524113) (lf 116008409350164) (lf 123709085524113) (lf 123709085524113)) (node (lf 1990771) (lf 8560136003903971360780) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 9003056024455457079316) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 6420223621556246741008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 7527109346167288709164) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 116011093688368) (lf 1810635) (lf 1810635))) (node (node (lf 112709673787525) (lf 3359035) (lf 765702100767555620) (lf 112709673787525)) (node (lf 90068884532266470469812234) (lf 8264916047727113371672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 113261912113206) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 7231754255613330292744) (lf 1892547) (lf 1892547))) (node (node (lf 936836693155233928) (lf 3195245) (lf 8560136020396645777450) (lf 936836693155233928)) (node (lf 25841409253391) (lf 837765192095219740) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 1071972718918615048) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846282987) (lf 6051198665889813790732) (lf 16846282987) (lf 16846282987))) (node (node (lf 14563942553) (lf 13087637548) (lf 14563942553) (lf 14563942553)) (node (lf 103915996995749) (lf 8264961087021922041886) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632852) (lf 14966587440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416484532) (lf 738668407435853838) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1106053) (lf 16846315707) (lf 765699907515662356) (lf 1106053)) (node (lf 10478164998020038606860) (lf 1008913531397734458) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11437512784544503480342) (lf 6715398561528040243240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 679959) (lf 122606552858660) (lf 679959) (lf 679959))) (node (node (lf 84122371432583) (lf 3473693) (lf 93469226172458) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 8264979093723850162192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11732696719070832476190) (lf 7822239238048180518958) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241820701) (lf 116011093704764) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365063) (lf 3408201) (lf 8560136017098110894116) (lf 87420906365063)) (node (lf 33538124898341) (lf 9371783742546483036184) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 9371873840927309676616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 1044923083607834632) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 846774590641766450) (lf 83418980840616371454885892)) (node (lf 26941189365777) (lf 1008906378532012060) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523156041) (lf 950352989393338382) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 6936714439023520940044) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 872488965) (lf 1148555360443678942) (lf 8707601874500905631764) (lf 872488965)) (node (lf 999886538786652302) (lf 14228676692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100067639099544) (lf 9371765736944066543656) (lf 100067639099544) (lf 100067639099544)) (node (lf 1630359) (lf 1004406082137194534) (lf 1630359) (lf 1630359))) (node (node (lf 1138699) (lf 3211559) (lf 130852622024752) (lf 1138699)) (node (lf 22542605918217) (lf 900803493189877784) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 8264961099116549947444) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 127558314950718) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3490133) (lf 801731997298212902) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 756691601501437980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1004379691844468744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 7674611221371986198536) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691241495) (lf 1144003925751349272) (lf 1071960072789671996) (lf 3691241495)) (node (lf 92487031319405306755432466) (lf 17046683676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027448521) (lf 116009215361044) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 846753699786522636) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 7674692292762348781588) (lf 13221601413)) (node (lf 1351843) (lf 810727101253779472) (lf 1351843) (lf 1351843)) (node (lf 1126003273486450858) (lf 116559507521576) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778333) (lf 1004406082405629994) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3326257) (lf 1098992669026058320) (lf 24740957921293)) (node (lf 15637749925) (lf 86871619387416) (lf 15637749925) (lf 15637749925)) (node (lf 13893181639) (lf 139650057355316) (lf 13893181639) (lf 13893181639)) (node (lf 843843) (lf 1062977070374420584) (lf 843843) (lf 843843))) (node (node (lf 88520417992845) (lf 3514795) (lf 882798990016774186) (lf 88520417992845)) (node (lf 1433647) (lf 1008898681950502940) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 846751502306869256) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257833) (lf 936823494652968968) (lf 15638257833) (lf 15638257833))) (node (node (lf 1261056275853262856) (lf 1597468) (lf 1099008059235991614) (lf 1261056275853262856)) (node (lf 64324987412517) (lf 95668115193886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1044957719029415956) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 936825693676224524) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208417415) (lf 3440913) (lf 801730904363253796) (lf 11208417415)) (node (lf 125905692598437) (lf 7822176171160722800656) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107381) (lf 9371783753541599313964) (lf 12685107381) (lf 12685107381)) (node (lf 2056415) (lf 116011630624816) (lf 2056415) (lf 2056415))) (node (node (lf 918813498284261508) (lf 3522875) (lf 9002776810074652622884) (lf 918813498284261508)) (node (lf 129204361732267) (lf 8264925054926368129048) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035271) (lf 123157516910646) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 639585917098639368) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 1062942977796063274) (lf 82814444134824463330082835)) (node (lf 61026049810447) (lf 954858784151683100) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 122606285062156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 8707529812508821061644) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080612379) (lf 11678277678) (lf 2080612379) (lf 2080612379)) (node (lf 16443220149) (lf 102265185058846) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771093) (lf 14161281086) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 6936741461720796839950) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597573) (lf 8255283261) (lf 87970862841876) (lf 1597573)) (node (lf 10551960965571011592206) (lf 918844288233209928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12282290327) (lf 8264925063722461151272) (lf 12282290327) (lf 12282290327)) (node (lf 1777875) (lf 1044957720103157796) (lf 1777875) (lf 1777875))) (node (node (lf 84122371432581) (lf 3408159) (lf 882798996190953514) (lf 84122371432581)) (node (lf 96218610196615) (lf 8265042144118633463824) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 8264979110216524578862) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 1004417078730031164) (lf 15101305045) (lf 15101305045))) (node (node (lf 113810124972175) (lf 3391821) (lf 1062939679261179940) (lf 113810124972175)) (node (lf 59927477723179) (lf 9371846792941266337816) (lf 59927477723179) (lf 59927477723179)) (node (lf 99740291179273090748661770) (lf 113263388508236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 6272631650169745866760) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 3506559) (lf 8781496953679609561138) (lf 117108257235077)) (node (lf 1369121227842879528) (lf 12482723868) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535523123217) (lf 846754800841752590) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584176538181550126) (lf 8707601870102859120652) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 1409392645) (lf 1148555360443678942) (lf 765693303735009300) (lf 1409392645)) (node (lf 10805829777) (lf 17046986878) (lf 10805829777) (lf 10805829777)) (node (lf 33539064487979) (lf 7527172394363048755240) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 950373881725190182) (lf 6510288981) (lf 6510288981))) (node (node (lf 9597722763) (lf 3326247) (lf 936846589766008882) (lf 9597722763)) (node (lf 57727112241161) (lf 1008889885857382424) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 130856849883198) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 26939175854089) (lf 3473751) (lf 7231970444888118886438) (lf 26939175854089)) (node (lf 103915460059277) (lf 837756396002066460) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 1004384089891045384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1044909887320358920) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268893319) (lf 95668450738204) (lf 8707746011679214305340) (lf 10268893319)) (node (lf 133603213631667) (lf 7822176178857304195102) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448465) (lf 950350790772703252) (lf 14027448465) (lf 14027448465)) (node (lf 16040927441) (lf 1044912086343614476) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1105927) (lf 3178761) (lf 9002857866071852417044) (lf 1105927)) (node (lf 1351717) (lf 1008885487810871312) (lf 1351717) (lf 1351717)) (node (lf 1126002723126591642) (lf 139649252048936) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778315) (lf 950373881993625642) (lf 778315) (lf 778315))) (node (node (lf 80999653353768227677749252) (lf 3277107) (lf 6936723459416915230756) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 6715371531134182948888) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 8265042165009354391606) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 1099008066416705644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114909770817679) (lf 3309923) (lf 1071950177184907306) (lf 114909770817679)) (node (lf 61026184060971) (lf 837764092583575580) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629901) (lf 122604673810440) (lf 130306960629901) (lf 130306960629901)) (node (lf 1049465172316979368) (lf 8781587002582412951560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805780631) (lf 13087522846) (lf 10805780631) (lf 10805780631)) (node (lf 64325524299797) (lf 7822230222052832739358) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 1098994317488193556) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13745036271623) (lf 3178773) (lf 936838893184614436) (lf 13745036271623)) (node (lf 125906229502117) (lf 7527046280379342618640) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916332548268) (lf 112161729380396) (lf 103916332548268) (lf 103916332548268)) (node (lf 1728667) (lf 134154579509296) (lf 1728667) (lf 1728667))) (node (node (lf 918828891648401540) (lf 3309885) (lf 936838887815643172) (lf 918828891648401540)) (node (lf 129205167055019) (lf 8264952076524132401176) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 109963645616186) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013723795) (lf 3260783) (lf 1062947375842476080) (lf 12013723795)) (node (lf 61027123585039) (lf 819754091852234780) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 1004396184787566604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 87970325856268) (lf 7315497005) (lf 7315497005))) (node (node (lf 3959676955) (lf 1008913530995081268) (lf 3959676955) (lf 3959676955)) (node (lf 103915996881045) (lf 112160789856286) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 127558315409512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 1044913185855242254) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 2056315) (lf 8560136005003482988558) (lf 90117)) (node (lf 12550627467) (lf 1144013272338382900) (lf 12550627467) (lf 12550627467)) (node (lf 1499191) (lf 9371900839435329765406) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 1004396186398179364) (lf 729171) (lf 729171))) (node (node (lf 40134926016521) (lf 3408153) (lf 765703206855852070) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 6715425569931664982032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705583) (lf 123156845821996) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 122607492382770) (lf 1810525) (lf 1810525))) (node (node (lf 43432789811215) (lf 3178821) (lf 6936777502612443775012) (lf 43432789811215)) (node (lf 8633913990596238000266) (lf 7600878297068635340824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 9371900854828492554298) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 8707529810309797806088) (lf 7047258149) (lf 7047258149))) (node (node (lf 46730922074131) (lf 3449251) (lf 1062952873400696880) (lf 46730922074131)) (node (lf 96218677297294) (lf 1008905279020367900) (lf 96218677297294) (lf 96218677297294)) (node (lf 131405532717199) (lf 1062972117002059788) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 936836692819181580) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1204363) (lf 7852630077) (lf 1071944682177413140) (lf 1204363)) (node (lf 88521357615255) (lf 13691543628) (lf 88521357615255) (lf 88521357615255)) (node (lf 12282405017) (lf 7822230227550390878248) (lf 12282405017) (lf 12282405017)) (node (lf 1728711) (lf 1099000915631702052) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3178789) (lf 97867272699952) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 113259361976336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 7822347324439237607470) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 1062952873400983612) (lf 778319) (lf 778319))) (node (node (lf 113811198828687) (lf 3457359) (lf 6936741474914936373286) (lf 113811198828687)) (node (lf 33538393350157) (lf 113259898847256) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 9371900865823608832078) (lf 13893197963) (lf 13893197963)) (node (lf 15369543845) (lf 8560027915313891016712) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087250813074) (lf 900827137522073616) (lf 8707746006181656166450) (lf 954862087250813074)) (node (lf 1466419) (lf 13690830876) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 1044951121556996110) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 6567806579146423091212) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 1062930883168043028) (lf 4630814725)) (node (lf 15100813465) (lf 6715299469142098378768) (lf 15100813465) (lf 15100813465)) (node (lf 103916399648923) (lf 7822338313941447966760) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 1071972720931880998) (lf 5973286937) (lf 5973286937))) (node (node (lf 13624270987) (lf 3309867) (lf 1044938478381236284) (lf 13624270987)) (node (lf 11342766245) (lf 6420178589958019465240) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 9371864822732938641460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976446263456) (lf 1062965523690389572) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44533509398541) (lf 3539291) (lf 9002857875967457067046) (lf 44533509398541)) (node (lf 130303739076749) (lf 810740295393411100) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1004393985495842824) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 846751500897583112) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159239) (lf 107214866432028) (lf 8781587031169715273788) (lf 12282159239)) (node (lf 8929061900174174208146) (lf 7527046288075924013086) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 950357387842568212) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973843152) (lf 846753699920838668) (lf 15973843152) (lf 15973843152)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 9002893894868871446548) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 6715326490739862650896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094124077) (lf 98967589650476) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 1071979318270083114) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3408183) (lf 765702099828031524) (lf 95117487743115)) (node (lf 90067113590792198824411146) (lf 9371702677753190219800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 9371864823832450269238) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 630578717843881992) (lf 1876131) (lf 1876131))) (node (node (lf 720655664502898824) (lf 3309929) (lf 846770192595255338) (lf 720655664502898824)) (node (lf 61027123601455) (lf 11543085084) (lf 61027123601455) (lf 61027123601455)) (node (lf 8707854107422429315212) (lf 1044957718224109576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 6936615359831718608908) (lf 16040960235) (lf 16040960235))) (node (node (lf 14563877013) (lf 918828892922937388) (lf 14563877013) (lf 14563877013)) (node (lf 12148170917) (lf 7527091324072197799966) (lf 12148170917) (lf 12148170917)) (node (lf 64327135043605) (lf 116009618112550) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 87970460188686) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 155659) (lf 17114816755) (lf 9002893891570336563214) (lf 155659)) (node (lf 10478020865789331144716) (lf 13087719478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11437512784544503578662) (lf 7527046293573482151976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729111) (lf 950362886474530852) (lf 729111) (lf 729111))) (node (node (lf 79791760605869319544422404) (lf 3375389) (lf 936839992696242214) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 8264961079325340647440) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672799) (lf 8264952088618760306734) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321693) (lf 1062965522482430002) (lf 6510321693) (lf 6510321693))) (node (node (lf 87420906365067) (lf 3342661) (lf 846766894060372004) (lf 87420906365067)) (node (lf 33538393350187) (lf 7822257240352062128152) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 112163608428616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 846764700003172360) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509573) (lf 3416479) (lf 130849266188336) (lf 46731190509573)) (node (lf 130853629116558) (lf 900819985864507420) (lf 130853629116558) (lf 130853629116558)) (node (lf 8781650092566125265038) (lf 1004392886386851854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 6272631652368769122316) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 8523735103) (lf 6567779561946705330196) (lf 1597587)) (node (lf 999887088878043286) (lf 14227767331) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1482921) (lf 7822239234749645635624) (lf 1482921) (lf 1482921)) (node (lf 2023647) (lf 950357389050527782) (lf 2023647) (lf 2023647))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 114359947362352) (lf 7379454317793297612932)) (node (lf 8486322024707295297670) (lf 139647641436176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 1098994320172548156) (lf 1827023) (lf 1827023))) (node (node (lf 7600842271574581174410) (lf 3391829) (lf 936839987327270950) (lf 7600842271574581174410)) (node (lf 59927477723173) (lf 123155503644696) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388921869) (lf 9371954912317672259668) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080579607) (lf 1008895936929988632) (lf 936852081955291196) (lf 2080579607)) (node (lf 92484965266054652776169490) (lf 1008922871206674460) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14027448525) (lf 1071979316391034894) (lf 14027448525) (lf 14027448525)) (node (lf 16040714415) (lf 8707628891700623392780) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 9002812830075578630164) (lf 13221568645)) (node (lf 319523) (lf 9371630615761105649680) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 7822347321140702724136) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 122606955397162) (lf 15101272265) (lf 15101272265))) (node (node (lf 1155085) (lf 3211569) (lf 127554087092286) (lf 1155085)) (node (lf 15637749927) (lf 7600770210677578252312) (lf 15637749927) (lf 15637749927)) (node (lf 5302198343) (lf 116560312827956) (lf 5302198343) (lf 5302198343)) (node (lf 827459) (lf 1099000917779185732) (lf 827459) (lf 827459))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 801734195516145706) (lf 10035389090457605750792)) (node (lf 1062944631225090188) (lf 918826688060915740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 122604673695752) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353597059530792) (lf 8707709954294892953608) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10330573011789929414664) (lf 116561319460892) (lf 9003056046445689634876) (lf 10330573011789929414664)) (node (lf 33538661834773) (lf 6862972508620426952734) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 122605479116820) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 8707709956493916209164) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 747687708834709540) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 6715371526736136437776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 7822257251347178405932) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 122608163455024) (lf 2056413) (lf 2056413))) (node (node (lf 112711552868493) (lf 3391803) (lf 7674611236765148987428) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 94568200896536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135164195684672269221896) (lf 9371873831031705026614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 7674476113383164837896) (lf 1892515) (lf 1892515))) (node (node (lf 936836693155217544) (lf 3244397) (lf 8707709972986590625834) (lf 936836693155217544)) (node (lf 61026049810471) (lf 900815587817930780) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806795) (lf 1098994316682887176) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943819) (lf 6272559594774731063308) (lf 16040943819) (lf 16040943819))) (node (node (lf 14563877001) (lf 819750800632234030) (lf 14563877001) (lf 14563877001)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237829) (lf 116010423418930) (lf 121510599237829) (lf 121510599237829)) (node (lf 1103514964915290292) (lf 6936714440123032567822) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 87970862727188) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 12483584058) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12282388647) (lf 7379481348182792060968) (lf 12282388647) (lf 12282388647)) (node (lf 581655) (lf 950367284521107492) (lf 581655) (lf 581655))) (node (node (lf 92918464454791) (lf 3490077) (lf 801734202898137130) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 102264245534736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732696719070564040734) (lf 8264961095818015064110) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 761933) (lf 122608163471420) (lf 761933) (lf 761933))) (node (node (lf 96216999387271) (lf 3457353) (lf 8707709969688055742500) (lf 96216999387271)) (node (lf 24741897609229) (lf 7822320290746845429784) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1062937482117349384) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840616371656237060) (lf 3408255) (lf 7231970451485188653106) (lf 83418980840616371656237060)) (node (lf 26941189333009) (lf 12214255644) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 1004396184921784334) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538450182190) (lf 738667308863750156) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1409359877) (lf 140204511772894) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 88521357598865) (lf 15033720928) (lf 88521357598865) (lf 88521357598865)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 116009617309734) (lf 2023575) (lf 2023575))) (node (node (lf 1006739467) (lf 3227943) (lf 134151156957232) (lf 1006739467)) (node (lf 57727112241189) (lf 918817891967795224) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 100067638165556) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 129756532932670) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3539285) (lf 7674647266661679644710) (lf 9346855575561)) (node (lf 103915460059301) (lf 774706000279355420) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 950337595827666952) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 846751500763267080) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691175943) (lf 1144021517937393688) (lf 1098981670956548156) (lf 3691175943)) (node (lf 102816619602099) (lf 6420223629252828135454) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858284177) (lf 122606285127700) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372022478413690945710) (lf 76969975087116) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8560136008302017871892) (lf 11074183301)) (node (lf 1368227) (lf 900799095143366672) (lf 1368227) (lf 1368227)) (node (lf 1126003273486450842) (lf 9371900844932887904296) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 761931) (lf 116009885745194) (lf 761931) (lf 761931))) (node (node (lf 42333143965709) (lf 3162419) (lf 1099005863165591656) (lf 42333143965709)) (node (lf 128104447385737) (lf 9371657641756916432920) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8264979114614571089974) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 1099005866588143720) (lf 942187) (lf 942187))) (node (node (lf 114908697059469) (lf 3539297) (lf 936842186350526506) (lf 114908697059469)) (node (lf 26941189349415) (lf 11274616860) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 950362884595482632) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481))) (node (node (lf 1261056275853246472) (lf 139648916504604) (lf 9003074065242245660740) (lf 1261056275853246472)) (node (lf 64324987412501) (lf 9371729702649489375262) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1062965520469164052) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 7674728317161321299980) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 846766900637040676) (lf 13356032135)) (node (lf 99517145063557) (lf 8264898028930557345808) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685107373) (lf 7527172396562072010796) (lf 12685107373) (lf 12685107373)) (node (lf 1826971) (lf 127558314950704) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 3178813) (lf 801730896981262372) (lf 7527046280383705464964)) (node (lf 102815948431499) (lf 95667712540696) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 6936615357632695353352) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3162479) (lf 9003074050948594499626) (lf 10134659219)) (node (lf 34637770711055) (lf 1008901980485435420) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 1004392886252634124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 9002677717688710758412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959660571) (lf 13087653934) (lf 3959660571) (lf 3959660571)) (node (lf 12148056213) (lf 9371783745845017919518) (lf 12148056213) (lf 12148056213)) (node (lf 121510330671253) (lf 116011631378500) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 846754799298150414) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1138823) (lf 958573) (lf 882793497827508244) (lf 1138823)) (node (lf 10551960982613777399830) (lf 927851487487967304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16577388711) (lf 95668786282536) (lf 16577388711) (lf 16577388711)) (node (lf 1827033) (lf 1062965521542905892) (lf 1827033) (lf 1827033))) (node (node (lf 92918464454789) (lf 3440927) (lf 936842191719497770) (lf 92918464454789)) (node (lf 127005338443943) (lf 109960827043856) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 102266258800686) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 1044951124644003900) (lf 15101305037) (lf 15101305037))) (node (node (lf 113811198713999) (lf 3457357) (lf 8781713118765142343716) (lf 113811198713999)) (node (lf 59926403964941) (lf 7822338305145354944536) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 116561923440716) (lf 13893214411) (lf 13893214411)) (node (lf 15906676933) (lf 738665108900970504) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 89619861569552) (lf 9002857882564526833714) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 954873077803057180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412305) (lf 950362884998135822) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 8781388846397831544844) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 2483134469) (lf 1040481) (lf 6936741465019331723284) (lf 2483134469)) (node (lf 123705863954577) (lf 17047249022) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576115755) (lf 7822320299542938452008) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 1044951123167608870) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403029131) (lf 3162411) (lf 1062947379332612146) (lf 10403029131)) (node (lf 26940786647049) (lf 10200776728) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 109963242962996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 134154579509310) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361898505) (lf 3539287) (lf 7674692302657953431590) (lf 44531361898505)) (node (lf 130304812884139) (lf 918821190502694940) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 122606285029384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 1098953083654111240) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546515) (lf 98966985670684) (lf 8781532987974186729532) (lf 10671546515)) (node (lf 133603213598867) (lf 92369580261406) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085556937) (lf 1004393986301149204) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906709713) (lf 1062926485121531916) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 1062930883168157716) (lf 1006706695)) (node (lf 29140078370853) (lf 9663905808) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 1044951123436044330) (lf 778267) (lf 778267))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 747687702258040868) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 7527028270378879615000) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 109963377180726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 1099009165123027054) (lf 1892581) (lf 1892581))) (node (node (lf 88520417976457) (lf 3342691) (lf 1098971775351783466) (lf 88520417976457)) (node (lf 34637904994343) (lf 918828887084204060) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 950367282642059272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227))) (node (node (lf 10268893321) (lf 1008913530189774888) (lf 10268893321) (lf 10268893321)) (node (lf 64324987297813) (lf 8264952079822667284510) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 1098959680724262932) (lf 1728707) (lf 1728707)) (node (lf 64329148440629) (lf 6936642382528994508814) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 40134925950983) (lf 3227925) (lf 1044925284241702948) (lf 40134925950983)) (node (lf 125905692565637) (lf 8264916043329066860560) (lf 125905692565637) (lf 125905692565637)) (node (lf 34638576148527) (lf 9371864818334892130348) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056395) (lf 134155384815664) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 3162431) (lf 1044925280483147812) (lf 1171471)) (node (lf 129205167022219) (lf 98966247473176) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668906181) (lf 112162668904506) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3285391) (lf 103358254252080) (lf 12013756563)) (node (lf 96218744414351) (lf 837768490630152220) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967755) (lf 122604942131212) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429720636300764741676) (lf 801728703997820940) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671579283) (lf 12080021539) (lf 10671579283) (lf 10671579283)) (node (lf 134702859460773) (lf 7822347315643144585246) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 129757338665068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 6936777490517815869454) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155653) (lf 1040507) (lf 8707709957593427836942) (lf 155653)) (node (lf 837756402512576650) (lf 1008906383028650038) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 123155906297886) (lf 34638307680295) (lf 34638307680295)) (node (lf 778329) (lf 122606552743972) (lf 778329) (lf 778329))) (node (node (lf 40134926082057) (lf 3424537) (lf 91270202916902) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 8264952072126085890064) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705567) (lf 139649520484396) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 950367285460631602) (lf 6510321749) (lf 6510321749))) (node (node (lf 43433863553039) (lf 3195205) (lf 801730897786585124) (lf 43433863553039)) (node (lf 8633913991695749628042) (lf 8264961083723387158552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906121) (lf 123157785346106) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 738678308946083848) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004497941) (lf 3187075) (lf 1071960072789655600) (lf 29139004497941)) (node (lf 130853629149350) (lf 12080021532) (lf 130853629149350) (lf 130853629149350)) (node (lf 8781650092566125297862) (lf 1099000914021089292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 1062937482385784844) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1335435) (lf 14020074998952721350716) (lf 1098966279941685268) (lf 1335435)) (node (lf 88521357582479) (lf 13691805772) (lf 88521357582479) (lf 88521357582479)) (node (lf 1499305) (lf 8264952085320225423400) (lf 1499305) (lf 1499305)) (node (lf 2023635) (lf 950352991003951142) (lf 2023635) (lf 2023635))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 103364830920752) (lf 6198790635083801870468)) (node (lf 8486322024707362447522) (lf 116557896908816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 113261375242286) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 1062972120223285308) (lf 1040479) (lf 1040479))) (node (node (lf 6420178585566483398790) (lf 3539279) (lf 801731996492890150) (lf 6420178585566483398790)) (node (lf 59927477755949) (lf 9371873814539030609944) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 123159127523406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9003074085041038983332) (lf 747672308155727880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087049461892) (lf 10939924496) (lf 9002947954557074407474) (lf 954862087049461892)) (node (lf 32439284441139) (lf 954876376337989660) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396576851988690042896) (lf 1044957718626762766) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911023) (lf 6936741460621285212172) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 1098959680723877908) (lf 9463472261)) (node (lf 15100813457) (lf 7822104113566684741648) (lf 15100813457) (lf 15100813457)) (node (lf 138001394393267) (lf 8265060171711282511912) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 1098994318696153126) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476885643) (lf 3326251) (lf 1062952876890751036) (lf 11476885643)) (node (lf 92919941079177) (lf 6641539518842936737816) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 8265069185507607035956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 1062972120760156228) (lf 843877) (lf 843877))) (node (node (lf 44533509398537) (lf 3318163) (lf 1062940778772807718) (lf 44533509398537)) (node (lf 130304812884109) (lf 819747494782369820) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 950352988990685192) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 109964249595932) (lf 9002947960054632546364) (lf 6715326495144419672198)) (node (lf 8929061901273685835922) (lf 94568603549726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027432081) (lf 950362885400789012) (lf 14027432081) (lf 14027432081)) (node (lf 15973810384) (lf 7231970430594467725324) (lf 15973810384) (lf 15973810384)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 9002947938064399990804) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 6862900443329807499280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094124061) (lf 100067101294636) (lf 4094124061) (lf 4094124061)) (node (lf 1827037) (lf 1098994318964588586) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3424567) (lf 6567806592340562624548) (lf 112709673787531)) (node (lf 90068884532267570048622626) (lf 6715389545532692463640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 48933166948361) (lf 7822347328837284118582) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 6936606350433440595976) (lf 1925351) (lf 1925351))) (node (node (lf 936828446616682632) (lf 3342697) (lf 7231970447087142141994) (lf 936828446616682632)) (node (lf 61026184060943) (lf 1144008871808172060) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 1062965519663857672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 7674485122781442850828) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805780617) (lf 918828887084392492) (lf 10805780617) (lf 10805780617)) (node (lf 12148170901) (lf 7600878300367170224158) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632900) (lf 122606687879206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 936836692953399310) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 548875) (lf 17114816747) (lf 738678309751390228) (lf 548875)) (node (lf 10478164980977407000588) (lf 1144014371850010678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11437512784544503578646) (lf 94569274638376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 680007) (lf 1004406082002976804) (lf 680007) (lf 680007))) (node (node (lf 79791760605869320014209030) (lf 3391773) (lf 1062940782262845478) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 100065222246416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 98967723868206) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 1071972721737187378) (lf 6241820749) (lf 6241820749))) (node (node (lf 96216999387275) (lf 3293511) (lf 7231970443788607258660) (lf 96216999387275)) (node (lf 26941055131661) (lf 8264979098121896673304) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 7822347338732888768584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 882793497022201864) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801187861) (lf 3441021) (lf 1062957271447273520) (lf 46732801187861)) (node (lf 1071952929991475342) (lf 918834384642424860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 950350790370050062) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 738667307924226060) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 7158066364012550996100) (lf 115457101795695841518534718) (lf 6936714443421567451156) (lf 7158066364012550996100)) (node (lf 999887088878043278) (lf 14228414548) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1482905) (lf 8264961092519480180776) (lf 1482905) (lf 1482905)) (node (lf 1826967) (lf 1004400584578973734) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 127554087092272) (lf 7379454317793767399558)) (node (lf 1384489) (lf 711652306021744664) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 1099000917242314812) (lf 2089183) (lf 2089183))) (node (node (lf 7600842271574581174406) (lf 3424597) (lf 1044926379994775590) (lf 7600842271574581174406)) (node (lf 59926403915789) (lf 9371954879332323426328) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 139652204838996) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986864231) (lf 765686706665242632) (lf 7986864231) (lf 7986864231))) (node (node (lf 3691192343) (lf 10939990040) (lf 1044938474622795836) (lf 3691192343)) (node (lf 92487031319406406334308386) (lf 14227767324) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858316945) (lf 1098994317085540366) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485231) (lf 9002776796880513089548) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 846758097967349780) (lf 10000375941)) (node (lf 352291) (lf 756683904920027152) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 113260972589096) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 950357389318963242) (lf 15101272217) (lf 15101272217))) (node (node (lf 15944059559947) (lf 3244337) (lf 129753110380606) (lf 15944059559947)) (node (lf 128104447402121) (lf 7822131139562495524888) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528711) (lf 123157382692916) (lf 4899528711) (lf 4899528711)) (node (lf 876647) (lf 1062965524495695952) (lf 876647) (lf 876647))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 846770192460939306) (lf 10035389090457605734408)) (node (lf 1062952877763674252) (lf 927833887449874460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960662733) (lf 950357387037261832) (lf 130306960662733) (lf 130306960662733)) (node (lf 1621353596925313064) (lf 8781496930589865377800) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1261056275853262868) (lf 123156241842204) (lf 8781713131959281877052) (lf 1261056275853262868)) (node (lf 64325524299827) (lf 7822203200455068467230) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101206673) (lf 950367283447365652) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 8781496932788888633356) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208351879) (lf 3293455) (lf 765702107344224292) (lf 11208351879)) (node (lf 99517413531813) (lf 6862945479326081286160) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 8264979109117012951084) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 5570543664) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835717) (lf 3440955) (lf 8560054952304818077732) (lf 112711552835717)) (node (lf 102816082665643) (lf 6641611576436974796824) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485877768) (lf 8265096208204882935862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 9002641686692668473352) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 3260781) (lf 8781496949281563050026) (lf 1204243)) (node (lf 34637770743823) (lf 918829986595848220) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523139599) (lf 1099000913752653832) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 666609713886167052) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969714099905612644488) (lf 927837191689322542) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058213) (lf 7822257243650597011486) (lf 12685058213) (lf 12685058213)) (node (lf 121510599237781) (lf 122607493185586) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 8707601871202370748430) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 1144052310303654074) (lf 801728704534691860) (lf 1204357)) (node (lf 10478164998020038557708) (lf 13087752250) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12282388631) (lf 7527055300772736909352) (lf 12282388631) (lf 12282388631)) (node (lf 974871) (lf 950373881590972452) (lf 974871) (lf 974871))) (node (node (lf 110511187370119) (lf 3522845) (lf 846770199171924010) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 9371783738148436525072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548449) (lf 100067235512366) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 950367286131720252) (lf 6241755165) (lf 6241755165))) (node (node (lf 113809185431687) (lf 3162443) (lf 8781496945983028166692) (lf 113809185431687)) (node (lf 59926403964965) (lf 8265042148516679974936) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 123158724870216) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 1098966279136378888) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235091) (lf 3441023) (lf 8560136024794692288562) (lf 117108257235091)) (node (lf 26941055115281) (lf 954865381221548060) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523155985) (lf 122605076348942) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503516619794991923246) (lf 7231862344203410636812) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2483101701) (lf 140204511707358) (lf 6936723450620822208532) (lf 2483101701)) (node (lf 10805829785) (lf 15033983072) (lf 10805829785) (lf 10805829785)) (node (lf 34638710399027) (lf 8264979106917989695528) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002143725928598) (lf 122606687076390) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2885787659) (lf 3260711) (lf 846774597218435122) (lf 2885787659)) (node (lf 26940786663433) (lf 927825091356753944) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 8264979113515059462196) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961617) (lf 129757338239038) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 26939175854093) (lf 3359063) (lf 8707664934791293583398) (lf 26939175854093)) (node (lf 95119232770189) (lf 810734797835190300) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1004380791356112904) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 74770951831560) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893331) (lf 92369915805724) (lf 7674728343549600366652) (lf 10268893331)) (node (lf 102816485367955) (lf 6715371534432717832222) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101206735) (lf 950349691261059092) (lf 15101206735) (lf 15101206735)) (node (lf 16040960233) (lf 882782497342357516) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 8707709960891962720276) (lf 13221666949)) (node (lf 1400995) (lf 918813493921284112) (lf 1400995) (lf 1400995)) (node (lf 1126003273486385306) (lf 123156577386536) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1007709) (lf 122606955511850) (lf 1007709) (lf 1007709))) (node (node (lf 42334217707533) (lf 3195187) (lf 6272640672762163413028) (lf 42334217707533)) (node (lf 15637749897) (lf 6420223625954293252120) (lf 15637749897) (lf 15637749897)) (node (lf 13490512007) (lf 102266795671606) (lf 13490512007) (lf 13490512007)) (node (lf 876611) (lf 1099005867393450088) (lf 876611) (lf 876611))) (node (node (lf 88520417992841) (lf 3162467) (lf 1044928579018031146) (lf 88520417992841)) (node (lf 34637904994347) (lf 1144006672784883740) (lf 34637904994347) (lf 34637904994347)) (node (lf 121509793800333) (lf 1004406080123928584) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268893333) (lf 1008895937332641822) (lf 9003074085033454960744) (lf 10268893333)) (node (lf 33538661720085) (lf 6715425577628246376478) (lf 33538661720085) (lf 33538661720085)) (node (lf 942163) (lf 1062972117538930708) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 8707745985290935238668) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 90170691403812) (lf 7305658333200028598407)) (node (lf 125905424130181) (lf 92368640737296) (lf 125905424130181) (lf 125905424130181)) (node (lf 103916399665325) (lf 109962706092076) (lf 103916399665325) (lf 103916399665325)) (node (lf 1728715) (lf 129757338239024) (lf 1728715) (lf 1728715))) (node (node (lf 918828891648401546) (lf 3244349) (lf 846766893926055972) (lf 918828891648401546)) (node (lf 129205167038635) (lf 9371729699350954491928) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147913) (lf 139650191573046) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 7674485120582419595272) (lf 1990819) (lf 1990819))) (node (node (lf 10403094675) (lf 3211631) (lf 846774590507466800) (lf 10403094675)) (node (lf 61027123585063) (lf 11677319196) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 1004393985764278284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 738678309214519308) (lf 1941613) (lf 1941613))) (node (node (lf 2080595987) (lf 1144009973803499566) (lf 2080595987) (lf 2080595987)) (node (lf 16443154597) (lf 7822320294045380313118) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206549) (lf 122608701145156) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800631) (lf 78069486714894) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204359) (lf 958525) (lf 936836693356052500) (lf 1204359)) (node (lf 10551960982613777399822) (lf 954873085252239432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1107986125593821334) (lf 9371729708147047514152) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 1062972118612672548) (lf 1777863) (lf 1777863))) (node (node (lf 110510650499205) (lf 3473695) (lf 1044928582776586282) (lf 110510650499205)) (node (lf 100617059360903) (lf 9371846788543219826704) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 9371783754641110941742) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1044957721713770556) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911371) (lf 3359055) (lf 9003074047650059616292) (lf 96217938911371)) (node (lf 33538393350181) (lf 112160387203096) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 123158993305676) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 6936714436824497684488) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283269) (lf 107212047613968) (lf 882803388063399986) (lf 117110136283269)) (node (lf 1369121227842879504) (lf 13422362652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 1004406080526581774) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 9002749775282748817420) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 8707628896098669903892) (lf 4630618117)) (node (lf 15100813471) (lf 684626310076760080) (lf 15100813471) (lf 15100813471)) (node (lf 94905178124558541550665754) (lf 109962437656616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 1044957720237375526) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476770955) (lf 3195179) (lf 1098976176351641650) (lf 11476770955)) (node (lf 57727649128485) (lf 1143997876691763224) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 9371846808334429126708) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 134155384815678) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 44533509398543) (lf 3359067) (lf 8560136018197622521894) (lf 44533509398543)) (node (lf 130303739125901) (lf 954849988058529820) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 950349690455752712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 6936777487219280986120) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282159251) (lf 100066497314844) (lf 9002893916859104002108) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 9371702681051725103134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432137) (lf 950352989795991572) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 1098955282677366796) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 1098959680723992596) (lf 2617319431)) (node (lf 55528894308389) (lf 1143993478645252112) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504349) (lf 95669054717996) (lf 33539064504349) (lf 33539064504349)) (node (lf 680011) (lf 1044957720505810986) (lf 680011) (lf 680011))) (node (node (lf 81000834017446539126980612) (lf 3506485) (lf 7674593222366639472676) (lf 81000834017446539126980612)) (node (lf 25841543503883) (lf 7600815246673852039192) (lf 25841543503883) (lf 25841543503883)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1099009165928333422) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 3178857) (lf 6936777505910978658346) (lf 114908697043081)) (node (lf 26941189316623) (lf 927836086473162780) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 950373879711924232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 9003074032256896827400) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520954912905) (lf 11275624488) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716799950764785684) (lf 98966650126366) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1990867) (lf 1099000914557960212) (lf 1990867) (lf 1990867)) (node (lf 7852564565) (lf 9002677718788222386190) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13745036271621) (lf 3277077) (lf 1062939682751217700) (lf 13745036271621)) (node (lf 125906229436549) (lf 94567664025616) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638576148511) (lf 113261241024556) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 950362887414054962) (lf 1663131) (lf 1663131))) (node (node (lf 43431850270731) (lf 3277119) (lf 1062939679261065252) (lf 43431850270731)) (node (lf 6862972516324592599178) (lf 9371756720948718764056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595131529) (lf 7822347331036307374138) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 666607514862911496) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 882808885621522480) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 900818886352863260) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 950362884863918092) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726093) (lf 846764700271607820) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671579275) (lf 12080930868) (lf 10671579275) (lf 10671579275)) (node (lf 134702859460757) (lf 113260301500446) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 950350791846445092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 846754799432466446) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 90119) (lf 1007675) (lf 8781496933888400261134) (lf 90119)) (node (lf 15944730714125) (lf 1008913531129298998) (lf 15944730714125) (lf 15944730714125)) (node (lf 65425170161703) (lf 9371954882630858309662) (lf 65425170161703) (lf 65425170161703)) (node (lf 729159) (lf 950357388916310052) (lf 729159) (lf 729159))) (node (node (lf 79790579942186610048679940) (lf 3490073) (lf 846768000148668454) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 98965710602256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638307647519) (lf 6715425586424339398702) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321741) (lf 950373882530496562) (lf 6510321741) (lf 6510321741))) (node (node (lf 43433863667727) (lf 3227973) (lf 8707664933691781955620) (lf 43433863667727)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 9371954898024021098554) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 765699906710355976) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190542357) (lf 3219847) (lf 1098981670956531760) (lf 46731190542357)) (node (lf 1071952929991475342) (lf 1144013269854748700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191291231262545068174) (lf 950340894765252622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 1098966279404814348) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1597579) (lf 2089087) (lf 6272631656766815633428) (lf 1597579)) (node (lf 87421577519247) (lf 13825761358) (lf 87421577519247) (lf 87421577519247)) (node (lf 1499289) (lf 98967321215016) (lf 1499289) (lf 1499289)) (node (lf 1728663) (lf 1004396186532397094) (lf 1728663) (lf 1728663))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 10737926192) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 123154966773776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 116559910174766) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 1071972722408276028) (lf 778271) (lf 778271))) (node (node (lf 7600770206283894702214) (lf 3211601) (lf 846767993437683750) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 116558433779736) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 139651802185806) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 6936723444023752441864) (lf 1892455) (lf 1892455))) (node (node (lf 954862087250813060) (lf 13087408144) (lf 8707908135768241799218) (lf 954862087250813060)) (node (lf 63225878454323) (lf 13825064988) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858317001) (lf 1062965520066510862) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 765688906628022284) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 6936777493816350752788) (lf 10000343173)) (node (lf 1008894837821472912) (lf 8264825971336519286800) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399583387) (lf 112161460944936) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 1099000915765919782) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624500363) (lf 3457325) (lf 1071960076145508412) (lf 13624500363)) (node (lf 128104447402149) (lf 6715326495137909162008) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 113261777895476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 1071972722945146948) (lf 876645) (lf 876645))) (node (node (lf 10035389073414974177288) (lf 3375457) (lf 1098969576328642598) (lf 10035389073414974177288)) (node (lf 846771849111306380) (lf 837761893560287260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 1004396184519131144) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353597059760168) (lf 7674692286165279014920) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1253401) (lf 112163272884252) (lf 8707908141265799938108) (lf 1253401)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1004406080929234964) (lf 15101206729) (lf 15101206729)) (node (lf 15839592656) (lf 7674692288364302270476) (lf 15839592656) (lf 15839592656)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 8707908119275567382548) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 86871082516496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 7379535393577343860780) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810643) (lf 122607492284464) (lf 1810643) (lf 1810643))) (node (node (lf 95117487743109) (lf 3506487) (lf 6936741473815424745508) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 7822194189957278826520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 8265069186607118663734) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 630578718783406088) (lf 1990887) (lf 1990887))) (node (node (lf 936836693155233932) (lf 3178861) (lf 7674692304856976687146) (lf 936836693155233932)) (node (lf 34637770743847) (lf 810743593928343580) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 1062972116733624328) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 720657313635139596) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307817394313) (lf 11544059948) (lf 119307817394313) (lf 119307817394313)) (node (lf 16443154611) (lf 7822239229252087496734) (lf 16443154611) (lf 16443154611)) (node (lf 102762089264516544363790356) (lf 116009886548010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 1098966279539032078) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816699) (lf 747685509006147604) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 1008908582051905594) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11437512780695877238806) (lf 6641611585233067819048) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974931) (lf 116009483092004) (lf 974931) (lf 974931))) (node (node (lf 79791760605869320014209028) (lf 3440925) (lf 1098969579281874982) (lf 79791760605869320014209028)) (node (lf 88859811120685952419553314) (lf 9371765723749927010320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11732696719070832541742) (lf 6863008546213539004462) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 761941) (lf 1098994319501459506) (lf 761941) (lf 761941))) (node (node (lf 113809185431691) (lf 3375433) (lf 7674692301558441803812) (lf 113809185431691)) (node (lf 59926672416811) (lf 102264782405656) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 113263120072776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 936836692550746120) (lf 6778560549) (lf 6778560549))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 1099008059235991600) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 927841584031383580) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 1004393985898496014) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 6567779557548658819084) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1089541) (lf 140204578889967) (lf 8560027921910960783380) (lf 1089541)) (node (lf 999887088878010510) (lf 14227767363) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1384601) (lf 100066832859176) (lf 1384601) (lf 1384601)) (node (lf 2023623) (lf 950362886608748582) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 129753110380592) (lf 7379454317793767399556)) (node (lf 26940786663461) (lf 756688302966538264) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 7600878312461798129716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 127557509644350) (lf 1826975) (lf 1826975))) (node (node (lf 7600842271574514024582) (lf 3473749) (lf 1098969576328527910) (lf 7600842271574514024582)) (node (lf 59927477723149) (lf 139648178307096) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162629) (lf 139653010145376) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 6936741458422261956616) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691175955) (lf 13087473688) (lf 1062952873400713276) (lf 3691175955)) (node (lf 92487031301390908245950482) (lf 15033171996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 87970863013908) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452463) (lf 801717702841729036) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 7231970434992514236436) (lf 11074117765)) (node (lf 417827) (lf 783705503086903312) (lf 417827) (lf 417827)) (node (lf 846779546229620890) (lf 9371873823335123632168) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564270233) (lf 950362886877184042) (lf 14564270233) (lf 14564270233))) (node (node (lf 15944059559941) (lf 3309873) (lf 134151156957246) (lf 15944059559941)) (node (lf 11342749833) (lf 8264852997332330070040) (lf 11342749833) (lf 11342749833)) (node (lf 98531217785703672605851654) (lf 9371954894725486215220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 1062977069569114216) (lf 942183) (lf 942183))) (node (node (lf 79724190736521) (lf 3490145) (lf 93462649503786) (lf 79724190736521)) (node (lf 1062952877763625100) (lf 954855485616750620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 1004400582565707784) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 9002857859474782650376) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573011789929414664) (lf 1335324) (lf 9003074060844199149628) (lf 10330573011789929414664)) (node (lf 29140480991253) (lf 8264925058224903012382) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 1044951121959649300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846332147) (lf 9002857861673805905932) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355835527) (lf 3375377) (lf 90170691289124) (lf 13355835527)) (node (lf 95119098552453) (lf 7527028265980833103888) (lf 95119098552453) (lf 95119098552453)) (node (lf 11658617006051033448476) (lf 102266124582956) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1827019) (lf 14965784624) (lf 1827019) (lf 1827019))) (node (node (lf 774698310208405636) (lf 3506491) (lf 8707628904894762926116) (lf 774698310208405636)) (node (lf 96218878664843) (lf 7379481339386699038744) (lf 96218878664843) (lf 96218878664843)) (node (lf 128106595147973) (lf 116560447045686) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 720654014831771656) (lf 1925315) (lf 1925315))) (node (node (lf 3422724115) (lf 3309933) (lf 9002857878166480322602) (lf 3422724115)) (node (lf 61027123585067) (lf 927837185984806940) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 639588118470705164) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 1008901984982138926) (lf 1269787) (lf 1269787)) (node (lf 12685058197) (lf 8264979101420431556638) (lf 12685058197) (lf 12685058197)) (node (lf 134704738771141) (lf 116011094507580) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705476960436) (lf 6936723447322287325198) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1335429) (lf 1007677) (lf 846764700808478740) (lf 1335429)) (node (lf 1302559) (lf 1144016570873266234) (lf 1302559) (lf 1302559)) (node (lf 16577388723) (lf 7600842277067709333544) (lf 16577388723) (lf 16577388723)) (node (lf 103367511432038938879508502) (lf 1044951123033391140) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110512261111943) (lf 3359007) (lf 93469226287146) (lf 110512261111943)) (node (lf 100617059377319) (lf 7822320286348798918672) (lf 100617059377319) (lf 100617059377319)) (node (lf 1540256) (lf 9371765740242601426990) (lf 1540256) (lf 1540256)) (node (lf 761885) (lf 1004410481660166204) (lf 761885) (lf 761885))) (node (node (lf 96217938927759) (lf 3375437) (lf 9002857874867945439268) (lf 96217938927759)) (node (lf 33538124898317) (lf 109961363914776) (lf 33538124898317) (lf 33538124898317)) (node (lf 7181295691) (lf 139651399532616) (lf 7181295691) (lf 7181295691)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3473791) (lf 8707709977384637136946) (lf 117110136283283)) (node (lf 11215841098488869093392) (lf 1008908577555300380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412361) (lf 950357387439915022) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538449985582) (lf 8560027917512914272268) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 4630585349) (lf 140204243271902) (lf 8707610881700160389140) (lf 4630585349)) (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638710399019) (lf 102265856147496) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 950367284655325222) (lf 1777753) (lf 1777753))) (node (node (lf 2885804043) (lf 3309863) (lf 97867272798258) (lf 2885804043)) (node (lf 57727649128487) (lf 954846689523630104) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 102266661453876) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 130856044576830) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44531361898509) (lf 3424599) (lf 846767993571999782) (lf 44531361898509)) (node (lf 130303739125925) (lf 819741997224149020) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 950340894362599432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 936823494652854280) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671562903) (lf 107213658325020) (lf 8560172059089269456956) (lf 10671562903)) (node (lf 133603213615283) (lf 7600815249972386922526) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573265) (lf 1004392886789505044) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040960209) (lf 936825693676109836) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 13221798021) (lf 3457287) (lf 8781496937186935144468) (lf 13221798021)) (node (lf 1466531) (lf 927820693310242832) (lf 1466531) (lf 1466531)) (node (lf 9224218816401005428890) (lf 9371954888128416448552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 950367284923760682) (lf 761883) (lf 761883))) (node (node (lf 42334217805837) (lf 3227955) (lf 747687701318516772) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 6641584554839210524696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503843527) (lf 9371783759039157452854) (lf 15503843527) (lf 15503843527)) (node (lf 942147) (lf 1099008065611399276) (lf 942147) (lf 942147))) (node (node (lf 114908697059465) (lf 3195235) (lf 1062942977795948586) (lf 114908697059465)) (node (lf 26941189349391) (lf 819749693805658140) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 116007604043784) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 8707800026287440527368) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520954929289) (lf 10940039198) (lf 88520954929289) (lf 88520954929289)) (node (lf 64325524299813) (lf 7527082316872943042590) (lf 64325524299813) (lf 64325524299813)) (node (lf 679955) (lf 1071972719723921428) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 8707800028486463782924) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122313) (lf 3358995) (lf 882795697656070180) (lf 1122313)) (node (lf 99517413499013) (lf 9371702673355143708688) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 7822338316140471222316) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 130856849883184) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 3277117) (lf 90164114620452) (lf 918828891447050372)) (node (lf 102816082649227) (lf 6715425574329711493144) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107132035269) (lf 7822320309438543102010) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 720657313366704136) (lf 1597603) (lf 1597603))) (node (node (lf 12013707411) (lf 3244399) (lf 97860696031280) (lf 12013707411)) (node (lf 61026049777679) (lf 1144009971319816220) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 950352989259120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 765699906978791436) (lf 7315693645) (lf 7315693645))) (node (node (lf 2080595979) (lf 1008905283517022260) (lf 2080595979) (lf 2080595979)) (node (lf 16443154581) (lf 109961766567966) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 127557510103144) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 936826793187737614) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335431) (lf 892989) (lf 1044923084413141012) (lf 1335431)) (node (lf 10551960982613777367054) (lf 13423370312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1499317) (lf 6715425583125804515368) (lf 1499317) (lf 1499317)) (node (lf 2023641) (lf 1071972720797663268) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3490079) (lf 1062942981286101034) (lf 92919001391241)) (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 7822320302841473335342) (lf 1614019) (lf 1614019)) (node (lf 123160135106764) (lf 1062952873400885308) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 96217938911367) (lf 3408207) (lf 765703199339659302) (lf 96217938911367)) (node (lf 26941055082509) (lf 9371864807339775852568) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 139651667968076) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 7231862342004387381256) (lf 16443547845) (lf 16443547845))) (node (node (lf 810731505810817156) (lf 878294295977984016) (lf 1062947375842574386) (lf 810731505810817156)) (node (lf 1369121227842846736) (lf 1144024264971190300) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535388905489) (lf 116008006696974) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 6936723446222775697420) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 846758097833033748) (lf 2483200005)) (node (lf 10805780625) (lf 5829855753602429288464) (lf 10805780625) (lf 10805780625)) (node (lf 94905178124558541550600218) (lf 9371846801737359360040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 1062965521677123622) (lf 6510288969) (lf 6510288969))) (node (node (lf 13624254603) (lf 3244331) (lf 103364830937148) (lf 13624254603)) (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764448) (lf 950373883738456132) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 26939175837705) (lf 3391835) (lf 8707709970787567370278) (lf 26939175837705)) (node (lf 103915460010125) (lf 10603446300) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1004392885984198664) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 7674647250169005228040) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671546503) (lf 107214597963804) (lf 8560226102284798001212) (lf 10671546503)) (node (lf 8929061901273753084066) (lf 6641602572536254922782) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912724066449) (lf 116008409235476) (lf 114912724066449) (lf 114912724066449)) (node (lf 15973843176) (lf 6936777489418304241676) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 7674728321559367811092) (lf 2617368583)) (node (lf 29140078338053) (lf 6198817656675055681552) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094124085) (lf 7527082324569524437036) (lf 4094124085) (lf 4094124085)) (node (lf 679963) (lf 1062965521945559082) (lf 679963) (lf 679963))) (node (node (lf 81000834017453136196747268) (lf 3522869) (lf 8560036937906308562980) (lf 81000834017453136196747268)) (node (lf 32438747488267) (lf 7822176175558769311768) (lf 32438747488267) (lf 32438747488267)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 5239505895649074839560) (lf 1990885) (lf 1990885))) (node (node (lf 114909770817677) (lf 3211625) (lf 801734196321468458) (lf 114909770817677)) (node (lf 61026184060967) (lf 954857684640038940) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 1004417075240370184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 720654015100207116) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805780629) (lf 13087604776) (lf 10805780629) (lf 10805780629)) (node (lf 11363716799950764670996) (lf 9371756724247253647390) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728659) (lf 116009483894820) (lf 1728659) (lf 1728659)) (node (lf 7852433461) (lf 87970460073998) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 22541666230281) (lf 3293461) (lf 1071946882005975076) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 95667175669776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 8265096202707324796972) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 97862105415730) (lf 2056347) (lf 2056347))) (node (node (lf 43431850270727) (lf 3350935) (lf 1071946878650023972) (lf 43431850270727)) (node (lf 8633913991695816810658) (lf 7379517368183718068248) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128107668971721) (lf 113262180548666) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 6936642379230459625480) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3482023) (lf 936852081955274800) (lf 1220629)) (node (lf 131403384971407) (lf 918833285130780700) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858267791) (lf 1004406080392364044) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726061) (lf 87970325970956) (lf 15906726061) (lf 15906726061))) (node (node (lf 12550660251) (lf 12080144436) (lf 12550660251) (lf 12550660251)) (node (lf 134702322458773) (lf 8265096195010743402526) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1004393987374891044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7231970431693979353102) (lf 16577781943) (lf 16577781943)))))))
set_option maxRecDepth 524288 in
private def p41085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c39191d907863d547a9855f08260bb429a8f2910823d4206fcf57078e3cdc128872105020a1400a8019005e013c02b80531dd63d4c2af8f010a6a037c3ad875d0ebe3d6479883331e8e0f2c79f87d124860f0437c82ed08261cc47a88f291eaa210615b835b1829037e7ab87070a6a1264390877b12d625bc423884f120e21a425785e1031a037c05a8f3106663d1c1e587eb1e7d10a691984291e7e210494052838a4e259c3bd52819e6e0b447aa82c31e521cac156928124f20a3a940c2c31e5210147a85269a4d23cda93fc5f70fdd278e7a98eeb1eae157c29a89e2a46f211c45949e584a20a1c3918f530e3a3d5c79b8eeb0abe14d44f28a7892b7231436c885312b521061e38f3704a20c1c42092371e61210e7a88843080a22c4147484190820b443e24841878e499c18382c31e5248cc2148f3f055a09443b6830106fe3bd47a8805f080a0a3445788b1107e210c4ae884124fe0a1c017804f00ae014c7758f531e0202cc24c816f001d49fe1688f5505863ca439582ad0df61d1a933c3071e6e094400980bd050e3bac38e83271ead48ce7a88f3706b60b0c7944429878e09449198f0100a6499c14386df08524762936c30f064a302e6058f30885305dc1e38428a4d71d7c1725267855a3cdc183926d1e620b0c90b926b060e499c79b527d9e623cdc1aa8f50a4db48cc780817700a60f1c128926d08520ef2936c30702ee014c1568f3704a20bcc7a8926d0de600b402c82c305a23ca47aa835b0e5649ee1489279873249c64578985119149b60bb8053078e09448ec84298852067a919c3c724663cc4936833304e23d1c1ec9270a4db0f1c128926d0dba1b7c3908f5b07b23d1c22083c300460c0a936c3c704a20a1c009801524da0f0c3768302a4db0f1c2208f4707b23d6c2129274a4cb013c77580131e6e094419183271e8e3d5c929c44124a548ce1e38f3704a249b49199237861a0c3c7758f57009e1c741435233878e4994201926d05a23d5416c82c3242e3ca41568f3704a248dc36f871d0e4609d491983c11eae3d4c29380230ebe14d41728eeb117603cc41f813124ef23241cd5237878e49d47ad86ff0e5609441438015005e013c02b83c11dd63d4c3768499246e149c29a87891ead49d612887210fa20a1c00a83c0a4db0b64156830705860b4479492171eaa1cac9368f570ebe1bf41729273917620fc4ae8746a4e33d6c937c7d10fcd49b61838f3706863bac931926b917620fc934c8c90731499616c82ad1e6e499418382c305a23ca490b8f550e560a3c4588843117a499e93182e51dd61d7c1a18f56a4cb0f1c16c82ad1e6e094416182d11e52485c7aa872b051e22c442188bd24c63bac02782870e3a3d5c3af830f05c9498e05a830d05c549864c388bca4bf004400982a70dca0c0292ec16f0755212e42588d8a4b7082405a831708de0b8c92888f2a4b3127c02b87230985495e2f085e31ea6495624f80570e461312929c767060521fe427887ea4a3261445d524f851e0eb4926c8b111ab261c46a456580360c022afc5650cd2157a925c94510d1492643292479302241a922c8231eb5490e3e883c2a483208c7ab523f84a2015c3918282a47b25ac91dc981114d48e6384803f04d5278e62f89e3079e3c8414382811e6e0b4416189e11ea9316e3b880c70605302e2208f4693cb03043a289e3050e1b7438e830106fe1f024f0cc5b1e521d1415b8c0b18be1cac1a889e113c6279400a802f009e015c0298eeb14f23d4c7808701246e3cc41bf87c4a46f02d491a883f115e22ec14782e308060e9421983bd1e7d48d6430890301be06342574c0b856e10ac6054c5b9e52278c62d921706ba0d7c77a8f5901821db418052338df61c747ab875f05ca48c63bd88bb130a259a917c3bd077e005436f828694f33bac77a8165026a29e2916c6990c8a1af2915c24d00be0da4148522990de489e4c88896825b185c44d8983126d04ae095801b02591fae3e883eb0fd548967908f4707aa3c02911ca870fbe2a92829ca8715f6020465d502fa0a640bc1ec9110a4430f5c1ed8efea0a70f5c1ed9052a43f01743958290a43b03043b38304a4371cf43b187b2a4331aa435c88310cf61612489c97f1225485e7948f3706a63cc2791c2b7055e3c8a900c6a90b52146c2c344fb8d564802277c4fb09de18d290ac76f0601204e40988110df1484e8f482310a2307f4016450b8a2218742855211893e17dc38f84c68ed31dac3b486808e9b262c495474b8e9a1b143a5520f8d22179c106920d925a260c447520b8d1608343599209911a262c4a452078a2a14e2902c64b0d5216bc8ff86690d75480e35584d10a36169c2c3520189a2162a8ffc4d10d5216bc2c351fd901e20d28fdc6a90b761a6c35d51f98a36156a8fbc42f177547d67998f2706b63d0a8f9c80f0faa0f0a8f8c76d060947be0e891ed912e26444404999913e25444cc51eb83e6117421e4927888e03141814451920a261c493444f88a219fc22751e9837607ec11851e787020aaa8f2c1ff0455478e0d68189039d194650089fd0df118162e986050ca217a28f0c22b03f6067a8efc1b1043502fe05d80bf0d01477637886dd00a60a1a8edc24d06de10dc17251d982ee0f0278fc24904cd3ba678f803b006a3ba278fcf9500623c7a8ebc04d01e1446e383870f2235) (ReplayFast.packedGroup 6 0xc241718f51086e11f423f8f47092a20cc1158bdea5330c0c1838398a4d3037c79082490806104c79482af051d495e1f3841502f20f0290bc6470c6927962fb81a492c301cc15443a780aa484206fc3a70586037a006c2e7001a1b6243cc747119a210e4c08960907f080c100802c81bf0e9c156887924ae3cc4794921705a23d5439580df253220fc93440df81be210c1f189e510f2318a94dc24d086e496a4f2d2571e621d7c7ab834106863bac7a383a704de210c1f19257242e3cc412680df1ea210dc92d8f01085e05dc0cf48439e520e9c1688f550e56495c90b8f31049a0ab479f89e5108622f24f2cf29074e0b447aa872b24ae485c7988879055a037c4f2824d05ca0b8c369800700160a4492683b0a533093445788bb0522001c1734863930e218a94ac8bf246e48aa41ec83d001d4a4e09a8396a4f70d8c1cc526d8402114a92bc3a705a21f141d382d11eaa0b0c794872b049621e41568f3724ae3bd402f835d24f5495e3b683a705a20944060837f06020cdc3e3524f841211ba43cc3a7055a037c79b8251060e21e436e87170e3a1c847aa8f571eb60c9c1878eeb1e6202f4180830306a210cc9368f3f1ea2093c3e582c31e521cac202924e90f30c1c79b825124e63d1c1918eeb009e0a1c43c83f51eb521e618392731e8e3cdc1928f5706163cc43b3825106463bac0278287017a0c0c21992931ea64a541d380df05860b441f183f31e52142c79f8f010496495c3e5816f0762234c41f887908da064294bc7290e8d4a5602083f31e014a4e027855701ed4a463b78680a51f26044b5528d809e154e1288552a51749c41cf52898bc2178c7a99287893e4a162ab84c6a4fb126438585e3095d49ce24a8f0ea4cf094402983f9050d154e1f682868a87154c2a18680874f3cdc12883a7060e499c1418281009e3bac19183ed1e8d499e1d38f370e3a3d5c19383251dd63d1c214c3ed16fd0e9e1d38f470852490e40e8f5a91132614469485590aa222291ac67b0ac148ce46b8981117d48c636c8967130a2552427c84f11a548be0378634a3bb127c2634c5f80e618d2427c98511e521064b88968874f0fb42148f5b01be27847a9870b109e1c747ab8b7f1dd6157c29a8c5f06663cc41d3884096ff0944027833f04fd21063af824d016a14d4420484f88523d6c4f08f530e1612641288281050a0ccc19f8341005e014c79883a71dd63d5c780824d016a1d7c29a85e305ce12bc45d8985120510a612887210852213c7a383fb06660a0253cc06d054d278e1ce886312e3261c465486985460a9400d86e50609213e2148847066a1c8419b8251109e3bac7ab80df00ae09dc0298f530abe3c0429a820916fd211e3908251108d10a639082510852211e1fa828088531c841288429108e0d34027884f87ea0a12423cf3108523d5c3af83a7049a0fec19f89e11dd63d4c05a85350e0e210691882e688533cc4390825106823d1c214843308723cfc1f59243002a0a12214c3f508510e9e7988f37242e0d5c1d3806d1de910a61a18eeb06823d1c798824d0e42037c12882850022014c780925b074f3cc479b825106a2485c1ac82a70e7a3d6206fc251078e29e42148433074e21a41838841050a00544238f5b01be490c19b83411e7e3cc421c8f46908f0f1c1d3825110820a140298f01009e3bac0178869060e27847a9849914f21c2c1ec8f4706660d0493e8f311eae213c05a853505ce494491a484190d20c1c1d38a7908521c744208f31108e3bac19f92811e8d211e4348307074e1c744208f311eae1c847ad884f04f61bec36d83c713c23d4c24c8a7904a200f405a85350ef6259c4b5883f108e22ec48382e7095e0d4490b85e10bc60a9c780801d034921a61d383c71e6e0944140827f0e3a013c7ab923310d10e9e4b88a79085210cc1e38251074e1c84143801524863cfc4f18f3113cb10ec7a849e384a229e42148433078e1c84143801524863cfc0298f01009e3bac02b80131e6e0c0c3b38f57064e278a1d3cf5b074e48bc79f43a785a23d5437f82c31e521cac4b882ad14f210a41e38251074e0e941e98f0100a60a1c38e87231eae3d4c24c89e51e62485c3af828f0db222c44c3895693cb0f1c8ee805314f210a42198251060602f493389e4a45f25c453c842908660f1c2128251245d25c61568a7908520c1c4b88f3105860b4479492171eaa1cac9408f47067e0d047758f57016a1d7c37e927305cd4a0621b8f5092e329e4214833308be3d1a429c85312e149964c288ae94f3092c79482c3049a3cc41e3825114f2210438e8337050129e61278f3f049a3cc4128830724ca09fa420c0df10d221047ad4429878e3cdc128842914f20c1c140827f0e3a013c7ab9233864e3baa53cc3c70852094453c871d05020a141a080531e8e3c041ec83cb1eb649bc79f4a798852037c7ad886910823cc44278f570e0a0f1c4f08f5314f23bac19f8c1590463d1a53cc0b50a6a48c417449e184a2015c391828490d3037c7ad8f57078e3cdc128923f050209fc7a986db0e2e004402780531eaa3bac2af8f010a6a29e41e989e10f823cfc20991e6909f037c7ad8f57078e3cdc128875b0eba1d7c7ac8f31108248fc13f8f530026013c1808eeb0abe0dfc29a8a7890833d5c1e38f3704a20ccc19a8f471dd60f341ec8f3f1e02014c0bb82850dbe)) (q (ReplayFast.packedGroup 6 0xf02921c9451211490693288a2a3b71b7c3768788977f03dc4f2c5470ab21a022fbc04d033d17ce4158792898f1ccc37c43bb89aa00b2006c25701be3c841248d5d1abe3cdc00682ad055e0af47948f5508261cdc154801b003a01c41dd83bd078a0f1c1f283e70dbe1bb43e98f011eb64a9c01f870d04d622ac3ac894509ba13bc4848f53088712642f184ac87773cdc06f8f21001a0abc79482ad0826095c15e8f550e6e0aa40368ef500e201cc010801d054a0d441248d5d1abe10cc1dd83c1078e0f941f083e71e023d1c7ad803f0e1a110c18e8f3104d60be445186f9130a1c4445d8bbf1ead110e1248309016e0b8c45f8981114e09aa1ddc6df0fa60edc31a84310c9e1d62006cf3704ae037c79082490886104c263843324860d449298f31061217dc92091db05523d1c16583e113ca11147aa92570de61f241dd87d11eb617cc45189851176255494f800d016e3d641c08ef48be7037c79082491aba357c132826707b600bc021803b1e0200b47a98eeb017e17cc0d2525781be3c84184835104ae09248ec92811e023d6401f838104ce3bd445180b7130a22ec171524181be3c84373873d0e6e3d647aa8703250117de2198d5d1abe004400e807300e201b42fb8ef50fa61f441db863524823d6a929cf370886131c921835101be3c842209256a48710cc209825701be3c8492985f705460aac165873d1eaa3d6438192811e6211047a38f51063a0d8c921528184ae037c790824906120d643b082e5117e2604453826504ce0f1c01f91d91e0117de219841304ae037c79080110036007403683c11dea0f841f38f471eb617dc45188a5130a261c45d88cb25023cc41ab80b7253d4a0606f8f21063a3d441b08bbf072e3d5c09881351dd60cf407752538866104c12b8d5d1abe1b9c37683bb0fa61f441db82ab1eb6004400d807300e201b431a8ef524823cc41808441060e3d1c7a883612485490606f8f210e1a09241ab8309016e0b8c45f8981114e09941ed8f0103c6067a263c4430826095c26392410dce0aac152801d08560ef2920c25708260efc1e2801d08560a8a263cf370886490420984c704ae4a04929801d077a0f141f086ed1e8e4a9c92152819e6e110c9208413098e095c37286e7254e0efc1f092431e8d49a605b8bdea4a73cdc2218413098e095c06f8f2104920aa416592531e620c248ed8f4707c20efc1de87d102ee3d6c780803f07b64a8a006c7610e5200328edc0df1e420c2420982570bee228c4c288bb17be02dc77a91e71eb23d443b091daa4a73cdc22192410826131c06f8f2106fa494c92bcf47063a490a929c25707c20efc376830306761f02921d2a10bed490620984c704ae037c790801b004602c41de83c507ca0f843738f011e8e0aac01f831d0bee228c4538985130222ec4328bdf1e620dec05e8ef51dd648961048c0a97bf037c7909281253d131e12b8351098e006c01182ab0dce0f12263c35104ae131c155801d00da0f1477a86ed06ae4a62263c3510dca1cf41828f5906b23cc2221cf371e52110c1ad8f5088873ca479b825701be3c841248d5d1abe131c4c288a30bee3d1c1f08bdf13ca099c01780010006010c01f803b1ea63c04775849f02ee067c0d281e303aa077c2f992250dbe1f543e980bf0c6a00b426a806f098615143408443045e0812912c17704ae037c790824923b20f0c201843308820a3479888b124c20b8a4f2c3e101be3c843868f5b0fa227925efc25701be3c84183831f06120c847758f311eae02f492949e58df61f9a2fbc0df1e42092422d831d17be3d6c1f385f71eae1c241328267244a00bc021817713ca3d4a2fbc2570fa2495c1f380df1e4209246ae8d5f0e3230541318267244a1c3c38191d91ea63d5420b849f00aa17dc27784c4982b1c6406f8f21005e010c01f803b1ea63c04775849f0bee4a125efc2490e1a0f5c13244c79e523cdc5ef84c707c20f9c9218f46981702cc09a80d897bf22bc06f8f210492100c934828d0d8a1cbc000805f1eb23bd45ef92a104cd2f7e12b80df1e420c1c18f831d06123bac7a38f31017a11041bf82fc898f3ca479b825701be3c8426383bd07821f447ad8c0b01be3c84219824917be3cc4220881d1e8d2f7e45d88af05ca0b8c366800705212efe21980df1e4209249358f3108823052263c8bb1e523cdc12b80df1e4209240118015005605b40bd817902ee3c0401f8bdf254a0efc36f86ed0faa1f447ad870d07b609a4454897b10fa4a9c5df8303098e3d1c19d929c898f490406f8f2107b600fc6ae8d5f067a3bac10481910bc2178c7a98543098d2efe06f8f21007e09241ed870d04d222a44bd887d117622bc79882e505ce001c05a828d1dd62efc9548f4706924a242328190a5530d1494ec81b1ead2efe6af8f51086e11f47a3929d177d4a9e06f8f21060e0c241818f30a54b037c79092a518170c741848c0aa54b10cc06f8f211e0200fc12482e51e62110491292a3a542098a5efc0df1e4205dc780803f117622bc7948f3704921b1c366828f0522001c5ef8433253e3cc42208f47244a0c7413492a1914a261c4658398a53f092418482e297bf05dc780817902f6008c79b8257077e1f543e987d117be3d6a94ec49504554a661828f3097bf037c79083db01be3c8401f82490d8e09a4452898711961d6c6af92991e62) (q (ReplayFast.packedGroup 6 0x25e62ec8978a65b1ea441a50dba262451c1e890da9e6b3cd489482b121ed4cae374802ca5e718f49795329872644a2993c28b08214c962d884faa647061c10753218d2e0614973931fa576073298ec6af038207fc118531b83e611740c2820ea633034c10653178a361a0298ac6a912c14c4e3488187262306ac79b530f8cd619b42294f598d5e3d6297ec6a925f94c362c0812aa6171aa496e5309813202440165307881a4c1621e930391c623ae4c588eaa603174c25385e4a5ff011407948e19322238297ec64d0d7d4bee3d692f8926b264449a8616a5f31fdc3fd86f8a5ef1aa42e3864b0d75265e4cb892392fe248a97ac08103a14bce0c381cca5e3034c7c252dd8b9a1b02419c6af101e4b7441952efa2be0d4c8bb51eb874a47aa7adc8131eb54bb62ee86809eb7114c22a83b91eb54bae2dc858aa5d31a6c2e086baa5cf0614235820ea5cb02040e552e38e2e0a028f2c6af23c94b86357927317be07ec01652df8c7e168c35952dd8c5618cc8f252898bb24a22450c90111414b6e34d85c30d7923964c188e4a5b3073496bc94b110b260c44252d58fbe3cda969c6171102264449a52d18f4e1612967c6ad045619fc41952b1835a11f496652ab8d4207e43598947132206ac24092aa912f4ac444b52cd8c821a840fc91ed04354b2e406880b0df14b26026819f258f008c07b52c58bba202c3eb52c386e2461241cc6ad101e20e22fec5d90d3a17f2960c5d90bf917e625885f8a57f17642fc494f92a2253a95ec20f2577223444152b983e206ac77a821aa3db47b40e640af8d5a1ea441b40ad815a004405747af8f5a1ebc37c52b7830e3c062e98f00a56b1c4c3f652b38f361e8437c52b19322251a955c897043549ce35781c1045549a60fe810b04513cde31e85d31e6d49163b38300931f26444c7522d826608327adc2f90df13d660e091e49eab07e440386a703620e9423e843d11d6262c44c821a9313262c4c44f53874a0f727a8c0d31e7f0204770491193162442496c98312593cde2f481cd1e6324ac4c588829e431ab44194f018bd224b44c1888f041d227e4a8889e911b262c4464ef5841e357e44b899111153576354922c982b19043594bdf83fa08aa133c04304cd25e634e84b10bf522be04488af130a21624b6c7410e7e18d24b0c80f12131ff441948d98dfe1d1a469d2530fa200ac37c48bb84a61d044b048b38dda1bc40bd83c2914f156407b4005801a3cfc06f8f21049235746af8f3725560014183830906420c7c18e8f311eae3bac7a382550ece4a9c05e8927089227941328f01007e0f3c0b788a7116609a4451898511a60ec43e592a51eb522ce6af8d5d1e6e037c790800506423d5c1848f31063a3d1c18382550ece249c18f8eeb254e11244f286fb0f11229e79b80df1e4200141908f57057a3d541838d5f1aba0c24798831d1e8e09543b38927063e3bac953844913ca1c443c44265809a03da002c8b31e6e037c79080051eaa0af413288a5130e232c12ec3510731001645980df1e42092445380050df61c5413580431ea5001645988a7255622ec780825d001a3cfc06f8f21049223641d8800504d61c3c3868f531eb60fdc93f48d9801a3cfc3e487cb1eb60b961fb87e684bb3cdc12e88b3114e49cc7a392691e5204c41a880df1e42092446c897b12da230417286c704d600bc001803b17be3bac79880bd01de0df419e8f590eba3d5a172c8b324d23ca412e813125563cdc1a880df1e4209241728f3106f63bd409a8eeb009a02f407780f1067a149c7ab87090ef522ee45988a725563d441a8800d1e7e037c7908249007e05bc91c826b1eae1b1436386c9076223644bd89790f6a17cc7ac48a7916649a479482cb24e63d1c39b825304ba04c49558351001a3cfc06f8f210492228c4538985130222ec46988f508de49144848f0102de082492e83b11dd6100c3e486d305520b94008801b00423cc407782f10df124269398f47116649144558945121249a479482cb0e6e037c790881f103a3d5c7ad8c1507ee49fc3f787591ea6178426e84990e1e12b2922c7110e2649147ab488792a2221a956c0bd01dd49a679b80df1e420abc0068f3f1ea210149558351049209944518985115e234c1468009075548463188508917b2224451425da5563cdc7a88351001a3cfc06f8f21049249a477a825d1e520e041bd8f591e621d841728397917a261c465839c84bb10141578397119a260412e9210a4ff1c7c93f52699e6e3d441a880df1e42092445992731e8e4ab446688c91302261445388bb12e609941578f2924d23cc41be8f59103e20744158f571eb6305413592af8d8a1b1c3c948b3801a3cfc06f8f21079222ca956cf3706a20e72955cf51001a3cfc21a88b3a4e63d1a12ec6c90d8a092445988d7051e09741d652a984920eac002826a92ef22cc415898112ee1e4a908c249114e22cc13380010519099606f8f210492098c132802f008600fc01d87090e1a3d4c7808eeb1eae3d6c2ab9210a54f1d9c05e833d060525c64b888a4a54b1c643c440f9818a1a0207ac0f5002603e2951c8fd12f623022b2c73d0eda1594155529f8e3e1f9a94ec76106e202dc17352198c3a187c90c48f792f623da94cc0b706d20b9a944c6990bf94a1624c8535095d4a0634080bf0a8a03da92bd2511145494e12b83e70fa2) (ReplayFast.packedGroup 6 0x1142af4913809a03ba276c617122613b23cec5210f3a16129dcc6610a794ede0ff8230a76b011c05353b38046067a9d8c89b1242484a9d7d2f910614e463b485830a4913262649390a75b132c2b953ab8096130292dc1c324b54ea60d581f104314e9e4a393a5a44e08629d1cd5f0431265e4cb8570a743246c497539f837600b29cec0c900594e6e38f84c2a7331dd44125397894e417a3f7c51b0b091fa63f786df0fd14e5678f939392e20e829c8c5150ae54e3e3308572a71b06ec0be538ba4763c7a96fc695030e4b7a9c4c8bd075d4e1e3fe8f20a70b1c542614f319e62072a9c1c0bd01ed4e0634c86450d754dfe3b68302a6e7015c3918286a66314542b852eb8d164de2973c05509854b8694c80dca5bf129c2f3893310aa4bca968c53f0d014ae60d692f2a56f1a449bc894b25572214979529b8e2a12fa94cc84510c94a162688506a4d71a6435f5263808e012c2fd525f838601a60348634a4bb014c2ff525b837a00b291cc5370ae2487e48e8916a4271a8c9b94f018d223c02907c1c125c1482e35392b8a3cf1a4495b51e3849a496a8f0c6af24253c8e2e9920e93231a84905498b8d5e47824c3c7f52661261632092aa93071a5c97348d384ae234a4c0c355253525fe31e91e292fb16c4968497b8d564baa4b9c6a125bd099e387826690d30954434496984964a624b2c7072509229e1a288a68acb09542b24959856a3c8a4abc24f24b9255615c921e92a309349314945849a49aa4a1c25524bd25061249238843b1a9c10e428d84960a32480c25323cd0ebe12783ae875b093c1d643b1849e0ec21d5c24f07550a461258290852b092c14a428f84960a3a173c24d05cd0b8e12682e285d3093417442eb849a0baa255c499095512b624c84ac8953126425444af893212ba135c24904d515ce35185728bd3174c2f445e58ba61792110c6a7044108663538218843f1a9c10f482d8d4a20b22bcc6a30af115de35185768ae31a8c2b845758d4615d2134c24904d1098e124826291e3240447848df9202237a449c951112521164c0884490f7260443d485b9302216a49bc987126d24164c38904914b261c452493f930e25a2030c97f00c1246e4bf891a918f25fc463487392fe21ca428c98310a1236e4c188da90ef262c43b491993162462486c991121905c64c8817091d3264447448ff91fe25f249ec8ff12c9242e47f890a899f2514267486d928a21b242ec94510b923f64bd88fc90fb25ec43e46d9930a1b6228cc9850a3120f64c2883c927726144b948fb930a23ea36cc9550db124e64ac86d8926f255c36c46639286198a48ac9410cc5243649e866290ef24fc33146179272185a42bc93b0c2d214649b86168a33245428c44cf921a133a0b8c87702e1018642b8060801f214400748499092003a422c845001d4df6395829384960a4a9bdc1b104371a9c10d53798c821ace35086b282f30f9c3e88179082a0f022fcc6470d3a17e296dc6a925b52f7e3578bdea6170914985527d808249f294ec24d253929e61298a78a43b095490e527587d649d290ac255242947f635691fca3e7095c8f951f184aa47c2143c251050d0a161288284897f127c25f44c5893e13123ebc5dd0fad249e12a892682fb177c0be428184a20a02141c251050509fe128827e8553094c15442ab84a60aaa17ec25505f91b0635486c08d7f1aa435f46bd8d521af235dc6a90d750a9e12982a6854b094c15242a384a60a8a300c5d90c0117ee2ec85fa8bff17642ff452589461492260c49f0981475e05d91d68987127c26145878d56161a361c6a90d85136e25084da860b095418242ff84aa0bfa181c25506050c0612a83008b131aac2c445858d5616122c5c6ab0b151636355858c90631ab441848358d5a20d21e1c25707850f1612b83c48783095c1e043bd84ae0ef21dfc257077d476612b91d8845f1abc11742298d5e08a2115c6af045508b6357822c906f1ab441b45bb8c9616ea962c7f725894a9e12a92a698b7095462d51fb8c9647ea8f4c6af23d14dde0da81ec84631abc118537589a618d29b9c2190cc215ca9b8c1ad182b190435081d125ae30529b7c51b0ac14b360d592cca6db0114052536b82c202b29b4c077039d4d9e3998758a6cb3b947cf82b91f914d8e4758898a4d31abc934528f89ea18d273cc5e31cf116ee354869b0b761af2483c77b251e241a9b0c69703e61194107492b9256262c44181c8a6bb1f7c9ae52e98d524ba2488c4cb240e13ac4888918a6bf042c088802ca6bb1a5c2358f00a6b706dc8f25359a57a07229abc6a70356086a971c25125c54d5627980ac912b240444a48d79302235a9a9c88f110a07229a8c80908fe47aa9a7c0d31f054b76354823b25b94d361c9934b85164212484c6af1211243e48e890ea69303a401645e78ba6179a9a3c0d304214d160c38f36a687247443753198d2a4c62780c18d1e014d060c6820ea67f226c4728410909b003c4a2884ca67b1c4437c533b8356073299cc0a1266f172c0b451df8d4e122c8ef49618d5a258299ac6a7090e477a968c4d125a14cce32780a102d605a405c80f700a20134284863103d924c64a8893090eb240443a487183922214438491d93222472922c04501dd074e12a92448393074c30581c8a6631224993532d8d5a4cb22fcc5d90bf14cbe06985950291)))) (q (q (ReplayFast.packedGroup 6 0x489c4428219027207226d7c69529ee06142db85c91a42344c26586431b5e34b4a76946f180136be69086a30fea36baa7cc117045953de0c286c10d8619b4310863728de08ac60052df884a10ac21794c729e253cc0d687df25bd535634d94d4a5bf18f49f1901f19764b7c660546f83e251bc99d54f581a63d9aa79c7df196553c65938afb0fbe2aec57d8b27031a5382a09c7e9279f1f7ca0950658fd2419259bc1ad03562cda79bd3cf0d063cdaa77c117045d53b6a7286bf29d7187c31092cea9d306aca73c1f126415396336866b27a63c82a71c18529c14b4e831929b20d136be0d6818527aa36bc96954e18fd24092a40c7a90f7d407e34d94809def407c16a8ef6a9bf192c2e486c289db1a8c26584eca9bb1a440d69344a9b7116c24b54d983e24d5aa6bc61f1e4153562e186c0a9a723c442b54d18a4a1a02a67c3a508fa117c8c854cd913e239aa65cbdd15f6529c82991ef27cd51aea358220a0bb1f7c82e54c9a02e0f2480654c7885e10ac0d154c58d1e3cda8f6c1b123da4dea498c5e912620f72a61d23b10c953063358f20a97f24c47a954bd8eae172c28554b7a96e52fca5e914d06523e82a5fc309063e0c747d254bd86220c4c7d854b7a96e43d47c6831721c552dea5b8f8b0646439aa5dc30906420c748b554b986220c548c154b7861a0c2c7c854b586120c7c7d654b3a30e3ef418b915aa963014c647c721050d2f865e58bc9979212342418be097932f242428c8e97972fcc23f848b17952fce243847b09122fca988c685262152be2de80a6a95b06ac8f69356a95701548ee54a981023052a53c1b1035a2b4227fc68d0bd113c627f84f10c691cce39a87330c69529634285e8a947528431c863d0c762c52a50cb270c8234a2a4fc321232d52761d28a8aa9371c741a18286a9332c1ca478ceea92f129c2f35495a16604d47c3549380260c02a48c63d279a1de4496898d1049523e34787df25aa3cdca46c1ab17d5522e05b835705c552262da86c0a90f0cf40e9548585da1152a41c2f50df124c649888dca90317043604f5388be3d4a443c88703994c0e0d6840d874a11fc3fa935126061032930d26111954ae657d92b9196551fe0f9869708ca0842777cf5f1dde04fc7ef4ae795ce32029eac18503992b9e5758ae7047a4f545b15445a57a072a9ead3d5288a2f140f8863d26ba107c6315445978a061c34881ab1e6e061c348947f18c94f560c3869127aa32145e293150ffa31bc41b84650f52482c2408c5ca7ab061c3488c65190a2f14a228bc50c7a47f43d493d518b951fe245881d241551f644988ee834f225ca2641a3834e00540d1545783e64d6296ac1ad25a92b9e5758ae716c651f4641818728ae279c4f486a10d22174c3fe89611e4220dc33588030cf6202c3d38c6f18fa4acc0f993611116223c446890d125a252428a85e70d6631e4252858f0f02156aa3ecb6315ce320c0c3869128ae31940d6947d28fe2f1411c8a7d106e47f430f862f18de4d84447888d110a24b44a481cb0bce1acc4b98077094a163c2848c74a8ff061c34891fd288951f6a2b81870d221e2c3d487a718ba31f49ea8bc5047229f42cd8105289a251c4a4891d111a1d342ba85e90cc2207410753d5830e1a440f88487266a482c44c881d27a951ee2e28164a8f3004c053522d835607c431e81870d224f442f489291266489c44a922d043151de08193a2a8df207495e5445a8de31ba066d4451115003e06980cd0956242c0075475809e03baa39c1230b1951c63b6837d060151be232847d241551b62da87ab0f8951ae9de8576a8d319a435d5467910a072aa32c0bd0601518e3d594618b561622a2fc06726d951762518680a8b7515c64154598e421f92a2bc83b190951560838218a8a71ea48fe54518a3625f2a1ec48d2879513e2cb8984a89b1a14359544b8f4e1612a24d227128e25caa23c7b1106d511691393e6a88718cc1185441853a00b2a1fc487287b040410f543ba59620c2a1cc1f9286f120410e5435809e0a1aa19c71928631d8c37c542f901e114a9f2c10327ca15d2a16c103028d50ae0818218a7b34b2c7904c7f83f24f62573d42b15ce190463f542b8c7a18e4574537180fe4dc2a14c90b1159509e38d84c2a84b129c0c68f22a84707c48ef542183e2086aa0fc4db0c69507608193aca7431a3490393a10bc9506e2538f80a833201c48654178fd250563ef818d282711ac82c54119116489c48e93e9a7d20862a07c6e70fcd50363e787e6a81702e4077540989a21612a03c1f1041d501628a890ca807187c31981eca80317143e353ff80a213029fec67d0ac14fee081821ca7f3132c99853f7898a1c6c2b0411f823a047c016490180da2402909c4cb242547e62d591f8a7eb225c35953f387721f5a9f8c72323b94fbe491894ca7db17a43a693eb92921aca9f4c6130ae509ce139802ca7cf11f40fc937aa7cb198410c526b8c8a49aa9f1c64b0b8e1b0a9f0c88d04194b5e96b92eaa7bf18bc2c653dda5d6251c9138641035607c410c813313214f6e2589284a7b312149ab53d780a2130a9d8c88527614f563a685e8a7a718cc11553d19e6217a29e7c64b0d7d4f3634781890fbe17a29e5c0fb04614f2629d93c7923622429e2c063014d484e0819212a787029c9e0c01d033d4efe4078f20a77b248c44e53bb8096) (q (ReplayFast.packedGroup 6 0x84203cc42b085e2bec03e807903ea4d5c9138947170a10ac2178afb274a544c9759507257107de4fe8a012a4507d621580cf274a544c2178afb084a32cc03e81f502fe27f4500848b090e3344a918c8c83eb190495891ed196e122c2438cd128a6323203ec42b03e22e1203cd3a52a2610ac2178afb0c82109410b897f13f627fc65980cf0bc22a1c9ed93dd27c2536ca65865703ee07d43598c15129601f403c88851092073443e8190a9b7191c320889b244e22144a381cd26f205fc34389791981532e9f3943f23be086465b8c8d19a2040ca9e53e195f6085c8298c150cae532a9edc58f0b42168c2cd8cc11976331c3ab864727b54f7610b93a5085e091c0f895130d1610ac5438afb0c8210944bf80cf0d6630544a493dd20a622340bf864712f23304a6d9346a74b033c217842b084a1a64322953b047a09149c0858f15f632cc5c28bdd12fe2a1c0f894cb23f616bc9d28cc1198e129408185fb043205fc9f054cb950e2f7457d8cbb20a6190c0e894cb110232dc913891d287e477c9098c8d19a254f6a9e8cc6a74b07c42c791fb0b5e330466380d30d2a145429c8103274a245aaa0c0bf01e154fe44e892311361a9c08184cb10a219742b9553d8f6247f29f0c89901a61a549f0553ba4d6033aa95c6450d3254ac3e891d92a5954e63e895378e321f9aa94d2bf2a524b02a9ac4950d7d54ce1df87d50fa63c82a98c4532a5f07fc123552d8fce1c7c2fd552ba5824afc0bb952980aa067aa93c66b0cda1152a92c2ed0691542e11c950aaa471ea441b88350c3e1fec33585fb25821c7c965550baa164d7aa90c01101e1547e3c2834eaa3b1e141a64cb588ca32d2a8dc631037e161c291802caa33191c4bc551784724d7aa8ac6470a1d544e2158cccaa233e9c1049162aa1f0c043b687670f85542e08b94ef045a542c310866d2a1b013402885fa932f1e442658515132e20b29afd2d526be144696a822f045a06fc288550ba5aa53bc08b81bf045a058c0fe809b0059542697c8836a9370434089802ca56f026c049802c89ff013ca4d40cf819e13fc21592b7199953fe05c8128a56f033c21592b7257320ec66852b7a9fe10ac0678425196606b466592b9256e2e1295cc0cf08564ae454395078b1e10ac4fe8a012a0e32ec2cb859d198e33043d3851b0f8a16143a887550c5e50eaa83c58f085627f450090b50eae1f1c3e287630e3654163d09451a5f24f6295cc6ad019e10ac95c85a30b42166c65d8cc128a2331a97dcf2125f620d295cd4ff0856033c66584250c8251344a58885085e4ae45c254a98b4652a2a81c5b10f4e1f12a80c93d115953fe21580cf085e2beaa7ec239092d53ee33d855aa9e707fc22954f183fe08b2a64c6210c621432a5ec4d9022a161aa4cc32121d142d605194bc8d071a0ca6483cf079641ca341d015216a0f5483840cf819e1a0c5d64f5588be3d5296ac1fb037608aa341c42f019e2aec2128b930d06526434292d4a9c720ec59754c7874a2fc2a4cc0cf09fe2ebaa09d42909554e362e5816aa03307ec9c64ef7a2ba0c248ba48798376479242bc2ed0699033e42b8217085e1094341949910ae21e421781f1042e531c21594a7019e19049904879885e1a0c27f842519e253c4595485789fe10bc21286832826215ca788cf090af538c24a845b282610bc34194c70856109432090192026215c3f49025244621e40e681ad29e633ba43cc6412026215c34582ad11062214446894b042a4bac065858f02d601dc1648ef7201e1bfc1ad872b10f20e7aa71d413085e1a0c27f842529c630146008beb0d164b52a71d413085e1a0c27f94c729c6125c11c94f10d161904235903f10ae4b5455254f19a521a4496a54e3884a531c27f842f0d06504c6788cef0c7211ac80b8239207e215c5465413885610bca6380cf964e1a0c3f494130fbe1254812400f819e003aa09cb270d06504aa70c703272953163a48089291f21744b1538b87421c249c588cca63f0614345931f2635523602280f0a8df14542ba48578d16215c0e48145027e1acc904821490af1a2c4418885111a252c10a814325d513fea63842f0856109427f849510ad4f3e0c69058a73f4be479052df84e24be2969c18929894196176844ea08319ec41a4f3784020f026d7c1ad03562f5242bc245047a215c57d8ccb170a4ae45ee8a8712fe1a440c38881110607c4913888d04320834081813701a604d46638cc10b52410242bc245047a215a4bfc1ad2919215e34187e910ae25fc9e78b2692ff5264a53948f18022a9434b846b03e240fc9ac813f28dd215e3418bad291e2aea341c683175a1b060c48aba8d0706140c68b268c0b06fc9cf44ff884a10ac21794c729e236bc5d68b8517261f7c5d68b85031218f43028a5b29aa537c5d18b9d09fe24cc42a897f0b9a41943f492d28c0b06b45d68b85031218f42e98f37173a02040e788811106215448e874d0c0a17a427f86830ca62e8c360858f0b522e9c26588570ae61fd408192de9e6f2eb45c281891e6d4b7e5d894ed167d36be215842f298e53c46d792df030e5382969c4a709d24b4a96fcdaf085610bca6394f129c6332a6d7d01f084a10ac21794c729e24b7c67781ad1996061468d86951b5e2a940698f6701ea404ca378c0129da34b4a7b840d1a0153de2398496a8df07c4106888b111e) (ReplayFast.packedGroup 6 0x39ba6e5cdab2c0619cc33884551b96395620f8be18d5a1abc5f08bd32b8e325a6e5d5eb1d26372c71a82af1c220fd47414dcb9b56395474995eb060e3ad475c929d117e235c6e58e83903a3af26e5c2ad078e0fd470883f707ce0af415d8dcb1d0657ec0b7843908060eaa75ace932bd61aac35695bf24363ad441183f51d79580eb01836106ae3952b01ce6f06da392a6d5c0fb2bd657d4adf8dab2c031ab435495ff995a20ec6544ed59c1a39ac1578e309c8339044118e469da33b444118ed4abfb019c15355fb854a0a8c39b80671ac53b7603382a29cc73aa440e8edc9b27364c73155f98872478aafac3372be957de39b82a6abe757cc756881b1d4957d6afa8ea510360fd475655f587ea57ce40f881d1db139ee73d8e6aab833a7440e8ed4ab7f57cc1a495bf2b8257c2af9c6ab0d5a1ed490d95f1abe257cc6ff82bd1c7957ce15b82af1c3157c67028e73056638a273dc81d1cf557ae21595e98d5257ac41d8c54ab6f57a4adb55ef826a0e82af6c05b011130c6099805b010d2ed65da8bbd090e30c25dac48d09122ed2af5c6ad18b126664cc882cabd31aac357810502022edaaf3cc5510763162af2c971252557763da838aabb74904ae54dab9b56576c1b195dcabb7576c7374dab9b563ae41b08e76aaf3095c14b82992af21bcc01655e3a9860362af0c0210df141761bd905cabbf0174ae155dd86a20de41ba8d9520ba38a2aedc35106ca0d7c6d0905d1c6957661b680b705cd575e02e82929cc7398c1ab8daa9bbb1aac35780b91bb9575635586af2ba7018c09755d18ec20b9a6eec14f1bb9573e0318128ab9b1ca43a44d938d561abc1a8835906be0d947138d9300da02e409755cb80be0ddcae155c980ce00b2ae3c47d1939571621082aaab871cbc1484be18d5a1abc5f055c18d561ab43b6873d0f6556fe35586ad0eda1cc43d955bd818247c2addc1f10d160832adcc947289b18e4a2655b78d561abc5d98103182d29ce53b883b14e556d63a495b3927a22e26eec063024d37566ee88231ba956c639e8a78ab5f00ec131505d8d561abc060806d025d102e0c6905c8813102c30a8408ab5b03041bd830081b700f4255924901b556ae01a8f1eab5301cc0368586ab4f48f43bd55a580763c7aad1c39b24c20b9aacfc05f2b3d56861bf8300ab3f1cacacec35d073649c414846c58d8a1b343bd559b9216217aaccc0b506a60b9aacbc80708fa1a5c0f8937b113222344758989042210fc18d8824ab2b193412092daab27132c2cb8572a9f308e4a7c55918c663c82ac7c7d10781532e022814f29951e8e3d184d70b09563634e851b0b561e04ac5c4bb0ab5562627e871500961312a16c59528594c662f4920d2631561e03681f4ab0b181c30986b3112e086aac1c1c1047208baac0c649013206640f6557f9f6243d41969182aafb0bfc18280bd069d55ee025871509fa130aaa2c335009e03da8afc15b02c215728a5c337120144961e28400a24309541298257224a457c890835b22953c5eaa282bd056e0b0478b5545aa8a0afc1598f24aa8b551478d5155a2020ca47de50eda1da45a48888309230143b68aa830b063a43b28aad0fb062245527dcc76d28c93e5e7cb91111f920c7c8c04f97aaf63ee418e8f96aaf70ca419190faa2bb1e9c2e787c6a1cb011c0554fa3a1ca55ec8ae83291f4555ee18883131f7d43968729103062e3e3aabcc177078955de2f18c50aaeb004c01181a0aae7004400e81a0aae3058424b556f85660adc87a556d804e006407b556b83ba0292ab4c01f00424be2ab3d5672ad24464192910aaad30c7419091aeaacf43dc8c4832b22f5559602495638e3a0a0a9f6c63927d9558643a8952aabf08d4115555d86fa0a920d3c639034d556e069814caab316a435d55578e420a02aaacf7706223dd2aa9c04f04fd55460678430aa9f01e42184bc788fa11ec5e3426f8ec61c741378286aa9b220c44681f6aa97482410853eb911a4faa878d0f1223a0c3c88055499f3a44741939100aa8f1db417f55458572435a844c47b05164222aa1cb8517320e945c954c797ba531c5f55513999a34141d28cf0aa1706b498fc641263d45de8bb950b22f20c24883550b861e0c548795507804606928bbd16122960c848725125a2ee0d541b39124a2ef45dc1a99130a7b71a2c0c29358a74b02fca8680eea7274afc0d24c15982a3e3c1848fae982b0c4c18690f292f33e8c8a5831f21c9240638e8280899301340d2426f802e006497c42158d2a035c109420b8e7a24020fbc20b0cae085203cc42b085e2bec03c842b17ba10ac1378a0103ed09be21589fc83ef109421580cf274a544c65981ad0c8210bc1378a8727b62e1434592eb182a251c4a5807720a624744428647039a05fc4bc8cc1107633443ab81f72a0a540c64684b7198e143408284c884df109421580cf274a544c65982ad026208e4a83950b002600bc6469545196e550c23d830704de429c83a939304c5551611c88332571550e6318c8d196e0bf423d95428ca715d432986b2aa870b6c84b5505aa0a54f641a88372a771fec96555058f365412a83ca0113fa4d7a32ec65d10a1536e02894cb817203c29f0c0bd01e14f764b18748a3db1f1c2c087be93ff014c30049fb80a6015c2fd48498dc6005c37a819f0fce4b020fac2ab0ff61cf4418407d88da))) (q (ReplayFast.packedGroup 6 0x39aa70cc5bd0159363e6c78e19063a0cac73a4e199c0a0c9470e4e1180a21c6c9434e098f4a1e7c37c4a959b8e3ab42f18e96951f2a5423e8a8e9bff0044009812e9bf702f4a434df980be56724aac24b12a922f645e83b09bcb019c0524d3f9a7e571a6eec6e506013756a8087469ba3095418186ef005937061848e0c9b77005c07b4d8f9d4a39ac1908e0c9b17013cab14d81817a0bf26bac717009e0a0a6b6cde11bf60c846f44d67a4ae56ba6b1c7370549353e3e583b09a8f351c6bd8d7f063a35ca6a3cd471c0a0c8c7064d4b857a0c7c6064d47863e0ca47354d3b83f24d5a698c71705a631ce024828297c30b3471e49c790ba22aa315c53518e50a863868d8e821b11dc5f095eb055a1aa4357841f085a271c08683f50c5637fc69f87370e260aa43ac806d05420df4aea82470b96059419e87c28c5b355415d8e0c8c5704341fb862d0ce60f9c0be83f5138e107c23b8be12bd60ab41e38d4b1c0a571c7338dc105621c4c7148737055201b4008825302de381473583071cde10d41508d390f920ec444488a311e625042378e7504123742150c3490f6a0e22086c4771cf6271c21684772bd61aa43578d63021a0d1c1a78dff1a7e417424b87bb02ca091a086cd63138e107c23b8be12bd60ab433986710c5618b4128827704f20f8c1f987d702fa04346aa82b5058238c474e8d390e6e351c1a6410d8ce6358c23b83f30c5a0f8c0be862b0ce21f5c13c827704a209644e3842d083e2f841a895eb055a0f1c35486af1a6234e41a68d470e6e362c150810d1b02091c69d4d47855a0aa4010806d0df21d8c1c44d3985e20bbc1508d6c9a6334c419b8d67056a3902698cd75056a34c46a38d4f2bf234e26bace271aea38b4afc8dba9ac7358c23b95f29adb57841544d679ada208c6b34d63938e107caf582ad0ce218ac332861b068637fc1298d3f0e6e1c44154801100424e243bf87850df247743eb83e5258134fe69f8d630576386269fc2bd1a7d34ee1608d3a9ba30cf46bd49c79bca271c23b8e7a938f379420f847717c257ac1568df9138e38f4af98dd52b7d362e1298be10ce619bc316827707c60d0c0be80c90541271e6fc8de5085a107c5f095eb055a19cc3168d81056e37444e38e111b1638d26e8c42d083e11dc5f095eb055a19cc3168e0d1c62362e128827707c60fcc033817d0552374417782a0938f37e46f2841f17c257ac15689c71bba362c1c1838900ce36de39e82a89b170cd419e8e23104638724e3d5eb1bca37e46c082b7083e11dc5f08351055a0c1c723825505de271caf88d7300ce41741548d8b0dd204d41ce88cd1196235c4318e0907ca36dc739c0392449382671183c70802382402387cb086a00b40b683b0938f2f8417782551bca19cc31686650c3609dc1f183f3066e4b040be8e41138e5722723c42d083e11dc5f095eb055a0f1c339862d068e094413b83e307e605f46e88dbb1aea26047134dd180ce0aa4052873d054204341c44d8188ee0f1c70c8e9d1d620fcc7688dd1066e0d0c6c04df99bca11dcaf582bd2b8257ac23b841f04b20af46fc82af1bca0ab471e881d1c8d37e61568ed51c7a3a726f2c41f08ee57ac15683f51bca39ac76a8e0d1c7a3af26f2c3f5085a107c23b8be12bd639cc6f282ad0d521abc123815b02c205541a3834f1bf257c41be87c49bf338f4aee4de5855a378415782bd1bca38f46fc4db7855a36dc15782bd1b7638f46e84e7387ee18b433983e702fa0fd4216841f0ce211dc5f094852bd60f1c7338dc11cde0ab421a8e731c7a38a42028cd49ce7381401f82ad060e57c473982530e064cac1358d7b1152082472ec8f708dd360672e89811b01375619b87b50709361628180a89b07174c44c889b10ee21442b49584938f3754332866f093e158c6c18ed91b0a3b2c29a8209138d360e24f88231b063b1410485e31395578eaf1826aabab34ec15d8de085431ba4150802cab8f38146a582bf1ce54cae0228067014a0aa4071932aab7f383440e8e22a8831cdc15453898c52186c39b87bb0a121d6275ec2bd1d393ad617794409d27495c1354e638f9605bc1d74e3d8e6e019c1544dab8ebe0b9a5f0c47717c136963e5816f271209aa69fc2c11a7d36861d588bd04d5363e01d826a9ab31cf41524d35a49623e25f0cd351cd636ac6ce841f17c1350e03682a297c357ac33986711d26350c5f0845308aa0bcc1f1905d2baa37fa6a1c35b06aa38c482e8e509a6b36acaf586730ce234d46d28d431b1e0abc6c5841f07c63684229835b17c1350e6d295eb1b5634d433986711cc657c475a841f07c6114c6ac8be106b6350c1608e3c9d6b57acaf8827904ee1abc355812b055a3774aea806302ae03041a687850c52199430d842d07ea0fcc05592c123ba141a731c6af0d5604ac7318e8382aa125a731d5eb1b5634d46d28dff078e0fd41f995f52be61ed41a18e631d06389c71a8dbb130235d2741c35f2c013696af58dab1a6a38a47418d4b056236947024e839b5636546ee95d501820d1c6d2c3f51cf534d61568d351d06365269ac2ad1d6a34d46d287371d73107c1524d35855a0b0469a841f1db93ad61568e8380da107c1514d599ab20b047584e559bfe38a46a582b11c0937fe6ff82af056a34fa6ffcd43057637fa6e5c75d0ef536ae33986711b561154b018dcb1caa) (q (ReplayFast.packedGroup 6 0x1aac28d958d0f46204c34094bd107d13ae265859109d55ae603682a8ad6f4ddc01653278362121c99356b58e361c6495f533f8362121c99a828b267d5ace02681a0ad634d8495d933aad5f09b4176847506915ab604f816aad571d9c49356a98b7e12c42ae56a7a6c610fab52c06300595a8e2e58508ad4317140b5569f85da0d1ab4ec4d924014fde9fb855cad37152c9ff5699808e0682b4bc5c31ab95a5634a80d7042148a6914814aad2717142af567388ea59cab03c1d101f6581ab48c7e32d1f12ec300568d8b8a059ab45c70304d55a261d886c904d528860fc8a20971f03441084b8b971616445c7568780da0492b42c421054d419623a9064ad0754340785219a4321e9c2da86690cd616143178830a7f316449fc53c78a2a4f1c29c568180ba48dcae1567f81d605aa2e4c5c91ab959f605c816aacf71fa433d866b281a12ec38c855aacf306ac969529f8bf64a7c960567783560862b3ac5cb0f8d5046081851528220842492c89512494f2606993c9265559ce1769526ace321d4499565f8a2a597a9bac1b909a91ffe3ff9374acdf0cd4b01566d8e3612fa2d9c4d10b664feab35c5b5270159a691b8864acaf4964b2b84c2accf1dc429256658b2a481ab31c8130d0159868da85351f8d597e2ca8572a83b167c28a941cacbb189441852898c8a4a22b2dc279069159660938382877712841dd56578e360d22b2ac6452a1a58b2b29c71b0e22141aa44c7fd015d48663d385b52912486435d55458d4e5512b28c7fd1061551628a81030b2a551410c860d10ee2262457c95500ba22bab0cc7fb106113ee2d984fa90b3586442c564fa48612b246ec2d9068d221e44388dca663145448e890d0c1a4cc2afac7a72be9593636e8783060a0d2ab25c7830e420d2aa07c6db281d592637086f30fcd591e4b682a8a9731ba437988012971591600880f2a71b018c0924adf81424e32522cadf01062912b21c12b1fbd4fc602b93f0ac831edc418491590a22452b1fc3f32c7b014c142563b80a65812b1cc0b9024958de30d92beac6b05dc1e15633a4b23ac2b18c7cd0fce1b6c400562f85460a94038896cac5b1914944939b1c4d58ae27c926309853cae063830489ab1354795562998b61a02b13c767060558961288255068d588eb11848508fa33cab11cd070916334ab10c26d068d587e136834ea70b13dc9c2561d82ee0f941e0561b82ee114ab0cd2650519585e38e8284ac2b1f3c40a409789aa025c2864a8f8dba1bb43f34a89951e12142458a88ac27018c052484f909e11bab08c1ab2855583e3fe8836ac1b186c340560b8fa255aab04c7190e3618029f6c6a727d9581e03b8168ac0b1c741435603817a03cab00c2f308a957ee3908284abf357e4242848d193157e66838481195557d62dc8588abe71c643f245218f4e1482af5c7ab02361622af0c4cb2a894f761768384a75f03041c5449b89364f72290c97d2a0619ec2908753275d57762c99206abab1d4c3c455c7890234eaae0c77f0df156fe38a915da2ba1efa75ac38b1d6a0e22ad0c77901aa14eaacec61f277d52ae38d94aaab33019c05455858f6a2562ab5c7210fcd558e22784130709557e16d843eaabb498c0f655598022004c09255458a2a040c10c93bd0ae553b63a887552595458687e8bcb22ad10de21b9171233e10e48d74437886e45ac21a9160886f10ec21b9196a97312842ed8634a963038c073802ca6ef19240ca9376a1e343c4a588321061245caa58d18f062a456aa4bcfbd0bc63db2a43c6dd0dca1d620bec1b502f950fe0dc8074a83345f48c385e3207d413682691a90bc646caa03d17d22fe14bc8c14ecb89aa01d273bc0a11d9639da9fdc50f0a121c548ee49cb80c6011405449c98ba61a3443b408f9392272c016408d811a000404753ed83f250629eac1b9012a07b29e6c7fd0fee0f029c8c1c1045d1af62db86bd0c3a18842c393898cfa08a29abc68d292d4d1e15b959ea5a71f7c969532b8d2a4d1a98dc1ad27a94a1e1869598a50b011cab546858d0a4fb25e5c30929712f260d8943e8baf2f244138bca8a3311cca4244cf8d16501a0b8c5d702e1127624e85188937126c26752578e7a557291cc69b2ab148960db955ea42f02f4aa251e7847253ba8dec63d279925f6356897c84cf09241334965807a25922b2c37d0ac940560db90149c4f1914713512d847a53b287dc3ff2961437e121926aa02b08d48f24f398ff61fdc96592b310693cae2ec92168ae3165c265857081871a0406193909db3145491c4ed183fe08a2765c6e90dc239043ac4ec58b8a157275ed1bd239e14d47e74eb18c8a1a6495f4ead894e1de47ea4ea58b7e39ba73dc49f0de61b8432485fb257e066c3f34e418b9639ba4accf171c82256486f82bb1e5539de24f84a10c9e143273ad57d0691288624293fa943745f47ff835722c9286650c85930b3a286a50cca210b2e2862737c49f0942028432785089ccf16e4728c4a30942512a723c5cb0149390678b8f3921f60ac48964e3d8d0a552ca264e35a5d6482498d4e2da96e2b9a0d3c1a70435148e80a83d12019043e08785230b0d38a62d892849c4f1a642fd4e2388ea0bb413c83469c3b18f48f34d9581821db4ad04d939b26392c73b83711b29370670e8dc11ca20c747014dc18616370270ece6b1c0a0c44725462d8c5a) (ReplayFast.packedGroup 6 0x2e9c5d685930fbe4692341c83b1761195e41d8c088b93045411f80a12cfe193c37180170052477421685c9034a07b22e4c0a10c9e18c4b5141158b9208fc99c80fb15be032c2e580a1022a10bcb3f842d084e271c37a86f104a21bac3718257141219444eb89cf03e206c434582190cae22640bf888d0d06116c10849c7884e10b437a86f104a61bac3718257202a06dc8f381191412194450989dd1446289c4f883a50b260a2c89945c9847e04542e48a32822b390408a48e7938e099a471c23f092d195e0f893a32b75045632780a1047e4ddcbc394b127aa066c07380e3077610bcbc2967f022a526c99c44fb99d233fc7aa8cc6822b08fc213842f27aa066c0bf80cb0bb20284327912b1e5204546ac806d2c5e0a9427d86650d521cdca0792bf1a7e1294473411583724f540cd817f019602843278ecb01f6054c08a85091aba129447388e31caa5c1c32b48e399c233c4674859320f242ac15d8f0e8caf06c432b88e291cf309c6238c4d16a63154349859308d64f1c26748e399522dd464681f108d64e8c26746578362121c99388e311ce246444f82210cae07c45d38baf2bba2e8a895c6af022258bca1f4f29847e06e4213842f0bb2028432791f717d62fe45e8828b1e524376b1782a50e6e34fa794cecb02a604546ae8bfd180a164c79490dd057644aabc3c23f15bd5e164f082850e2e1432bc1c0c106095e06ab08148aeff07fc9df91fd0c663654118559b8e02139c046959b0955483e0db8a01046a08ac33f866d202a27f49078b850fd21194bbf96df106a24241058cb308f601e4613828b226e451c23c881b0f064512bbfc1b7046a08ac33f932d19195df6024977b8e2e0a12bbcc0532c995dde23c8496aeeb030417e57718bbe17640d2520f884e32cc4fe8a01036e08d4aae977317be5dc49075773836e08d41175771a02a32dc00e8235023e01b464680792112309aaaec64903325572907c649046a4054907802d03f606540be92c10fa20efabb7c38f224d5db63d58388a7d71a4c06993eb28fd58f61ff963caed71c044aa976989562414458576783ca0292bb2c13f1e155c560098128aaff55fcb8a54438186510a9d7c2ff275e0c0a0fac1f52b0e06fc11857638ede0c0abb0c6492a5b1a74a9685fcaebf006c153575d8072082406c575b87ea57eabacc3332eaf0fb413f5755857a5692ba9c5352ea302cc06e574f80be0d74148574d84122d6aabfd74d2afe0c7418f8fcaaaff5d347dd83292afd5d36195832d06423ec2b8ad74d2e2a3e34197957eae2b0c94b8a574da1fa3e641919112ae97420480685e320ed5d264b6941eae8f1fd420857458ede0bfaba1c18524154d0e351868728094cbe28a8595020a15d49a1932eae8305d40cf47ed8bb217743f656f98b465be2b9fc9610ffa0c143b788308d7b046435e823b0cd219b42c3973d8c6208a2b9dc7c32e371c443ac45ad8f5616b2b79c59b2e36181c4a396f2ae731c4ca078758ae6f005400883c10dce0aa2b9ac0310dfa14d4b99c4e709555cc605b82e2ae5f0cdcb0247718ee20c02b96c18729595cae07a92f0adef061c90556f3843e087430596f6a7cb247491393e48c0f2274b7989230c0e15da35ec23b0d79529631c94a4a7e71fe49f953578c764d5a4e5c14f13954f5632793d49e571dc47954d3984a634e298cc69126314e962ec93a4909300a4424557982ee55e2acbc46d2b2d54fe2cc953e932f16444cb551b8376546ab94c1ad2641484e2cc9212a84b18eca1253d98ffa4f629e8c63d27a124462c88910ae4f091424b5725a65a1ea4057880d0f861e0497c53dfa7be20dab91c7c50a921efa3b9c51d0ee55c863ef8d00ae3f040c0808ca4ae3b040c80055b98b3656e4b8dc59b0c255c663c087c6ae2f0d34b0b8346ae2b0c9c7c84a7194e2020461d571380a60a1ab47cc8f2d1e0a1a7fbcf65027e3fdab88c5df0bba0f02b7ec83b1a4d58861769620a71f008401384a1024a161a309c91d244e040c10f821d0c264e3a657c103195d3d6eb7e8f5aae1b1d4cb86570f809e59bab86c74f0df15c2e3bc853aa8bb176ca2e57098ffa17f425d86212d924b2ab83c7f109a95c168e7916f061e461a2d6c11b0b5a146c2c457038a3616ac2b054618eae141a3cec51b28c11aae2ec86ab0a3616ac3d1879ca62f1aac98b5701897a17eab7fc6ab0a3616ac3d191f90f021df497654638a36518ab7ec29f07155bee482895ea7cb040c9f286130aed50de0fc94368b4f146c2d39408adf302040a556638d561e8c976479dab1a598a259c5ab0a361e8c35584d10f3a4bb43c084b323f14bb637c881325d95bde32b86b2adeb14549f4c10327d15bce44e92271246251c329544b8a3616aca255437820250dab78c51b12f95bbe2dc944aaddb057c3e3531183124c42b5ec4d12d795bae3a7850aadd31e2c1c3537b890e07c49bd52c5a58a4acab73c1870bd15b9600b8029033d5b8e2309694adc34b04300864724b15b7e79c8f20adbb1c6c8ee52b182fe4ac2b6dc0350e1209a2b6cc1772daf014c0d256d581d64f5ab69c32d215d5b4639184c4ad9f23fc45c539b8bf64e6c96056cd80a609fa4bac93f12e95b2e41f8452ad93095c129841cad8f0ecc83256c58842082ab61c2b52bbd5b0656a810715b95afe12b8255089d59fe2df967ead7b046c3d5897aad77))))) (q (q (q (ReplayFast.packedGroup 6 0x76ac0bc14f2815076e18380492ead019603281db014960560539813803603ba6a7c16f1a9d604619083152121603e1838721286a6036bfb97f4b0171cacad958098096509ac03d80720da0ca484a5807862e0c4c8394b1b8a6a178c58d5805b00a034406a8ba2b00b2a7c06b8a5ab0032a3c3c457fbaff63ddc1848f74aff70c7c186906ca1635ff4bfd830721223de418b8313214a41bc8588057300142c61838317214a0c4c837871d24ce404c3c4980521661d8c858875b2152178cc038aa501aa346ac03d0b321520c4c8378317214a0c1c38e9267202600e405a85ff0c4260041f680491e121c2c38e92672026240423c82ad08664794c0382eb117e48dc92395df0886421427382c72159601e009801106a20dc40928fdeb00b0fec5475803adf61d2ac00c3ed2c095ffe1fd87e6affb0c1c07a57fb860e5fdc07a97f4aff30fec64757f7afee0c9c18d9090afef427c18690aeafeb3de47c2830f1eed16be32585af28d25022bf9c70f095a50a6a148266afd75fac9ab49ff80ae27fabf8d2730cfe24229c8c117272118163028634813f027c0b14577899616642bb57ef8a2a5682501c83b14055f5e1c897d68bcf061c2f357ed8906557abf5c929123a4fe2bf4c24524d55f9e08b935f2a1a498c0b157e583fe1a02b73c6912dcd4d4e0c2935303ed4f7e3d89041a0824f7a98cc1870c7a4c62a16c0d30d7a21bca1657e3808a029cbf0c01b01e10836348818704195f7e11e926aaf6307fcbd857dd8f2220b2b32c69501a65992768c1b704663b42a08c1f101a61654a0857dba86e357ca3f407d81a201f2becc3271e955f5e068814ca6c7045ca7851ef835647ba955d3632f3d16fe955888e896b19f433685bf096a03a42ae57d589061e44404882cafa7152ca6d563d8e4258f2b99c7012e655f460ff880f08a950fe397876106d650fa4b4d26524a248ac3668968ab670a44ad987469dd300dc77457cf8d3a12c42ad57cd8b3a513232ecaab10762a9a2bcc89d1246226c35384cb020e19742bc57cb80da0dec15140f998b61d9c07c8302af9304cc0e55721ae4232dabe3c01f004a04a2be2c5dd07855f0e3ef8d1aaf832f74bdfc7df18015ef67bc81331e11000e21d800281b714d406d57b9af7241baaf1c32d0e12578abddc31b21c55ee684883131ef15ede1298255070d15ee3b4857b0a495ed64b097452a8e20c25e5d7b529762f2c8a657b5a1ea444c18790e6ab070464ac151ef80fe18f48f78d3aac0300b441f9600a8d71ab43fe86350cee3c829adc4cb0b32040ca3553418d224d02954c23326b508de11b97949b430b2ca20400b83d2076431a4003a55222fc174800300163682954d23b11ae4aa2bd9c0352bae490478f479586be1e52bd8c23d04595ebe02381a4af5b11b4b4a57ab88da5ea63bc8fca91bb07cc232947f087e032c46e56199ab2586415257a7a8fe10fc06582d906995e9624095c726c6557abd1c8eb2f3d5e869c3866b2255557e0f984612abd5e7e40384632abd5e76403846503e610f29f7d3ef0d655e6e3c086f8a52b1a64931962c96274a544b448bd8d8e1b4c45e826a952f582430092c10aae191c9eb4a7186f61cdc53c4a45948a29c4042807f152d29165228b12af331c5426257978a5e138c25544bf89ee12fabcac64d0d85593e384803f2c9e576abc9c62108325e32bc8c3cf07a64202b44c8bf2476235cb44528f8a0a4a3abc7c7850abd5e3645d82a900e218d2bc5c6dd0dbe0c0c40087a90711593e45585e32c9d576e1ed8940a33748f4135510989fa4bd2825d5db04d140ae00d801301510f5e19b8d3087ab42941579086879340ac1ea919b07ae0f24825502ba056442488b83d3220544261e583d9221140ae815902d079a40ca8cdc3d5208e0f4482c43d587b60f541e7919aaf1304dc7bc57878036004c0525785a2fa44341579138ae0f5c1c01f8043209d5c1e816804122195bf63e687d308015bd620d8be0ad4707ac28280acacff1f2c1d755dd8e1a0f6c01f826891cf00dc4738088ab7702dc94e810910da230aa4ec01b00260a9c1778282a87f0a4400382e6a7ab536ca658508a79f19fc11853c7820e06c410f41b9847e06e499952f58e2a1d621ddc64325e9025632783bb005a025428453a38d0e16849bc533992524d5a8eec0fb2be9469603194fea26707ec114512b84864bf2495c189125646f235ec91d244e07c4b7a45b78b6e1af20c7c16f031d2a16548949d15093ca6269850c9cef009c00c80f28dd71c4c3f345c9803a008c0944115847e53dc08a45b380261baa08ac42d037208fc08a94df1999045611f842f0b9239dcbc380e726be08fca6f81b9014259fc68e823f29be5e1c07381150b9210bc73b8f2902fe0284b3f81b90196193c2d98c051a4a34146948baf03f214542e9868d08ba084c9f6888a9e53028432793d503da06d4a58462982ea08120dcc115019e172411f8e770c5206d40dc94b115bd3b2e3ef93ce8c5308fc31480e715bd271e45d82a90e6e1432375c0c12e2d18a611f842d014259fc32781ed022a16cc0bf84270d62069400e80230bbe05d40bb88e308e61a7c96a85cb15be4ce49fd8345025e18bc31487c3015e030c40186eb2572271c6778d2d180234046aec1b10819271e2e987df294a5bf432b883b125207c49a18d1e8dd71fa45c28ba32a86) (q (ReplayFast.packedGroup 6 0x398e1528d590e7e20da636c92b18ca126c6068e6308e231b2915c92b18ca110c24d8c0d211231ba914c443092d42c644f93e6a153548ca29849707de11e284ec22f045a18cc33f8f20a12711ec8985085804e00ac102945ca10716c4a044f7783e24d7279cd35103e611744778893268131f638987e518eb1b9c3ac4b618886407c5b1869712563194221849b181a31e49358c8127c631d431d84a716c25e5457581ad010a061c79885e696c317342da8a7d18fa034c041891088872d8c2218aeb16c224ac24d8c0d085a08d46328c6d98c62f147aa81f118de4efca2987f1267e31725b0c44328b6090c575444388861ac45b0945a98c316849b84b618886071c24d892b15ce12546068c650d12318453e823916c22d8a630c1ad26e252a42d0859b18ea31e4b788c7c96c3126c4958c65181a2f140f88b6118ba0a2c243933f0fe24efc41b8c6f1ab2119489b4b6193d2279ca299523256231ba221c4431906126c49581c715ce303489682452702163c63294a714fa2d8c5e2807f03e231841c98c5d16c2170463e942d18f1318653e93810b1e59ac63e8103245250aa221cc85038e2b9ca2d823d27022f14a2d892b035631945b19423113622142214ae980fe4d6253dc1a923cd24ae24d841f084e29ec5748c5d15d6318c6068b6118c231f45e281ab125629f412285cd0d862d8c31b94e6925701fc4958c81270217045b18c790d2e11aca084b618f5616d4a3687c30b5e4e04a43871115ce407c3c44ae9884e2bac53d841f093630345748b6118c629f463e807f2cd624ac6404b6194f6107c1228b6124d6318c6408bc50fbe4c4c5b14ae994f6107c24d8c0d15d2091493594df16c2318c6408c75178a06248de863d010a06ac7984b6196c211e4b934ae994f6126c5748c0c98c308f45b0977695d3159c1a88a7d072604145748961190a2d840958bc5091a3fd25b0c23d1eb12ba620f8c6306a231bc22f8b61190a120c20f8c6318de117c5748bc5047a11e485f4ae9842e04ac5744b6186a244b40958bc509022ba67f184951ff929ee213841f09363034a2d89612c1e1e2c79c8a7b15d629f4a4487a718ba194c63e4a7b98c22ba46368a7b08be01fc5b08697030a515a79ccc830ffa3c8433f894d12c2109c20f8aeb18c62f146378641035607e49908b62929b08e493946538c8201fc1c9859b020a052c4378873123a25343294f078d225bda2bcc6952821126e0678b630d2e15e4935938100f208f412285c10b6a11ac5e28a7d093631e22bcc5791905398e4078f068af3516c4f389e9085e10945758c651cc647f4a2993bf101e1e2c3d38c5d0c3e18bc3f88f3918fa1d542bc8bc51e0f20cc0ff977f092a11522bcc1ad0c82121c08393c70c0e15e42c78c752ca61f1a731c42f15d6109463281ad00f231bc98f8b62984707c4a564c21831252fc8de46098c124c1a36cc5c72701196e34386b28a5b1e44997449ba82231f2221c5cd0b8e29f41dd8c748753152c9c242dd80a24a02149c71527ad076e02797f907f20a4a0a4c14903b60c6c187831930220c1c852906f1ef20fb4a1a8723215105260ed831b061e60441838443029241bc1f68f79303e42b20b8c24d016e016c41e41498886076c18d830f30220c1c0a484e720de0fb40b88b7f04fe0124770429381ea03bc2a78023034a067c0c1c649257d052622181db06360c3cc08814920de10a47bc414983b660440a48037061e41bc0b8c2cf1e1105260ed830f3022052439581828293076c187981102e205240c1d06f058642120b8c2ad02e21c1c0ed922b0306257c4b1890510ba12ac29382ad03b60c3cc08906f210a42c416281312bda3c220c1c2ad184105c638395b482930ab40a4829303b60c6c18798111e120c1c8378f791fbe0124c0b4149855a1c1c0ed831b0ebe0c3c12682dd06d20dac0a48f090e92257c48284ab0a4e14bc8588f7902ba42aa0a4c70709320174610895d12be258c93286d9107a241442e95d70baa5e5cb9984ad011602240d683a90fe614b431e8183029221bc439891d02e215d432d849b0c2d308638387488887076c187831921490a4e39584e70e0e56d44aa41dbb046609484c870703b660448368775060e0fb4c078293059e0b4478397f7213a6064bfa844330390a4e85083ed0e0e137413f8b7f0502004400a805300923ddc36d86df0e2e40447838535213a178c020890324ca222414990a118420ae484182a90806104c7319092984330842fc8c228887257c808804f304101060208442b04b60448368057060e1c8c14383ed304742441929094b0432414c11575780a60fcc13f429387a6424c1e084030826420c02e872b05720a4ab68c69d13fd076ec08906d0eea0c1cbfb90912fea0c9402790952eae0c1cc08906d0eea5fdcbfa804f21220c9484a97f921421c140ed8f072da2499c1fc87170e46427484c9821304700dc27384ad2e66178429381a500460992b68c307302241b43ba97f72fea013c8488325212a076c78390113032426492c96d10aaa0fb4b475819860e604483687752fee5fd40279091064a4254bfc90a10e0a6064c10d24312c66072c0fc7172869607615682c305a2420c84e872b3037139c3a4581980660c1cc08906d0eea5fdcbfa804f21220c9484a97f921421c1422184e705a242720edd81120da42441929095059e) (ReplayFast.packedGroup 6 0x35be4d3856d135e28d4514859b020606ac4e881f1274e4baa2b6c56b142a28a46b7856d13b2269c4e88a350c0e1e2c7a8d1fd0bc9181e34581f10b36040c30393e5226115b65148d6f13b200840138127048660444e889a70032009c2b68a249adf15ac80a8a14943b0f0422c4985885a28022f2c83b147515b607894ac8ad72744232869703e628a42b5856d135e17944d397e9146a20ec51d8a1d13b2261451289c50196084444592272b8e4f9c4f994891415261632085930cb626144a389f3244e52249f38a0a8bcb179451a926b1ea208f44ec45e58d2e127c25186410b3654fc9bc93eb13d225245128785111a1a74c1185628adb15ac4e8846503e6201c5148019004e0084bbe98291cf628d4512866b107628ec99689f30ada269c07881292656034c0828d6f2686222a2b6d77d146a408c34b8e41143a287c4ec863f0ad915ae4e884650d2e07cc40384331452006437786f30056128437486e1004228c43f285e5146a18e441d8a3b0ad6408c2b689d9036e08d4a75946b09360f1450582ab13e611ec217842d13be0a14328828b21b5408e2cd8597134e19967208a1e8adb1acc4a3922727ce109c505456b907628ec51885d313a21a5c3518019005626bc0d0818720363874445888d1036489c486894925d6163c2cd85970ada15ac4d38a1f0cca59dc4ec4665893e128411c94eb2042408c3da85068bcb174c34b81f3100e1a8c2f289af030e52e44ec823d203e4f8c5129339143d179689582430c9a1a6c33293e32f2a28944ec8a1f0b1e14542f254b98ba61a5c0f988070d46061c9b0888b244e2434ba48515134e2894991c24529a93d4624f926b2efa389c12289af02fe269c7a89360a0371a2c9914f519116489cba44f0d8d2655124e2c49f0946271250ec239093e1bcc37094e529d64afc17285fa938b1a7476249a388ee54724cec1b7045d1996336866529ca49cca5c408f80320084053849f0056009c93581a113462714047899d094e020478649a393462a947a88a1c9347127c0c3901b1ece129c06989a2b057033c3ac515385160e3c88f50eba2ce454c18e90eab04f127c00c84a10042192ca3085c7304d53be11981b729dd52e60db94b8a7931a549e4578f8b8a03acbc758298d3a39eac13c0a50a1160962de87852f9d608e065947eb043389c87d8eb0a8c3127c250864b0b8e5182c0fc49f0032128c013869b25d247ec2e0864527ee156c3c280eeb03b24240e093ceaa970e04094553f83e61a2c97580d108c2552a9add35b105254faba4c1f92c2150864a3865aa723185441650e984724e427c9d74921ee43a41868f92a7eb4fd4a1054ad820652b2c0cc5bf26c1605e2c885e4aa8b06acaa245e58d26174c253863b27da245c494853710361792c08c69b25f9196e2c9865aa57b07c495e933ab01f19242fd57f5892a3d62bc0ce2707ee3ac2bbec6991cf5587e23b961e9e030b4cbbe4e6f8c761f7c7804a198b1e39bc50c46718cee19c431a57778c8206acb038218813b02740b55749ae920c7c189914eae933ecc1848fa6ae8f1d9cad65733af021aca5c7c461171d5be621d909eaac35584b7c479988ee110a3cbc7970d9a1e62b96c08526b138d63458e3485d710ec175572b81ae034455055c182be03d2951c7832b810bae24792a305d55c6638c86f8ae2b014c1fc827eadef1bfc27380408fd71c843f55645859e5d6a798c75f250d066e0cd95189e2b1a8c28a890d2b21304e31d8f3126ad2dc609a8ee095df2dac5b684a716e1243e0d280112e2915ce05c964529fd13ae26584a70a2a13ac487857295ab2bbc56a808118252bbe03f808315dd3c4e789881b1e292bc66498af1195559c641d8cacacd71e143e14af195e2322c9818b72abaf3c7415a90d8a6ff08e4357811726c653e48f3937f0cf207f431086332f1a1b9439e830307114dfe11c811726c653e41c1838b03fa4dfa931c25504a6045c1c1525fa4be498c05254638246518aadac67d0ab550b62ca942cab23245c29d555ba48256aa963c04d258e0682a73c5b50d85533677593ab1fa550463fa8489132d4ce628a890d2671197e32f8850a5cb190c97253b18206166426581ab27620eea9e9c6930a2a165435e80d32822245c9e954bf8d3644aaa56c0d31ebd51764fd8c8ea8b71a44991401f803e009409397b6a8af564462fcc5f2e9150ae0c3808126ae59c4aad540982625caa9ecc0d32fb54f4e40f853aa78f07c470e53c383e2133c6af821a95d706c457552298d1e48a295dc3fb2aad072e95d81caa68306b44c3532f808e4f0a990c4852e8548f691e8266a60f1a2c0f893f526694c1601b9732a563583c3d093d8a5031d4cb8c4c218fbe3082915c5c50f1148a631d85e8a26308644a3860b0d6542a624089e6a127121c4f34c83a24e3fcc1b4914c9223129c4884c818516424a02ac0550981087ea9f821e98df122c4f34c6d83e218f4b964c6585125d1a62ec64126351aae34e86aa96c34b541de913095d70e940fc845f260d279e34b846b2e85256e4ad929c8887110c5b08c8292574c9ca668bc888872d84a2d89e9088506e62e581b889374cb4057867f27a510269828408888724ac3448c6513ce110c5b1849b265a514c85480af0cfe31bc64084970c66119423c822b085a2f14575847d2ded126e5b1892b093631749148c6d2456))) (q (ReplayFast.packedGroup 6 0x3182ab6c0432fe5027e11f809e8bcf18f42f352958c8a4a52a8fc7fd2f6954563839796a9ab0c7cbaa54b982065bca9dec70f2779403e187900e9a9f0f4c6a74ee980ee3ba2a57c1532fa552b631e96e68e170b54b5140418e160102375c7cd0dd54e3e251938ea8cf0124b22546186765aaa6c5c3431b15515606396668ee3031c3b84e519ca2023a733ce67011d50861bd8a790dca56b2a0ec49f2e113d6ebdb8f5a9d6b5edc75a400f8932003a998c6a32661504e34e968ea7f31a4cb8553f581d6547a9c7d38f011d4fce34e96a8a7cb1a64b2a53bd808612ba9d3c1e505ad4e5e6af932aa6731a2c9fa532783f250dc96dc48125554aa60f8807ca3bf06dcac0935ea2632bf40c38b86a1ff20449f950e1aafe42d286dd03906263db285ac34f0885426e02280bd02ba03ba846c2d12eb5422e387941304cd41060288e110aae5454a135023870256c280ec7091e3d403e1ab80b71b553fb601d8533026e03727cdc321064e3dd27a8c69d2e013b4618f84429d4b1abc3408627045539063b392a49adf40a47b49031064e110a611c2550026009c060851096870a0413f86dd00260c0a116d77505fa07f41164a298e1256aa50cd02121760f3c83e49e98b2a5fba4e4c9c9143227a42214a19a1ae43fc1bb8fe893d30c9c7c4835f1f35272687e90e106ba3fb24cccb8310762e1a4c2c37f2b790a3e1cc9271051d248e5a1828b16f1227608c94f090af1ec409190408cab4b541de90b68c1311741d2847d03f206c4ba18c230caa1822332c351054a320232fcf6f1eda0c747b44651a44a19b489543ffa57e0ffc2fd45e5ac92067c30045c3893e0064015819f2c9217fa172c49f1d62389c37986e105c916ee34d930b303d14e6325849f0032128401093e328c2171c284824504860292103d3f9123e246434a85150d46129cbf589c9040e14e22bac24529bd08760f8821c8adb122c3fa8999284515ae31f93f9123a508229dc95310ea051a210c47310ad023e047853b13b208e4210808f093e5e3c2b58a150a76276404784210ada15d4a6a8a348aeb4d8c01386ef060227a401086e91eb20aac4f981ff0d5e05242ba909f211a0d4c85745758bb644c44f2456d811e15ac50a853b13b24d8c01386ef060200843748f590556282c4f9842113a2128c514849f003200ac2e289c50aba28c434d8a350ada165c8118a1f135e068485a818713be0a2c807456da116426c1a990aa8a77274429d856d135e06ac210808f093e0064251802b03e215d451a85c325b61a6cb4b85bb0c6e157451881a1143e032c0c38f23041a407444784e328cd15d62b689af03e214ec047868b0aea222c447888d244e22144a493790b1e5dda2bac53b0ada15ac50a89af03e2260c5008471092d14ee2b689af0ad6285451489d103e215d440785e51306280429d889b11ca4efc4b0842b0fe2282c4ef932d264e27ca29dc80f0a75179644592270a7714ec99689f28aeb023c2f28245146915b604784212b2a28d47528a1f0c7e27440f8982914624d744c24421811e15ac50a8421255227643328575145210842b68a250ad62854a298a35147618fc26586a30cb6251c4a59227084e282c0d887f50cbe477a2bac421011e090612086508adb1084512808f0ad628545148575146a390450f85910ada4aa44ec456d811e0904514856b142a27cc2b680270042085c09785cd1fc919462e697948aeb27442b58a15084240544ec81f1145215ac50a808f144a10844f9901513b228642b68515047e109c4f986e90042282c1559335277a15d22b6c0fb020e3b444ec44219452289428a808f0ad628543748021135e15b451a859313a24bac4a39227123a194421089f30a7627647ac8a0b055615d407d94f08aeb127cac98a1f0b9642d4845828b13bd14ee0d581f128a91086512859313a24bac4a588851292246444686870a2a4d8c4ec81f1113a28042108575141510864e88a2500321b8421096c7050627a4ab680d72d2a14ec1958f74913b190444e4651935e2894514856b142a023c2b68a350b262744975894b110a190437786f30dd21b8411c89d90aea282c20f8651113b061499d4575944a164c9758947244e06ac0f88219020e27cca119453147515b64e88a25048a17349f1926b143e16444d7849f003200ac51881a1030e4e5a047c56d135e15d400c802700422274093823d303e609c51280f1011d2276514856b142a269c2ba8d6f0ada26bc4e897b113b206ac0f88219113a248c4d3981f304e2894a0e8a1e9adf03ec08197b113b115d64d3856d135e28d4514859b0d124de44a588850ad628546b789d90aea03ec98e8a0b26e2277c08289f313a2317450084711ea2032c06893389ea315b42ba80fb0ad628546b789d91452269c08289f3135e28d42cd868926f2252c442931d1416274462e8a0108e24dc44ef8949123200640138f51144a436c07787852d5d436e86d9339ac4227a286dc9a7003200842368fb11f8e04e4a578ee49ea3269c00c80270a4e145429d80f12b421dd4b0f89e88aeb35bc4ec856d145215ac50a80270042436c09489af146a269c2cd8f510f160dfc4e892eb128e252448e888d0aea19844c18a01107628ec23897d0a263203c2f250db8ad628546b789d9263a282c51a89d10ada26bc51489a70b364bac4a5888518ba1a2c9b8807913bd) (q (ReplayFast.packedGroup 6 0xb046f383411aee397c09f89630c56395a4b1c53527d521fe0c88e0105660fb46a28e490cea176433387172c9e0b4443f8e6516fe4b8c4f0963f002235dc1a08e570ac636f472f85350bc6310c65f82b507a6389472684131b4121ae0c88e0105660fb46a28e490cea176433389630e2e593c168887f1cca2dfc97189e12c7e00bc6bb83070682395c2b18dbd027e397c29a85e3163649f465f890b030a21ac0704963832238041598d451c92396c1608de71aee143418383411cbe1bf47278e5709ce5cd429a924312de258c36287489c9f064470086750bb2199c315d3f124aa16f42b0450d9cb6379c0c88e0105660fb46a286230c324dcc72b850d09ce18ac3f6963b1cca393c6de462b9cae35dc72486750cce397c2b183270c55393e6a281911c020acc1f693731cae139c72482c10bb2178c0678c3a9bcf39246a282c10322380415983ed009e0cfcb4d8b7f2d560a1cbfc9373058636f437d8e651cae3894b7b872b2df61d226c8c46d0885213e427895685670acc72781911c020fd440e8e6498671764067487d82aa584a159c6770cf2115472785dd0bbe0f0c7268e53086a36441598d45032238040278e490bb221fc72d887d05825a6c0678c329b23177c0c88e010bb25b5c6bb8e4f0bba177c1e18e4d1ca610d46de820907962dea43fc2d12ef521f62ec86230c321434287854b27e10ace0c88e0109fe397c72781911c02519c4118e6483bb17642ef96d6832306440ee8dbc8323379c73081e510fa36440c88e65007e21fc72d970904b2392415982bd008a056cbb588a324ca396471282c91bc93966395974e90fb0644732803f10fe396c730970904b221f46f381e51c920af4bb588ad127a0acc02296a3278a094c26e81931c4921f60a782b3868e1fb41a541919cc2064415981551bcd131602596dc85670644b848307007e21fc72d870307b609ac45592431cc20acc72b804109c239640b08de685673984b8486790cea176c2ef804b05663894129806729624e720c8d709060e00fc43f8e5b0e060f6c13581911cae21f471282b390fe396c39582b31cc2012c456893d11464994b8482590bb23924ba78d912492131426e8192a4931b8c38d960c90fb398402582c900ce5c2c05241938e060accbc94191ae120c1c01f887f1cb61c0c1ed826b1156490c454887d1146499473082590bba17642ef85e324fa010455284dd03260ab41648e491c4a1cacba78d9124924f140228d7701a60644004816f26fa393420183c107c20d1a924ce61059221fc12c93a71bcd064e29385d903262a9243fce612e120c1c2ec82d52b12395c021870f249207746de954b2c9e39942f18aa507b609ac455924310fe49f4020852709ba064e056902b038e064c069948d1aed593e1f8972483bb398402381dcaa97492473082d52a963964281970b0159552e924954b1cc21764ac48e572e1209642ee8e49068e593c6c8813d154a178cbbe564f9cc2011492482d52e16584a924ce612c9e1764ac48e571bce0964b848e612d3236f46bb813100860c1c0b081551cb20d2c1a38d910a621fb40598e6501ba492493e56998bb2177c0f09698ac9f5aa4730554b9cc21c44aa596a92e1209641a5554b8e2639943888e5f1cc21764ac48e570e1e010c16a9709060e552c28180ad205607846de95db0bc622ac9218965095e35dc293948caa971c443718e612e120964aa58d912c1b5a8c1a5554b9cc21764ac48e570e221c4c72f8e592a96399416a9709060e04dc6bb8de703ca58340568dbd09ba593aaa5ce651cbe39842ec8aa50bc636f4baa88231c9d39867248d451cc239640a2803505765dac45288cb2e120c1c1d04e619a8a3984bb897769cc35c2412c954b06961edc730554b9a8a552cbbbce5b0f7239866a297771cc1552e15d80352ed622ac42e96e71b2222b449e87032a955e4e3958748aee35c2412c969b2ee20d2aaa5c7490e561ca4712954b1cc15df63f28e64aeef00d415d976b114a232cb84830724f6394ab61c35f2d855dc62ec84dd09ce395c2a4966caed75c241838f1f04c61c3438183c71cca5c9472d54318e6250c2b4dc5d92d3531de2f1853518ed5d562ec85df07de5ebaba1c4331a9d564e27395928fdb0fc43f657258bba176495a570b83ca379ab84ce492e1212546f357099c9e0c7422154318bba176c3889430ae030d1c57356f3868e110ab4dc4dd09ce13a472b969b1cb15b9e02d813901115b1e1a58442ad570134bb856a982b6379a0eec1dd1bcd5a9602f837305195a8e02285db0bbe02e4b5241dd8bb2177c0ee81a0ac1b17642ef96b28b4b1864b064451895611442d256978d3a1582b47c30b1f953e667cc968f1f420c647d8568f865e0c6c8a64f999f76455c18b91829f173e2c18f8327061a43ba7c5cf8b1f320c247d54f8b861e0c847c55677863e0c9c70d5667a4b258f495f47ed8e321fb2b2ac5331d850496010802702494c0631d9300912f225ca1b56498b3e1674553564581820492b10c7df1759525e133901d2371131e3fc84c69f6b525c7da55e3aff65ee2a17c1ff285d56f624b8427048d56ee27384acaa9702e40a9858100da552aad8c6332f2556861b895baab3700ecaf155959ca25c92ac9c0372ed54fae01b959a8b6702e42d9508b8b424faa630c043211530c60188c3093d31a4c4f446878d0e) (ReplayFast.packedGroup 6 0x10145c443b186b6082401c83231816219c92588f7119e11bc9498435056e3a221d6ce7d1d56371474d8e911b360eb471743af8eda09542ee85db0e7a0df437c82792a8d0eb60b783ab880a0adc72c924d2cfd0e5e2ee85db0e621c5c37c42e99b0e0a846e742e39d2237247398d9e854304d49a342959ba614d46e6424d863e0c8c7054181ad1609ac3868ed280c300ec01c8db4801300241f0806082e31c0c37f8e2081b314c4b2a406180120c34065844305b20f8c1a3400980120f1c6e1806101b239f44c08e8081b300e418680b505b2032c1f6824d1156492c0b880d9028606047434171861a00e405a824d1156492c2ec86230c3205c414a8e870286037429385331d165b74b368017009650c4287429585b20c341f680cb030105c618683ed1c0e00e41e38e850e1e09ac45188ab248621740b883f11d1d06063db96c682e312646f580390bb2178c93e80d30a622a94743816102b235346cb82bb02e206046184061852a0fb414a806100120c3405a82a11d1a370c73e8e2b0a1a00e410488bf118648dc92596c32eba302c6a68deb0262365c031887e85430f8c14ac06100120c3416c80cb078e0a541f096f2852b0c3405a8e8d1c56381c28682af1acd018614a806100120c3405a83c700720a841f183e707c23a9c7058eab0a1a1c3474942c587d60fa475542a1861a02d47468e7d0a1a22fc91d824d878e0fb41f88e07049a3a3a14ac009061a02d41e38dc31bae14341f183e7117e36d46ec923b05410936386826a80c3002418680b5052a1cdc0308dc31bae373c1ac850d24a223241cc82bd07c636d2030c3c7130209342198060849b082401c845b061a02d416c83c70cf219dc237824d23c623d447988f908ae0ecc1a8835906ae48ec928924b1b520ba4bae8d430d8e04fc1358d69058a387a14ac67908b6002416c83c70cee0a54171843308ae0ecc8f1835106b20d5c155806d1b510b8e1e3898100c30184740429588b60a5416c86790cee115214ac0091b8601862ee85df08260f12004c061087219e422d867705b20e8c22b824d0756361c09a830d016a00246dc8295072e0b8a1d5c061087219e422d867705b20e8c22b824d061a02d40048db9052a0b8c6d89251119201b418682d9019617641ce8131027e34dc43f81e52e010b9e1c083b0852b0d441ac83571bae0ec46c3424d88b60c3405a82d901960f1c1048b59068e09b45a391e307265d74064cd3508dd00260308439078e0d4c8f183c7061a018421c80b506a60b8c45f88d7246e00242028dc880130eac1d680090d9e0a52030c06108763724064803b061a02d412683c702de0b9c28688bf118648ec46b826304d60ab415e82af0d921b2c38683af109a100c02c884b07e21b5a425ce2f28823a6a36bced31b423912173c0c900c210ec1738eb708761b5c425825905b2032c444834710d522261f88ebb00760c3405a83c72b5e22b449e88a324a205bc1268e331e624a1c36a86cd107a01746cf8df11d66355c0f288d91d5e0b54a18801710f9212e1578e328daf00ec18683c70dae0af41578e3b1c5e593c722870d04d6228c928900f0f6a38fa36bc357061a0f1caf295ae85cf05bc064803b00c210ec18680b5078e094c75b8e9107e23aec386826b114622949288889119659fc20186d706ae403c1738eb328623abc15e8135061a0b841cd48458bba176ca1947f3858a57f236bcd9f04163ada369c7610a1a1ca4462861791fe1e4a266c6772cb90326030843b0192383a139c2b71c2d0326030843b019106ce13c844280c30c3405a8061036609cc1f683f51b8a38bc75583531a9e48cc17142739bfa382c6da835307e20b8c71088bf11ae353a0d9c30d016a0f1c12c803b04e605bc0d9406180c20c3405a83c7036600e40b78273099a382c45f83f111ae353c71044cd85c6522c1a88d890762143470f43b18e7a5b1453c4273917a5a2417441b3861a02d41e38dc51b6a0fc401d8dd90e1a09ac4519251197e14346eb406180c20fb46e24061861a02d4030884b11820b8c1aa80c987da3a42030c16f00720e8c18680b505b2093406583c70762255c36b86d30fe60ba445f884500b2032416180fb01960b64201805904e606cc129830d0cf219dc2ed85df0c4a5104151883108b20184a4d811f099a174403d44cd827e133453645d1885a584a266c13f058229945448eae80f70fb46a9406180b20a242e885d90c32015c13b8049138e30346358c7118ce1a9403d863b099a018430b40c984a619e433a85db0bbe03240168277088509ce12986790cea176c2ef873d04160aa40648272997f494444482e905c6522c3698353075a0ec4201816f1b0e082c6dc4b1b9c5e39141fd8dfc92c7032c33384a50cea158c2ec8d6518ee34da435c30d088518ae0e3887c8a1b0d64ae842b3826204d405480631b0d06460c88e010566143431583ed1e0118ae0c88e010a1a01241598e490cea17742ec85df0cce396c3158e5710d635dca338e652eaa0fb41678dbd2c2e178c72f85630a6a310c65f82b707a638947268413078121fe02482cf2ecd21ae0c88e0105660fb40c88e010a1a0acc1678b7e8c57064470082b30e4618ac19f928c8c5717640c88e0124aa143427c93f1056619d4333856106820fb49b9450d856639240c88e010cea17643338d4510d6071c43f8e5b0a1a)))) (q (q (ReplayFast.packedGroup 6 0xd9409a80b304aa17742ed85d92b121c5469e86f900b61d9c08496770ade037470a8527097d093e0d9804b049e0af424a8df6849f12546ef404b83660604064800903220f1c126824f0db61cdc21a8209072e00e415686770c4a0eccbe58edd06a220c40258d89026a278c605404b8c4e0ab4be586791dba08c42ee85df057a368c7578c0b07d2219469c923b009609ac3878ec0886b382c15e8e9a8767100c21a84131c0e0ecc707443588060af42098e891d5e0ece21a884e872f0e5c15e82bb1ac10e5e69e82c11c2d093e1568eb90366093433c80cb03020ab40648009032219dc312862706f620c4118841f0552019c1d9824f07d208241cb8e0a849f17742ef82ed049e44921f4cb5716ca122c59943b39c1e0aec6ab43978576354a127c2550bba176c1789719069d06ce0c082ad0012064412a80cb0cea17643338397075a06cc12787f307d20bbca4e923f0e42158c1f68ea11d563a541938c76849f06cc0048191072e0eb415683f5049e354c6b28d6b06660c9c91f89631ab5093e0d983f5001206441cb83ad03020ab416083ed0072032c7508eab1d360f8c53883af1cfa366c74a824f02de02cc02d84990bc620f44818964836700240c8839703020ab41d983f506460eb412a81b3293a0fa421ccd65104635aa1f4c5db0bbe0124ae443b3875a0ab416083f504120c8c01c80cb103a3b4c1f18a71075e3a3c6d68ec9049e05bc059805b1816126494c43af8cea176433393f124aa13dc2b043ad84aa17742ed87670e3a1be21cbc181055a00240c885d90e6e0e5c16083f507da3b4c74d832304120ba419b923f16be178c76042e99d360ba4769439783020ab40048191072e01ec191820907ea35ac1d68337104635921d6c5d9247e2d7c2f18d5a872f0ab400481910db6012414185db0bbe0954033802d05e60bbc20f886883030ab40048191078e06041cb86db0e6e373c1608d3707ea0fb40248dd91b8a0a0c19b83ac872f0f1c00481910302032415682550bba176c1cb8d370582373c1fa83ed0e2e37646e286f90ece0eb64118dd2872f095406586790cee19d42ed85df0c4a189c33380490fe6019c016837b05ee0bbca4e88310462372491f871d1ba60a542b1832718d22f0c2428c7a83030ab412a85dd0bb617640308db5063e0af415d8dcf1a6e29c439b95891b0e373405981350e1e09ac455924b01ba0a540b8c767267903260048191019205c46da8181055a0abc15d8db91a6e1cf4173c37d2bf906060048191019201840b88db5063e06046c3825501960f1c2ee85db04c6229446583af1b721cf41cb83ad08ea4a8c1a74181819205c46da831f00c20f1c1738db9055e098c45288cb075637220b8c0c900c200240c8825501960f1c0b88d95130a0c1c23a834f28620b9c0c08e2f1c1609cc13188a5119609546ca80cb130a11d41a794311c5e09cc1838e9107570d6c1cc41818012064412a80c902e236544c2847501960d3c173943108660c1c1bf80610bb208240c0827307560d6c0678b4087570324004819104aa3654065898508ea0d3ca188061060e10cc173818104e60f1c23788f5247656bc7074273855e09ca0c0c3c7030237f41318e5d11510606156902307d105c60648009032205c422d832304120eac1d982ad030236246c682bb0e7a0df4afe8d328303032403080090322032c1e380b3026a302c432923b03020d3c1cb8dfd2b3638fa0c0c2ad04aa50c40c088450e7a0fa66fe82bd1c7506061e38401030237f4209925687670eac19180c900c200240c883c70766302c4328867247623dcad78dfd075a10cc23743b3878e36246c68263075a22a42198e5c875703240308009032209541d582af0bb2033c5a943ab8646032c6c48c0b10ca48dc1d58e1707630adc72c43ab88b650c485a41718192018400481910bb205c418383ab04960ec46c48e0b07c2381c059813500be0cec0b78e1b07660ad415b8d3d1c2e562470984990a6a4b821d9c35d026a02cc93b805f0496499441e86d12e9d0ec618383c7055e098c45288cb075e366c19d83f11b4e206c6d643af86ba4a4a1d5c171060e032403080090322032c1d5833b08ea1db41f883ad1bfa39146c68e3f016604d4aed88ab114a492c42e88cb01ba3fb429385351c7238dc1d7801300960c146a0835105764a4a1d7c5d9270a130471d84dd09f20af4b738d40875b1cf41be91f10036571415343ab860e1db412a83c70bba176c7058e2f069e1cf41be94310df2211474d81810e36100475588ab1d2a104c92196f7054a0b246a94171819200240c88171072e3b446fe43978e7a0df4a38856500365a120b8c0c900c200240c88255019619d42ec866702e20abc15a82b71c16385c69e83f1286256247109677072e386a0b8c76d04aa05c41d58ed11c150eae06586750bba176c2ec866707e23b447108e170e6250c437c96771c361c541cbc56318ee384a0b8c3c70bb21cac1cb83e107e205c46c480cf1a9505c60b8872b2e9e22c445294d51c0e38840b783ab1c1d0e5e7058d9b063e098c920974e85d3208c76740c987da0fd41f18009032209543b68397078e19e433b86250c4e114c4c283af083a0eb419182e91c6636e47158d8d0072082421a80c918150ba619186770cf2114c1d983b105d10ece6cf8eaf05c60adcb348e58876308241d88d97086a) (q (ReplayFast.packedGroup 6 0x2f2c221418fa16223ba06ccf3305724602064d13722f60abc15b82b5221646b47808f4280f7177cbe240618e12466c3bd404b86f65dd201ccc1d09162eca004c04b00f6032c0c790b5031e0f1c01c804b00c201ec06c8263114a232c06480091bae49ec6e44009878e00e4025806100f6036413188a5119622a447b80c9001210cc9278ea724f63a42004c3c70012064401c807b0096018406c8263114a232c12e921d2bde012c03083c7007201ec06c82631156492c45288cb019236a493d82e2849b0794056418f80f61e620c0c4f9275503861b2839a81b3012c03d80d90f32032c85a40d9809603246da807b007200240c8818f1c1608246198e1f0cee18944188b551056383a03dc04b00c200e4064800903220c1c18f9677049a36d470f807b02e20384709875101b103860b887371bfa1764ac48d3d027e5b0c02e88b1116e235442e808909ba5e641f0801307e2381cb1397431c4103660b880cb094a0ecc33a86230cce18643dd874f0d76161470a855d188a31042cb8c3880f700240c8804b2cee1d9c064831f1c3e36d4183803904aa032c33a85dd0bb6188c3128667186601ec70981810df203843a1855d284203646c4813506ca17145344181863e012c0048191019200e41839677186601ec7098db50bb21c6471085e30f02310c06b8b4e81b301ec7098e1f0ece095433b86750bba176c2ec86230c4a50842c68d891062383c09a80d90df21c6471085e31056314a06cc627284219e41188e0f1b120a7c06c856f1c2a03842e285c114e503862ec8e412aee388203dc7671c3e095433c86770cea17742ed86230c4a189c38d86f90e8650842c68d8906ca01ec14f88311c1e08c406c856f1c2a15243c440d99852313c2458bb680f750846c485d91286305cb6e856f0a923852025c3ed009600e400481910cf219dc2ec861900f60384183832301b248fc6e28e9b0e3a0eb474a828300260124b138d531e52139c2298c3b0bc60b12070c009032200e403d8c0d066e012c06487be80f70fb4136807b0886036619183271d4101ee02580c9001206443118625075a0b0c3a1404b87da032c333804b0cea0ebc2b180390bb201ec1698d31060e03647508dc51d2a14d40708c43030e37bc0f28ada81b301ec16980cb00960ebc01c8181052a036410482590bb22d3c29a84a71d9a140c5a441819a620c1c16980490196199c0258675075e158c01c80c901c208246eb8dd31b9a36c43838109007a25ac4b79247249612ac26e82b314de03740aa80b31b0d01ee0658667009619d41d785630072032403d8323030234dc6ad8d65041214d407041818646032c02583af007204fc0c082950412093c12cc81f1d85093e06583af01b2176429a8ecd088609b45a78a4d094e172c5a441818646032c333804b0cea0ebc2b18039019203841048dd71ba606046e6870702110606018813f12ce25bc429926524962344b6180dd073636e40598351058e1cdc53c8d8681c32d2c1368b5a80f73a846a98dc51d4e3a54193813f00621c1c29a810912d625bc923885b2496259406e80e1000e061c043404b8e2e00240c880cb0cea199c3b383ad066e1d443dd923f0aba1e2201cc009032201ec01c81b3007201ec02582af001206440c08e0b031f0cec22141818072012c13982af0e2217742ec87e5103a388201cc07b00960ad415780c9019619d42ec8667007236d41398e1f1a7a386cac485631c261c1c29a810912d6491c93e8e2107e20d3cba68e0a8073060422d807b00960adc15a80c9001206441f183f505d210e406586670cea0ebc2b180491a6200e440e8ed68073092c01c8dd71b9a370c6ec872f0eba126438381090f9648c201cc2550bb6177c01c820910463b6c764835f0e0e14d40848b6d12de0bbc925802d1816018c6d6418180960adc12580c901960fb46e28ea11d4e3a6c1f183f50eba1cbc1d78e7d1d563a543e587050bc6126449c924312c901ee191832700f659dc1f68ea080f70e54191830700960ad415782ad001206442ec807b1b6a09cc69e824d07e23884ac487110ece032c33a85d90cce384c2f18aa51d8a1e2203dd56500f5012e0258181031e0c8c1f68e2e831f060402580cb0cea1764333824f031e4fc492a83af0ac238ec27c82c11a81063e025824f1c7e060412c8db90072032472182ad01960f1c33a86671c6e158c3838535021225ac4b7924710f6492c93e8b1b1c8a08241f58c0b01c22d6c7158d8d027e09dc0c78d410c56378a127c181001206440d9c337088506060258db90072032472182ad078e17646fe831f057a0aec71d8d412b1238dc387826b115a214c0848e3f030214c43dd8e3883030f1c6fe8db900721c3c13588ab24861764255927d09ba31f472241098eba14d43bd404b855a03240048191078e17640c080390366012c1278a710e6e05c4b3b810905760fa45f095890806115c4a08423115636a4763924b016604d429a80dc88af0f1c76183e107e21c3c7458da51dad108e2ec9589078e1c244a0875d115a214c3bd853501b23afc211850326d637ca1f4cd6507e2206c6b541098e6e05c4b3b82ad14e2387c6c4813506ca0424467839c82e309542ee85db02e1042609a80b3007209542ee85db2496490c0848e13076649f406e8e212cee1c643b386f8876714c429a8e150f76386a084c86d2496) (ReplayFast.packedGroup 6 0x1cec42282950f160b142b189e7109655ac389856b2cf617140958247084a429c8658fe320ea0af4b60456b8ac6279c162856a909719acb0787a70f421e2c1628601283a15ae5958b17164615ac58e4845ac1e1e843d384bf0aee1cec3828637058a158c23a81f329d24d74593473bac1e1e84a4487fd058a158c23a81f31016203c33586ad25ee1cec0d187e9105e279c2408ca90d9e329a417cb27081612045794823835653a496994a08e771354323929f2c6a107421282a68aef583c3d094890ffa0b1423a85631016203c33586ad0aee1c3426a8647253e58d420e8079054d1c362328afb191a332c2408f068aef583c3d387a129120b1423a85630aee1c1431b8afb2d62061c66547058ffa19dc356946b18be136c20e801d23e515de3fe86971016203c33b866b0d5a0a546668afb191a331ca278cba897f12fc5ee42958c8a0b8c62f8294897f583c3d3878b29120b142b1847503e619ac5fe8ad117a212fc98592f714ce2fdc0828983124a15da267c18515d112fe407880d08ea158c23294892c1e1e9c21e82c515a22ff40f9867b180a38d436785970b2630045fb982517f110f65e88479178a0bfc21282db17760e3c8a642c5884e158c23a81f31006119439d8705099e0e94407880b077e0b1433f922510462f4423d843d11e21a5c38689d713b21a8440691911cfe11e43318307097e4acc3d386fb0f062ff48cf85170a2a206c3bd91a112d61fa4ab5871f248e178488293bd233912fe25f95089047158c34b847508ca19fc91287050e760b14267880f10160efc38689d713b220343d494812a121e0c38e871908f21b2424b470d93ae27641d281f310162034401866b2e1a53b45fb8bbb0c7e10245e887a9015e542430f850f18025efc0c68930881311ec1458408899f0b1433f922517d50b1623281f30d2e202c401866b031e1b3c5058a0919de1924162817f099e222c913870d0da23252386c80f0cf61c34a1c8a8d01f6041cafa84fa8f97225c1d9473b8ac611d433f92250e0a109c5ee89fd0d4211940f98697101619ec401866b196611f49f381b111324f0c44688eb02fe51fc16280cb1996174c0d388770b1e14ac66085612b2a1e14646979f18c51c16335912b0e0a3332386c1f31dea50da382c7050cd644ac33f922518091c1623a8f55084e19ac8958cf08d9f18e49ae46cb80264eca342d56b2c6511d623a85630d9e1a140e386ca8daf202c406880f0cfe19ac11c9517129a53e4a7592d5213a125c00895512a525e0c23c94b12c961f9a368c80d0cd61b5a342c80f0cd62c3c8958d0488eb158c367846b0d0a11d4405880d101e19ac3688a13142a2c3c0f88649058a05fc267842711163354913933519361b5e3d4850f2a1111d63678563101e284c50a847529da1b5a23ac6411016203c23a83bf29d2522430c8bf08daf1b3c2b1880f0d0a1b5c3238cf90c821a5c21294e919aa2fc40d694eb295208e454946d7901e1b3c2b18a15142619043428697101619ac94f963508ea109466a8c5d110a252c359858f0f8e1f14b5a92b288eb19040e3880f0cfe53a45f8847508610496250808f1cce04943d3858c8da3203c33f8b0f244a2fc2342c6cf0ac6200c2358697101e19ec33586d10fbe063431c85e90d0a24cc496858f112a26340fb882501961dd4299856119f51b464078d008d9f203c65b46cb901e19ec5878d05030a44b45f881f10356260c445888f244e22144968219237a03ec68097e91526040c9728cff23fe33e22b1c563101e2e622b1cb850d963d545c984270ac51b2e33f8563244a2cfa2b1c56315751b260ef83c88c5711ec9778b6088df11ec23745638c56158c5c1866b225a2cd497b921926162df45c093b114a118ae2b1862b225a2eba315c563175e203c31586c9172a59e459c46c98c5619ac5d68b3f031246f44948933244e2154364930b14b51b260d597492b8e4b945d38b75173a1ec42d7462b901e200cbf4938117322cfc52d81f90b8248645d18f0d174d158e2b18b8488eb1ff423a960e8c33583c3d387fd0cfe25340e084750c5608c22b1c6190ffa19fc2b1894d038208c4b0787a708ea02bc315c5c923e5158e30c880f1732158c405866b167e18ac0bf929f0c8e2e743fe86892c1e1e9c0578ba7289e2dd2315d2cd0902583c3d48b748c33203c5cc85630c821a24405867f0cd62e4c0d68f55167e18643ec86c90456188431546c99eaa2cfc0d686410d1208e452d94a9173a191c315d29f02fe221c7a946198c82071c33586190472296ca548b9d0c8e17e494f8ba302fe4b649d146198cfe19ac11592d50c4254a22edc49525aa53aca944563838e55445c287e9038e068c407867f17322eb4b10845f03124c4482c8b3f092a49ca287d6b50f7e143638a8713257d12fe3c187be831f11f40c791ea88eb070420e8231084a408a237d19108af125432a4423905e202c33d866b0d5a4a7c21196b5087249fc2b144398db619dc3359529257e00740b984b7283d108e33588490b8620bc40587e7259654a439d81730ce10fa6ab083b287c318bc41b43b38d1625ca1d7c05f0e560d74ad943ad985a0e9461a4377a6c251f4bce42efa61207b2174c15104c50b8e322929e858b192494f42b3a08e10ec81d4295ac6a1072139d12706ee4612131c34704bb52dc221425991e2254a127c3490323))) (q (ReplayFast.packedGroup 6 0xc1c1908327064a41d47bf90bf017a11c418086dd286923d6176844291e706ac320933891e3018c095812903fa4894bc348d58dbe0a12467c9610861231652f848714d500e65da80391821230e1e3842d00f202b2460c3b70fad22f69cb9422915f2ee46158aa51876310c62581b12bc1225e44b8bba915323c44994897986e31543448c2f08fa07e440381b1042e1a9c44b8c510ba6221c5a989dd08ca4f9c41d81a7113231642c7888d11d621dc108843f0a56032c16c8c472b2a306cbcf89a31819225e344847d100e06c410b888710764f9c44c92271312251c5a98c5908ca22a43ec9399112d22a623293c302fe1a240fc88070d4e22a499c88af188e17e42fe8c3d0c3a165ca258c4c915f27744ef865b0b3a31342908c3c915318dc301863f258217f443b8c3d0cd2311c4be85151899225e232847d100e07c49f395971132303444688eb08ee5e9a444c83b16a9221e5dd8c27186e3d54617487b901e5b7a436c04d1f7220fc427486b8f0a5e3c07585c527ea0d3492a8f2b2d2d219e3e187c70f42442242ac5c9121d14ee29d944c909f203c22c484b9f1643f48ab83131f750eb61d68c2484070c043b882ff04061a02422c9272c5120be8359075080a41c2411c62528851cee75892e725111c7e90693568b030dfc031858102ae1c12386c707007a12aa382c0c102511b5e8558f0f027e3e0a368c703057e3c7a342c031115d15562aa94da8cef0b1c81143418e3a0d049334619861e04e41ab900f24c20e6a2f2c7e32581176ea5086390c7a2caa2bbd529034515ae33d866b2b15158e405880d0f5e542223ac3a508f64122237d0a9192910f65e381bd17a910e67a792211e39108e862881b21910cce7a7881b1e95064619982c529120644aa8437784a609541c24191832202bc30f8857011e0b1433588490da10cce0c882c50ac611d4232880b101e18641df843906662c1c21e8af2866710e421181910c3244b4162856308ea07cc40781851306223c49691bd06ee542c3208e3519de282c36b8333151a422c2cd8ce12b1a33a21bbcca92a2633c423d8376887b0e94237443983221864162954e8667202c1994423901e202c0c88619077e0b1433586e304a25b943f389fd0792176caa84295a8160044a7f419183220b14aa88295101e202c0c883bf058a158c23a81f30cd610e498592f7243249ac17193810b82108c0bf86cb0d0a57049b097631116489c21e856b1b5e2f749f38219195e2a0a2b5cac527ce2bda21ed3611122246c21e856b1eaa290c5818ae513d22c022b5ca3f15962b244f48ac0887b4d84448891b087a15ac1d28fa3178915ae5e08a6317ca27a45f1443da6c2222c48e92270c1206ac27d8a8d2426336a21cc2c50322553c0c882c508ea158c2b581850aee18240d5931f19e10a560c882c508ea158c407866b08f20a5421e8439084615ac0c285770c12279c5048481192a02bc30f86d08aef2faca858c048ad72b447aa8b06884719ac162843d1016203c98592f70c8a0b8c9c085c11092108c36886cb0d0a5a0cb26443d8056006424f85e488730b140c8954e884719ac40582c510920cce40692f9256620da14ac191058a554213dc2bd2729070e1d28408837b11f42408c8683230b142b18475101619ac3fe94890322095c37182512dca5b2431081a910921f9c4fe83c92a6a06f44d4931f13a906f6411882e8323202c407829503865224b0787a10cf6049433586212566064494f87e9019e0a9c0de83c3058a158c23a8465101a10e438e827b08f21254199843d21765be4866427b8e2e1c740e186310c42125c2b5830704f6496c21185b30cee15dc40d91828aef206c89f90051e9615dc8e346779e9e450c8e59009230e15de09c93468ad70bfc573843710365c1221cc80b101e0a540e194892c1e1e8433d81250cd618849598191253e033c15381bd078618c4162856308ea119440684390f6a15ac24b957d06922f2c573456bac1e202c33d9489024a4acc14a8621101a19ac407856308ea0b1431881bd03860f0c0c8929f0fd2033c3d082a708725c343dc86bb29461c543da855b03e611e424a8577296202b42b545779016203c14a81c32912583c3d0867b024a19ac31092b303224a7c3f480cf054e125423c880d0ac611d41628631037a0f0c21c970d0f721aeca5187150f6a156c0f9964d0696004cbc180ab02c615ae2b5870d14c22f5c8458bda8ad7528c789935d148910e63f4843912b2309c1e48479092a0c1c3c1856b06965e0c78985770fbe31422bbd0b3211e434c7c38fe7027e567a2b5c3c90672286421ec81b2142433c21d90bc8873108c0098045060a593423c8e2d092d108e05280ab2cea172cb294191884a5224b07878b0f4e0a540d4880b0cf6049495987fd0c4205fc33582c5034614340de819f008e1ab421c871f29920134211880f0ac611d4b5a880d0d960c14ab581910ad61194b25843c83231194a9a834f032115ae162856308ea11940f986970ad612042bb8af3263e32a22bbcc0f15da5cb4644456b858a158c23a84650d2e482c2b593c315f10a56b0787a129121ff4162880b101e0a54b1a841d084a0a9c25fc01127810a5625f8475052a1204b0787a10f4e15dc39d87050c6e5224162856329d22bca14ac6ad0cd619dc407880b0ffa583c3d3867b2912049495984bf0aee) (q (ReplayFast.packedGroup 6 0x33c216888711e221540f648878b8a310ca8b4867885a312c0c893870866312c6008c63113222340c8932d185a11943f4868b019e221c4338aa518d22e3c2214c69819e1194996878518d21254b0c80c898d3433c40d90cc90cf0644996823f10ce03ac0748d81088611e413f8bb490cf17140b396a110ce110cbba894d2bc5219e2e2878510ce5e3a633d47d1601318e67793e718012e3e0f98b8e8437086c68d86530d62312c99680af164e28b433f880b032218cc31787fb2b2a512c2c785c50b7a023c9758aa50ac631744a9953f290221d422187550e2e11dc1a78a45092e032c0a393cb048d086e10d8c4b0ffb1ff4790841f03212c0623d955e8437194c68d8b01043633bc55281f30d16329c23d880718c6110caaf947d00f9318e23283c7154a11dc8bd807907263142580ccef164e542c665421b8d62176c0f98433164e312caa88b01088628b46338c01185a06ac10d8c6311325e8c6484c679cce08e4a8b8497045a03a41f695e298c706b4221846103e61a2c2198c2d27ce4f0c44c889b111a221410880cb0b8a074403b816b28f61254bba917b061a5442580c5c50f0a5e3c075961f08ee0d344338b008ca7194c6804c5d8efa5e6a629c7f5267d16362c6808e8ca7194c6268c528f0f1be43c3965a98a74054625880f23fa4cb43c587a7180230b4137823f154a52e46904c2d985a33ba627c5bd2501194e6808653189b2584625c83b1a59310e07485608ca7194c68d4c4181ca4d22419c54b069d194e419883b2aa2310411c8aa51a020f1c6968b2723fa01e4a29878b0f4e314465386531a413106419883b2aa21ac41238d0108e20f1c2e28d2d23fa203c03c8e6728a61e84b5f96df0f024a043e392f50e2e5a4cbc78fb9172930ee239977e98675dfcbe84833986620ec68088331a5930e606881f6986720ec6968d0128a609bc6778c01185b121c6534823901e208a46ec80711b9208e0ff86af277e208c8fe4c2ba5465aba50bca1724b20ffa612c41b184930a620d841918bd3036a2a8680942f27ecb3395fb2dc1283634d93169407005c012847701dd27dea1493bc93eb1abc1e083bd2e221f54bf249eb9fd60f6c7ed49d387820f224e6d4b7068e30324d5c04f2ef525ee6ac88bb12f52276a5e851b180d11d608c8b4f0b7208e40b48167008a22744ce87a708e9267608c85b90b1225ec33e973c913b0464016951b271252f223ac119047226742dc81190472059c0b48045033e1eacac18239113a0ef42db89cd13a611d44d5883b136111d623a8c9b13ea4c0c4f5447588ea285c41d8a0e88eb061423a8a0d107628124e9ca0313ed27364e6883b13a52f0e5e18c29063a0c7c7e74c29a2aa461a5e1d11722020c8c7ce4bc1a142420418490b2862343ac5e1831117812f0e5e1910e984b1f3440049819ed226048144c1d9f1e43cc1939106982b1b7c63a4979982a25e2608cfd907a63f02605c35d1815303e0af907298174a2c72c4c078022006c07b4bef80ba1caca624be59e660c447964be38dfe0eba5eacbd5079e3bda5ebcfeb21ea0d5c8734bd5a07e0c2481d4bcfa56e0b5a5e5d16d06ca3fc25a7c4a3169d2f1e16387372d712f165a38384978743ac18590f89783459c184917e977f2ed45dbcbb706220c748484bb7a0de0c2c8364bb5a0e6425418490a4976712842518585011d2e56221832b97960cac5ca830b064a43ba5cad0fd0632438a195cbcb29760cac8b04af795ee110a1dac3b524d92e2625084a3011e16e45b24b81ac462fa45f7847f180d2dfe9818c0694db02f45364b7d817a0c0a5b2c58516c336543d587710b0d2d7e346930096b71f0c39887c696b3435486b830b21b12d5e5ab91230612449a5abc31d0622447a5a7c4a11592023a5a5c18520592d1e3d5808f1c112ce60f881ab0b7e0832599c0251b75299653295f9179e120c6034b1b8b3a4ce2581d4b316063f3c186916e96070c8c1858fac960305944c287c295ef3e6457b8b01061a5a3a580caf722d60c8c7d54af7864a0c9c1878fa495db008c00a80f6943328648144ae986ba448a572d5e308852b2e5bf827f0092058a564c5b90b0d18260c28608958b172c99941a5803a00440d24ac1abc60124b024a83829202f45304a65abf22fba4e3c11f0a21258e4b189c694c7061cba59013061240420a4c14914ca298c8574a6d808a03da535c7bf0b96521a532c149213d298e184907c94c329847cd907d063e3e12530d06f2da63de218acf8b062929460c68185165128fea2e92be90971214783432d808a4ab218ac84b062a0cb4bdd43159f1a0c547d049c7938e43da0bdc01502f62efa50cc939061e40c24f1c7330eb12756011801501dd196eb4a92090cb5271e8c48315229d26a60099506934702f41324983808e067a4c0c30d204d25960fc96a727cd258e4b19119061245c24b1c30f2931255e3909434929b012413f4943877e0ef437680230605250618a9042927340f481c8321204d249e0289798924b12549354903828a04e47fb48f78d965d04a68426fa9ee110ca29880f060e23dc866890304a21c7413787672dbe009c180426f920623dc8668307212e243c7bf8317217e4efc8fe847104dd243e6c5842b09fd240e83a8903212e0c248534903a0ea23dc86694531bf63dfc18f90a691ef514c47b90a691f310ac14148f78292) (ReplayFast.packedGroup 6 0xbee13e82432f2a173455285b50b1e193435f866b27c6086c68d938705f604ac069869508ca201c2ea97db17ea2fec5f386a30a2a041423d93ad123e23ac43b8b0123d63664221847717b114765cd821b1a3609f42968aa50ca6312c2328bff1a5622f428e46538a5a2a94600821b1a36034ca3f888b244e5f6c6319489194d14b62968653107634a235ec5b92bd5194e6258d2a8a5b3004694827d05f6109c10d8d1b194e28b40dc8cef1a26194c29645d5979a15e4651452d8c7e4c1a17dd32d058b10b4162427d975a2c9c13e85d505f607fc11e822b0c421b0c2e6878e85f7208c13e82fb27c6086c5528d1b1a26167c040891d0b6a14b2283c50709a61eca296cd21285a300217dc5d505f611cc13e824512b6086c29685b50d7a192c97b84d10cd2549c2c382f32ab24e349fd46bd84fa16d4067821b1a362a94069895b0baa291405686bd1a26167c7a3800d089e37ec40f8f568d7b3bac2cf8d128a5b11ccb5f82451a36023c515852d25ee171c3359527145e37ec17a96df0f862d6c3d9452d848a033c5528d1b148a22bc35e88cf1a4250b429683931771233e5e6942d194522be68d8245154a2b3423980cf015a291404796bf101e4c549df91fd2c325414467861f0c4a1e0c13c834928aa22bc35d800d261d2b362ca859f1a1922be354858f0d6e1ee4340895903de22ba515c12b019e2a940698a2b0b8e34842ca8fd11f6e3d941b08103179928be3c187530f8d28ae0958aa501a629140568ee71dc63b7c1b08bcd27a6328a17dc21b1a3609f412285d501ea2b9c17d8495154a034c0678a2b0b6a4bdc2d784d116c2549a17dcae7043609f412280f512b6175424a80cf1a362a940698a2f0c964bdc2e395272a1e004cbc382fb27f618bc26993bf0f661f14aea87c292b7208c4ad878f8436346c55280d30baa09f49f1849708e6033c07a8a450f1d256e4ad827d0b6a1eac3e1946d0e2216bc2ea821b019e1d64a43873727ba1e224adc823154a086c2ea827d12b619ac33686b70a3203d4573821b1a36034c6908595159a11b47e34acd8436346c22d85791801256e10d8d1b04fa17544118aa501a64bdc566847305da033c2278a45015a2c2c4ad838907061e94209881905512c2e1a38ee50fd620747764acd84fa4bdc10d8d1b10462a9406980f515ce1254517c0cf14572914056846d1dc9256e05c9521024d206600897e08d7b1a546018d2303e21654aa2857910321af2411c5d504fa086c68d8695048a173424b86c308b611cc31b8c01088607c40d580d70422222c4479227110a581c9d446bd81a61a5428a86bd2b211e3e0568ee08c1b117499045d58c1a3404593827d0f1e201c0f9827d047a4f8c10d8d1b145628bc6898823154a167c04085d51a4216d448ed34f2fc63c3a411c23d27c6344c2db92dd1a4219b493994f919de5044653478fa25a34b2306c27d0436346c4118acc8bab119499588911236222c48e88e9100a1a9434a85150b2a2fb44f4878d0f1e4f24486882b0eee18342ea843f12b6597a411c80517361a546808b271802119463f8823090a226444d888d11d62394067841f265651fcbd6843f18a233bc55280cb08860b649a082450b9a537c0b3816b08ee329c08980ab00920d1a566cb9b04fa086c68d8acd1616340c90c8bab18562a92566cc43154a2e945668b2927a648645904ba59a5a1194995888b244e034c403921918d22e945fd94892fb6328a634c6952a8a3002621cd2d185709142e686c30c3e53049854bed8b2a4cc25d5c0d317361a545f68cfd0a2a1654aa285790d7a2064ac84ba599ca4f9c5fd4b9b83e207cc5f64823a642332a13ecbad164e09f410d869f1a522e6c4118c4a973734a410d8d1b04fa2e6c3208a2d18963004a2981ab185a194c99c4b9b9a52313413e4b3d85da1abc9db83890706188431987a518565e3255bc67b0cfa114a501c191270d249e0f996e284fb176c10d8d1b0d2634a46808a2d18962c9c5d6908b03e61194552865325d6251c4a49227111a0844bd680cb088609f471a8cca84fb28c46258a2d1a02107c631951704725414009827d09365932329ca310b3a164c68985211a41086e10d94bf140514762138cec87c31e9c1f0944a8437086c80f8a028437086c50191fb1a25086e10d8a03047a300210dc21b042e280c12289268437280c11e8c01164e06ac5018245154a1a6c26e821b0b824ba430f93bf0a3a2eb4690844303e21a5ca3b92a88437280c122823d124e4ba431b8aa523f6086c68986531801249e974861d0b8247ec34d851b0fde221e90087ab2ab24fdca05878510cd194e6968d01164e34842428c7f03f206ac9ad421b94064ba430f85c1048a2a9411e91fb0a4e086c4439219015e04ac4938bed0ca62fd45fd8bcd08ca16640829000924f2cf44938ab716162c8423285992e392cf65cd8cf71a1a327c232810309023ff2493d3b1174a33f42328b3d2762249c8004b3d88ca166465181012fb6050c7f94a038a4e086c69449278202328a28ec78516b61f0c433867b0cfa146c28e85190f65221e12291fb0d361704974981f0c3e3c8441b867b101606443d0886718ba005c50193f690cf1f1c2ad89270ac1194e5d5823d1679086e5d681ed8436194c68d8c4b10ce06dc11a9225213a53ac24d92cf29ca19f4516862f0fee1feca25808f18ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c3ac4c2586a200d46fb9497114a232c6fc8c250e2637ca6fcc139073530961a8873722fa39ac8c18e69230a45ec13386271056228c40d893b230e1e5c2b38759011e13c42b18c249bef3ffc7f990071ffa378e133897124f5366e6cd90f5222a3fac1b28b409b370c1c12780351b361bec3898def1bc637ca6cdcd6308361cdc1538071017a5cfc6cd8df70eb2171c2e58a729bef04e4adb8e691bed366e6ce8d9b1bef13c43ac4df3a30637c640d91869bdf401440d90089bcf0c1c1278a711bcd37ae18382cb1bcf449c86c913f228228a445288cb24f644da6f1c13927290b9e38780430562017427197692b850b3639882cd05cd377e38882551bf6019c5f08ddf008a4a9c41f8f5a9bbf0b3453840a980c602a2420c13d06ba37e41cd88410d89361603382cd1b093766987855c9baf1b341484dd3a60a5becae64dcf920e4c124aec4f724b1064e381872b032625744af9265114a0a440008f1e9b9b00dc38096e7291e57326e4c41b0c693616022815d1b09370e2978c609b7b5b0cb67879481c304e407047498d8e1b343a440a982ae02a2683c71b27ad2dbe5b68ba1020e2cea557ca4d155e02045a44b6b96da2dbc2c88b6a99571ea45664a458bc629125aec105174203545ae4b4d9a0e33cc23d8caa9533021454c4b15948e020c58a4a57949a2abc5a693b11691293e6de8a57020e293a6dec10102062dba600c78329012e965fc8ba5180122ce4598680923f145448f4dbb864e404a50ccf671f02178c7c343fb87f60fe4b704941a026403419090209273286449c83091281247e35388771132247c9f44db9833e5d04b0d4db5956e316a6d8c31f20e536be02298149b5b17043e34da9860e11e2631d55718c609fa6d3c2391eb102ee07780bd017611526d2c6490435368e12d839520dd367e324937328ba060a6ccc31f221d328e63a8ca29b2f3bd49d44d8d81d65a326c4d7651ef934ce4098d329b0f4eec08880aa9aef11cca7e4d6b900a201c6844d69847a125a6b3c1911e413596afe81649ac305541c54d5b9e6645fc271917c92f7350c4bd4d578ff21f9a6a9c08f02322d3a6a7cf3302663fca6a6c76100ba1cbc1b58d4b85225b3c3c94d45ab025ada6a0c0f50d3a4e9269ec4b9279934e607596a09a6f146c3d94d358d221a5468d4d33a906115238ac6450d324afc39d92590e2a0b5a696d32f25292b8e040808315c534ae32286992a1a03c436593e4846708cc8ef4aeb88fa2baa3cac72f0f2919d615897b28af719d42bd4bf58e0256ea313c6272b6128ae2508bf49347203c51548c18672268a368c0350da11c3629a870c90232044460433b867639021f5c3eb2c15179e34885e69a4700dca8a4d218e06535263ac64918e90ea602883a89a271e843cd87a7011e1be2686c6db2f15340e293940895d7201c575457b8cd215ea103c591040d3406874937e99fb1c84bff41db867e076a67bc719300133be34b92a896e33bbcbde813916e133b634c8645069e0d2405e968287fb54641fe85f899cb080441f949b05320e2a665d3733041065e3d49523032e2b3265fd71f195f2f440828bfc829b02042cc814c98a3045c62897e6994f25cc67c4ca38b7a5f3c28fc51f2a3212c42de819501290bbe0db823324d20bba5f3c7f510122384474898f082210fc5f3882c97eb1b843798bf4993f1ea408b8acc832f06740cb811e99231284251858c8ac7158c97d4be785120b64b744a0d97ce20fc5064c89a19e41d41e890b6990f428c85983d120dd31ee2588e2898ef023c2dc8bb298eb06647a84c71889e3cdc22a4c6b86fa1eca634c5d924bd12e62e491e888eb12e42ff410f821e11d2264c4c902c5161e2c3808e98c74dcc92e44b7896e17fa628c25304aa0e0a626d55f28fa249a11dc785088508a62e6811725ba08ec33686c30c4208a2275c63b0b2213aa625c59f2855310e047949a8d471a8ca024c2da26611d2615c59b1a3e518c6934c0383e207cc5f84bff8b2e345a38fc0d7030e1c7a5fdc0d30e3d2fd65a384a328e6023a38fc71f03ed2fb600d82aa8b5316a43f74be782425a725ecc1ff29092f360c69130825b1fd43529423036204b25dcc52119752eae3ab9674974b129c5fb4b9b82be0d3a5cacd250b3234525b0c69b0b524dba594c30100260a0a593c0630e092c8680b90c10bc64322585d0c1202e0104864407580ea52c2573cff325864532139c2731fe52b3641b88350c664f3a516d3bf0c664eda515c1ff08b1256e022902b01e124762a0854f0d01233e1a489ab069922be1a48b9490470c54b6347afa0b2206c82a4125894604923c7d57d049d194e3d8808f0f5d0f760c687df07b9030e34f80c28b7f06ac0f881870d2216fc107462b8f0617563aa87c6896b12d441f42fb86da0cc213ec2af221d086e5d6821b04fa0bec80a8c00843709f417d821b189a312ca2991fd185a1e2c3d3826f047e2a943038d20843709f469482432f2a16d42e6827d05f640546008aa50436346c24b845b0af23482296d3e106911476b3e816885f73404296827d05f61474625452d84fa0bec11a92250cda4bf4694451d846a06dc912849b084e19fc0fd81fd259e427441a91f10fee561c1e2842d241e33bc1d2862b194d0bee6808b9b0a3a0bec10d8d1b04fa300423282432f2a173455285b527a6348c21388bd19c9) (q (ReplayFast.packedGroup 6 0x43d402582b1224e0afc8c0917b10560ab473587370c4e39a487080bd0f8603c4248c0112882106cb0784f114ba020c5cf40ff81fe124418390e1049e0cb487084ed82b6125a248d0e109221f0c249c15f092d124607f8e17049e012c27288ff2ace20ac1568737060e0e3c1ca90e1017a03bc2488a5d0022522415440ff8096438422188b501d603b407f84930f861efc24cc44321c203ac1568503015a24844284493855a019c05281af83ca125a07fc44321c222d4075804b055a093c27288ff14e203f488a8f1d1fd604e43e185bd2216294c415808514ba28f4162883481fb0ab453887450a4e092415d8f4b1e9a3544779875d0e121dec3ed836512ce25ac4b788530b1e152c7a188fb1276491c4688f4510564ef424c80430f2e1e4c1ce84ab01fe03f4081872d0c76213424981af09d922d612790e1017a22dc45a493782b641ca45bc8b70f8524860f283d4916b012c45a911505763d3245ac8b50f851f6e1568a7105763bcc7a38365027a15bc7a1882b0f2e1f6c1ce48ff91fe3c74160911091ff0af415d8f48916b22d402584e5055a093c12a87bf0e6e23fc8898f1d1fd604e41b2910b10560e74464893b0f2e159c40d808f222e1c4ca8287590b962aaa47fd0e10f7e012c27282ad049e02f415d8f43105623fc078815f1e1523fe39b8011009a51041538eff2912104c79e841f079e2e1a45ac04b09ca0ab41278a710f7d1396aeb82bb055e3c9a025c04b09ca3ccc45a87c3060e438484d824e91fb056c85248b58f86438402584e51e6601148c191850eba43d412780bd02ba03c438485270a961dec91e917c89cb13943e1458da38204f480244e5809616347a684e50f7d1636870804b049e163418388b521363c7245ac30721c2093c190909b1e95163687088b50a96149c71688b50096145e29390e10a9623f43df85bd1b0a23fc3e485170b1a372c950896704ce4994ae58ffe91ff0b544e548fd9e963d1491e8dca916b012c12790e1017a22d47a688b7808a057407844e58a06139486348b58096438445a815f02ba3c2a45ac04b049e438405e88b5060e03c4017804500a23c74a4b88a5119649ec7a148b58886580c022885d9e3a0c847a5485183ca41ca3edc8ff11a11f261af83651fdd1e36394872f2279163680291b90a9f572c92082668a2f3c9c281908709cb0b54203c1e526d5000605d92a104ce40748d4800124f649c4ae140bba272378c89b404b8f86309429390e10a96101c87a9183230a45f4384804b2302139c6e9404b880e438461285410a9e461429390f523061d74219804b1fe6152c8be84990e1200d412480bb224e1cbcae5904b11620f1c4828937095e1f243ed85e1256a461a05dc40721c237e412790e1184a15042a784070a4e43d48c191850eba10cc1838737009602ec2a5917d0e1200d405e89d5122640fc27288ab248612bc93e85e1230e1c4c7009567106a20ac0678b5489cb5b6caee83c7079e461c8ba84132b1d124690a883516ed02ee250858c80970c1c8c1875d1cd239ac12790e1017a054c025912712ee48546c08681017607fcaac44338e12569c5144407984a43842a785410a96149c21984910886101c70b84e5222244346e68fea89cb0c846f591c71b9a46e2248d0e10a96149c18388ad239244548dd84e718c110ce61290e10a9e15042a5852712e2110c70b840708663fac09c83650922436494596c2892317147174433888643842a58527006a0c846f591b900b604e43878433227e5b0c82588b1116e0f1c482885d095e021c2f081c70312068c82a4433a1c2110c1908dfd027238ba203c4431c2e363c2c7824f21c202f40a984071c16444c025875d21b225dc70d85670529101e2218e171b1e093c87080bd006a0c847508ea31d3e46e4387804b227e5b0c70d88b10ace241425584df09ca0a54b6188b511fa0d7c07d844321c202f44bb95670eb6145c3c68303275a10cc4908491091e06c420388508097012cad68e2903fe4a424b8cc2521c2152c293830701d622b48e69115145222944658e072282387c4b88e2f8596293270fce1f049d22b618388ad1c5b444c886875d0e0e1dec42988d124f6442a456c307006a525c45688a510a6232c93d91af1b971c246e54dcd89ce3732612cc250f7d38ae01a93949c530decb434c25a1c230943e14e25a382444c0a28035011213742718293237138860a281392001387e1658a70981f0ea47048c0e9c2f47341909114984b309470b8c0f1bed25de39783512bbe25dcab346179056185a700c25510265d8a607ce0108860c846074e1b8886386c8e696c306be22e447f87971056559a70dc321222a36f63ae8dbc9c2f01741d483071c1243d48c28035292e228c93295c31c2b0dd48bd4e13a39a444cb6180352482525a704c3071c124454707d6c306be49e2704c307006a525c45188a524ca232cb618e07875646c26cdcd9b21b130966128e07181f303c07a4e07984a37dc22183211c0303d46fec15f218937e60af90a49bef57048524deb9fe60c848024d9ba24e0c8489f4c25860e37ac6f38c2501c125c601a9497115a214c6cd813922fa460c4b891849b373ffc803900512e31c3c6e540e1a24e436489f91411fde28a44b880e0984b0c1c1d4824f04aa1cdc6cd8351184a43d4889910d1fd637e401b88cd10b6206cb73911709ba) (ReplayFast.packedGroup 6 0x38ee5ba8a5d8726296a47bce2d001629743d587a90f3e13dc38ac6a905860b4416780cf085e10ac3e385d90d32191466585c70b8227ec138871511ee58b252ece2d001638ec1a68e3f04ea297427b427597561db473382d1019e10bc21587c70b8a49640c882512a0a3c84390827104ea187c720c5ff1b720bfa71fc00b1c760d343b68e2d1c7e1aa416880cf085e10ac3e385d90d3219144fd8ccb0b6a171c2e0827127361cec47bd40d11ed25de63589769c7f002c71d834d0eda38b427b87a71b960b3c4b38a5a9c7738b40058de51c762dd416182d115d2054c3e34e3b801638b46f2804f1c7613dc3cd87a7058610ac0c88b7515d2502ca7f82712ad23c8271dce2d05a2033c217842b0f8e171c2e08d2a8d6f1aa435b85c12a8138b6716800b049e1db412a90e10f521e9c3c7808f12c2541424b8e2f1ab22d4c71cce1f09ca38de3a981e502b602b2719c69d0a1938be9df861f019e10ac21787552dda34f497486d91a5534f6407952f048e34f42294e2d89ee438412780bd001638a45a98e2d06fa125c70f84e5048a011438592e901e138b627b97270016438412784f71c522d4c05e876d1c5a1f1c5ad87b31c5e03c48fd869b25ea47e2717c011008a0a9c2724e2d8b82171c2da895b12ba13945a94e29a1c2093c05e8497019e09149c086450d321704b414e2184aa159a70fce1f055e0adc8884e1fa1b20af489e4e1b8c32448a525c30705fd291e09e8fef055e3faa39cd0c3210e4d1c7f044d5949620ec52340978eda0dfc3828dfd0f6606fc04b86af0e7213549f84df99bf246da6fec37f261937e67ff9347227137ae7e281351ffd22d645a8a728c0b1abc3024de5866a3ee21d7c709075d378e067842b2825159e3d385668acb547c2b24dd38f4e023c3d0879b0d5a344c97c92cb0bba515a6e5c08f04a2365496f8dc5a77e26126decdc5026a36f26e2cfc9056e3e7a6ded003056e3fba6a8d0c3056e421a45ac333027237ba020c7b918c222d426e83330732051446691b520a24714923804095d32ba47f883531fdd2bde2028af695d30d5c5744d4b9de60d5c7974c6b828a04fc7e34c618e621c5c3ac4c25879211343408e0b1b8a0f6c7554bcb9fd63fec1e78fda973f38847a3813d1de51dee3bd8fe096ef0ec48884b55a1b23fac8888be3222d2d0622687d507892bde395828e92bb1db439e8c6a8edf01246f2404b8a6a14cc8be895d22fd002e02587bf0e2e1f0c128800b0b8216ac3b7400b8f7e1f0c005918300962d044ae917d15ee3ec429a8ba29683012c16887be95ef013c55ed75b1be12ae63978d4a8b5316a430e92388017012c3df871700161f0c2d585c104a21dbe047876e80d70304093806b245d002e00587be94bb5fa40674a538062022251ecfcd06be3e7a4bad2cb2ca125c630e861f0e871d0ca1d4795818238a2005c04b00163c043e195710a06230a005c00b00961f0c63b85cd0f291f2655c883b157900260048d7c8f2b1c5c128876faa0a13da341c6830bc63af2341d0551ede14d482746178f9245041ae900689ef1a0c5d743878cd6204c3b796150c01002e005838709ee1f0a1c3ca3d001613741c3834d0e1a042452d4567811e5412084c967027e29c47e68fcb1f3e1d741af96c30e5e22e430b8fc28017012c38b8a3d2c7e49641c382510eb24d9c3e186e70dd21cd439b800b0212173c7138aa528b2294c19982b5149904262da950514e604247728f4b1e8a14d454f4109856a3e7c89f91390a6a2952005d2590212159c2e786a91c4e51640058332821325c47728f4b1e9a25ac7a28f270eba1c1c3ca89750211294e8a191390bc640d2522d3f109ee4e02386cee51e963d344b58f450e1a1d7429a8707120d002e09f8d7d1f8a3df47b78fcf0016291251ec2d1009525de772814301bd25c609f8fcd1f9636f47cf496792ce3b9409a8ef292df04fc7e2434d869a2bda4b5d7d91dc9259e09c813f1ec5248609f8f4c870f1efc1c3892102ba1f0a490c38700960b4c4ad85030f850e1e1c387be8e5b1cb419982c123951cb6199881b0582471a1c3c72d0096485c025804f0f86054c07f82d1124222d41c38b4092431f0c2e5804b0e2e1cdc3ac472d8096013cb37872d01e202e41c380ff0f7e22d41688b4091fb0b0415a913c80d701ac09348b5855a22d445bd75b066522d615682b5227e214ebad88519036450a426ceab1d2a178c6e247db9e5e3d34793835307322334464923724a250fa3cbd4e316551cb6025804f0e5a03d4078801b0046009c05c87bf055a1cdca208eb5054d1e4e77982c120051dee09c8f0a8e8b3ff409c8f428e5b012c027966f01e202e407f872d07122d02396c2c3009512ae8d9881b235d12467978f4b201e3bca07fcbcb06b20d5c8034061a2d23d248e386192005012e02582ad01fe018439684ab224e55bc8c087c30a061244056472d80c203fc313c8fd21c112ae030806721c2011407f804b055a0294248c1e52149018607f90e10e8a012c07f90f500c20c1c8c2824f1e660ac489382bf230245ec41582ad1cd61cdc3138e6921c202f43e1849101dd0186396852701fe461487a804b1e6645ec415803523061d7438490e1088601843bd80eb078e25ac3e192470a9645f4255808314ba064441a472d81fe3ccc07f90e10e5a1d16852815f0f851cb607f9185049e))) (q (ReplayFast.packedGroup 6 0x3c893849911fa163638b913f10a6449c6de8019009e3e7c09f8e72801f1264007870704960adc2c691c728ce206c8e5458d809236f438b8f0128ce230c1f1842d0a060294b0987c300424b1432e858d10363f3c09a90088e0f003c24c824b116e1f1c3838d50916f01246de8d750e2e26ac19a946711860f8c216850326da584c3e1802115d24b14386c3832bfd1c1e43f81e51c322062125ce452305003e24c88b7001e0adc15a8f4906661c5cbad83f5281a1bacb9c80571e42137432e88f70e19003e45b824b1b7a002c8c18f331f620ae402e91810e2e58fc81f8abd0032015ca82917d0cba1c1c041800f02de45d41f58df2916f013c71f82b5116d38fe0278e39957a460a0ebc1d721491266870824f017a38fc8938d9b09ca01140788e3909ca126470f4e39a1c238fc89384e5008a43646de913b07aa079443e8e3926da39f47f74e3fa1c2093c05e8d4f008a03bc18380f12ade3b5471f9111093243d487080451b7a443c83981e510fa38e49b68feb1cfb008409e8e73aa0a197271fd0e1049e02f402280f100ca55bc1578e6923021c2c399910922fa39cc2de80ad0eb207843898e33207e38fc8c34e73a1c2093c05e804501e2019485281e510fa091c118866d2b69353e2728d4f21e9294e02e8a529ccb109c4b0978723e13986140827f0dba524a72fc66b2469397633693fc9cb73e7c793814122752fb6348863903ee48342f442fd8e7e2fb417e4e598e7a495c153801b12c247c2729c06d0e0938a628d95a89ba738a46e94dc59b8a472480183792359393e94e8fea8d6f1adc7a64dd59c5246dc6e9c4e91e8902c605891b90162374a1b4cdd506d138a627084e31e9137ae81791ca9bbb1cac38a4dd59baa3fbc1b38ff09bab0dcc1b6912286d33ff489b836922c5036e05891c101b63f2a6e9c5311f95371664182bf1e9a3bcc1bc8f42990744547f5837922152e867e68f911dca1ca438a4b138e561c0c3a395012b492bbe15182a50036377241cc83110725d124add1fd2e8a20d238ac703057e375436846b79e5e4a74779436f8d6e0dbc8a0836722d91ade8b191b106d644da35ac4cd0d5a583c41b861f2c5d14ce4e585b123490dbe1ba836f22450ac6a2997631069036e29891b881635984299852f1f89017e027921701ea03c48a6830701721d7c5898ff280830d441be91272ade017a005c00b01621ea43cd80db05621f1c2da808f0b82171c2e68041230636f438a8e5724b24be48be86b51f620d3429a8dc517422db452a81051fe51ad62e385c124b245f43d085b5011e4b2c3d485cd1cd239ac027921701e21adc05c80bf24d61ad45778dd319051c563d087a92302093c870878f1f7202f44b08ced01e24ffc008804522fa0aac79982d712b2139c5a440b181b60ac43e385c10b6a171c2e68041230646040058deb1cae49648be8ba30a6a3ec402780f5242e03c4183914d016238a41a8879f1b561c54b1f975b117e256c81f9187248e5bdc7994e2996ea013c6f28e4f01e137ae12790e11bd625745a9895b1e2d0ac600582b10f7239446de85550016010406d82b10f521ee49c091830f1e206c8c387130fca1f349df4a459b7a1d54a8242b18016010406d9183148a093c87090f51c52394c1be80bd16a6449c24b82b1048609147998045015a47ec0784a458f724e048bf8e5918c247ec522917d0a5e2e8a72cc75705a64954799917d09c62e72729c00b0082036c3dc93810e62093c8708e290eda1ecc72991fb0c9615d490284d127a9394e8c18c7d1be1393634d91f89c8b519c6f84e3f8bc6086a02fc05f301538be8bd83671c89353e1588f3281b7002c72680da860b353c7d840db9c5e036c02091831b7a002c27b87a7011e2d4c5ba8e57256235641824e2f8016393402080db00161e3c27b89611ab22d4c5ba8305a24e0a2c5c940db8016393400584f71c5e010473491831cd636f45ba8e3f1f620d3413a8e530f8e036c1828e578e4237c2182c7a7011e1e843cd92f925964ac49df83051e56551c01180c504da0ef434092c516bb1a743f440db8f361e9c6e58ff31ca6460437e80b30b9e13742b3872304e245f45ae80da9ca71e9c047879b0eaa53b49cf4e3f85a21f1c72982c31c7d394e6f28e530586320a729c04f0f4e023ca0582712a09393e8a680b91fe60db48bd4e2f801638bc726c7a909ed38be005824f0eda43846de878f09ee1e9c9df808f25f238bc24b4e458586449a71fcde502a6320a716c13b1fe537be1e7903e9bd7093c870895d017a523416b41d783ce075c31a4dbd84a20954127478f849e1db43c74b318036004c0554a5794ae2cc247bc7b913563c044bb468391122d42020ce2d001623dc02086830b9a09143e393e318c11a0e02088f71c5a002c27b8b530f522dd41c784430d06125a426c84d04351a0e7338251047e3934a8245558e2e5412020c8f71c5a002c71f8e450f561e946b48b5314b6125c020834d06fa0dfc6de89670f721c5c630946722124e04b1f91fb1bd6086c3418def1676040c5d040419c5a002c47b8e3f1c8a2d4c52d804f2eb60e541a8824300821f1c2e385c12fc61cb2020c04f2eb638fc38b8c611c9e58fc97b90232c2615540204e4f809e1ee46308b9f23f65e1c0784e4591ee3912726c2791c93280c2184e459c762d4a721c39316e938fe27b8b530f52) (q (ReplayFast.packedGroup 6 0x1747128a291fd6443c886852f108109a61348f1c874f460c87a8f3322fe45f42718dc280871f0c2558043074e3c72255d0f50c4e3cca203c443055a0c840218df70f850a46045829106a70d6c1a99162852301741cc88cd119648dc49f895505221b148e3408ba30645348c0917d0dfa1d7c6e7405f809e001c1b4808b23063fcc8a6918100be1bf44b4875f2505022e045806080bf460c02f872b23010fae418877325f1001e7998f4b1e5e0d4c1cc88cd1192232c91b9251127e12446d580b9000e03c414885270d890ec6716917e875f45d46f790f4874f1ee41d48f4d1e8a0d7c950826686eb1dec852432190ba3cca139c4e730064c12134c2671e89075e1ae92790761038638580650e6500ce30b8272801f00cc13487c72ae200cc13487c70f7e075c6de800f06421ea43d3808f183629d407083910886125ca8288f103ca09e41b48e6508610c863d490e10f1e02c42998a2d092e07941234269806636f419082690f72075c72885550f7239446de90e10f1e125c71b887a8643003c13487a92bcd09a601987c30a06101c24b41d7801e579a084ce6b1cd2075a025c35306b604241ad8391049e012c3b691ed0f6647d488591ad0e4e1c52025c04b02723fac801900506423772025cf4b1e3a3d241d78ef2806700cc3e3800f2bce520460d804b2cea1714058925904d244e4793913d09ce30f2134c1310f8e05bc1ae835b092e05647fe416fa3063ccc8c0917d023f1bf4273803717dd02c624990e08097012c00795e70f4e023c019948118361f1c6de8a750162449c793913d027204fc7f78f9f295e53fc89c88192a0a139c6278c3c8163520405880e106a60d6c084d16323ea379409f8fc281c336f48c18e570acd02c63d3808f29021f1c6de90e1049e1e3c7dc8961060e54148fa80b106b61d14a57812b0b921c94929942e816346046ee90f4811749e44aa404b8f7e00ce00780331e4e449c02587b922760514044816f14e90226893913f1b36145c86c404b801e00cc793804b02de1632025cd9b0886379c070403fa3063ccc8c2805d0ce900067a58f1d10ba3d348fa80008067003c01f804b011604c405887b900660d340b58165047e0dfc1f58c1b06b612aa019cc6109ba1c5cb1f804f1aea5d6c18383a1119a0ccc42d805d011200cc3d740b18116012c00787c3092e056430b838b1835022e025803f0e2e003c6de808b01621ee44bb8a73133e5412058c08b069a012c00780b1021229d2058cf4b1e9a25ac1af872f0eba0e644648f43127617ca045c03f0e2e58fc025800f1b7a013c6ba89ab2eb60cd41f1842d0846091c255901906b6306c515811f0705012e01f800f2306022c71c8057009e5a4c7d8804b188d022e799803f001e022c3dc917f1c72015c02780b10abe3ec40a08a6e811701743669182807f003c0458269026200fc02e80430f721cc41ba91c1222600d48d7835b073e233442d808909ba138c97a91b886eb04c48708497075608fc0a8910b1fd60d6c1cf88cd246e5a9440d8403080a445c21883e72205010e87087c30b8a303a01fc1311e963c7442e870908864e549fa8043007e3d1477f83a7066509a6007808b21c2093c05e870706ea09a43dc91c1028a21448d74269a22600d400587c3239a0ea4b6191b91c2622c43878307114a241407a891304d2149c82a818d27790dd63ad83750f72214c1d5c32107550dd602e824b0886385c1ba95668eb7438412780bd01e203bc183875b0f720eac429d10f22160514428c35b14e61ea460d43ab806a1c24ad59395114a051446583ab23551d6e183852721c21f0c1d488ad222a46ec88d95ab114a232c7034707801e022c870824f017a3d2c78e885d0e121c1c078802f1e3e229446583ab1e851c1e007808b10ba3d2c127852709321ee47a388411de60dfc8fa8c1a8117460c799805d01161b368c2867586ea45ea045d0e121ea00d4045813100ba460c1278dbd0e621db48bd849702a22d3c7f983731036461c38986f90eb21f4426e91750112101442c4627a3061c248c287c30b8a054c07b8ff3060e556cae5408ba30643d4384803500ba4384005843300a201348be903f22f60dd48c287b922fe348c2719243121622ac42f8269030a022a1bac75d10560dd455c4433a30643d438490e1049e02f407880ef0a4e0c1c219875b0d9a1d7433a918508061cc440d91870e26234c8ba840522f5145e01a938a89333c743e185171e99092e87080511c11036e18380ee81b3036415b82b51e91003e12580db227e003c42990e121b2056c1ea424b81b6449c0078f2709ca23f40b7d13f210e08fc1f5885081b7003c24c824b056e036c3e381612185036e31384991e020f8c1e38d31060e1c5cb1f9467001e092c098842d0e0e036c82a91cf232e05bc8d7835b080a0e74b3f88d71199036e06d81610845036e0058b5b22121d64b4980db0a0a17fc10d881b20b2061c58e47078c4e1264007824b28ce1c5c698963f060e04c40ad815d029e0cd40758b5b15d255ec3ac839d09ba23349238b0a82fb05f49844627801e126412582af126e4382125c24b0c4d12660078d4f09320adc15a8f491e1608fc1f583328933353c00791831e660ae48c090a5047e37c41f5d75b07ea0fac02b84310dd65ce43f4841d0b96191c908400f8932003c89f87071e4e214ea3388508e0f) (ReplayFast.packedGroup 6 0xec4199404b8002002c39e90e1049e0df43c7804b0f8e03f4217842508560aac40c85ab12ba4efc118cd3d092d03f61be873d054e396440c85ab12b9012e3dc82cb06fa57dc72c88191c522572005c0010f7e1f0c39b800b058e1c5c07e804b0b961d6207ec2c714e22f1c1a6841f1355012e00087bf0f86002c0258717058e03f401e811f02df0a4c32e40fd8f7e002c38b8001058e1cdc3e1834d1356107ca2087590b7a2062005c7c321c2124c3df80010596093c3df800114e2002c8fe960f10d232ac996849701db0b14123400b8f7e00041278a7100160076af3865d2bfe0e4c8c28ff306f245ea005c7bf0002093c5388c9121c21cdc3e1800b04a6125c00e87530b7a03d440c82f128821be421384c70832177412386af09e100761278a711922438405e8d850752163c129948702de1e7400e829d084e106412391e1263a03b4181401da1c2093c05e8a712bce19740b787370eb21c4c36f80cb2882200400e8071000e0c1c17683c501fa020c03f8231048e10b43648cb9107632f2118c6af2ee608c421881ef0cf2100462f817f0c6e264458a40fd849e438479980fd1e3905be39b87590e26032c40c80f12882013420f8427082610641e48247046219b40f78601043638f466640bba1ea3ccc8be88e7016745f42739180812f352c7994089973e0ec4799404b858e140c0249598807b29c464882532a0900c639e975f28e1003e2138edc800f0044c094001801e001c87082cf0002003c0038517227a44fc8938f9f064e43841a682ad1e4e04fc1d088cd1196491c42d88632e6a44e40188fef0f8e1efc8f680970eda372c32e4031806204fc19397512dce137402540078002003c01e8045000e1f1c0ae82cf055a093c86c8d9b017a033c07885e10a4e152c4fb9138807b000489f9127001e0ab4793803d05ae44f43e380cf0bc202240a985c51fde485c70d40898dfa013c08f9123061e1d7c30c8fef017252bc07891390a4e00dc4838bf4807b000400782d11e4e449c15690d90112366c09c81451fde44eca5787b90079025e2e28bab24b1012e293853524b244e201ec0bb2281000600090e1001e0b3c0078001007a0a84215813121c20d3400582ad0f8e1efc2e285b90eda0a3416e815906fe365413a83070f660e84393940f119a210c86188d9219100f6150800121c20d3400782ad0f8e1efc3b680970b5600f42c08dfd06fe2614382842b0b92372c80a84bf084a01e432e87b32bfe1b9ca0783c1009640fc8c383d322e900f600090e1001e0b3c15087c7012e16ac0478527000243840058dbd001e0ab4149842b00f202cc01e87231ce502ce14990e11e6646047d8816f1fe61cac018937301660c1c06e88651086216c46c8c31230e061493f903e812f00041a682a10f7e1db43e390e1001e0c148f685cf1b96033c3238096860b0a8400090e10016003c167828d855a0a4c21582dd007a49649b984dd060e0e84466884310b60a345298f63268e3f2216ed1831e6646047d8816f0dfa00c492c84dd17dd0a86000852e8527259c18242918ad6535c95f428d9e963d2437e979280c343d44fb917c8003003c000806102ba0b543e34061801e000400387c70f7e0b3c02282ad049e02f484d8581019e10bc212842b00f25234183869d0b7a152c053932f003a5c1c3009253075e2f2c1ae8399119a48ec91b949716ed001e16a800e8003003c15680010a4e01843e382d70b8a152c02780cf085e10ac1468307066a0a44003428d809e27540cf941280c3003c1688060823f02f419a947480c3003c3aa8751000236f4156824f017a033c217842b00f2176434e8061026203ac07485c508862e243e1950f0642363c700876d06a22d1c02e83032ace36e408f82dd08960ebc1cf88cd246e0a34202949f2205047e34e855b0c021f446da4061819e1a742f0842b085e093c3aa8527055a017c18380ed023e01843dc83a90932383c8dd89f7222901861278dbd0eaa1d4415687c30eda018424f8545148a19745cf837f130a1eccb31952f092d047e2198f3280c3093c3e1876d23f20e9c04780610cba1ecc1bf8b9e80c336f4a82405f817a03bc48980510c02503454787e70fa20c0ca9884968003003c15680010f8e0b5c90b805f02622eac0a9925906d205bc1cf8061119a232491b925112aa124202fd217009e03d407883070172017a000c00f05a20002021c63f163500fe10d869f152a1a02000c00f055a093c05e8001007e1ee4203830701ce010a01fc0010262003c03c842b085e093c05e87570526002c15687c3007e047c18380e70956092e0a88496823f093c22192c91f720c84b83835100ba0e7c466885b010e38940c283ab205900fea038d5b1a150006007824f017a1d5c14982ad103203d407880150032013408f87b9007e092c000411f860e003c03c842b084a033c12787550ea236f415687c3074e0a847108601079219741c3866d077a146408f95fe85435034375958f05422e7c790865c85430dfc4c294f32c71047e8fa835b028a46aa01ec11f0aaa37e41d0803d119a232c42d88630542294c27391c72ea6400a150cf4905423bca2aac96b064e035c8e3900523720d74ac9411f9f923f2c772811f1f8914ce51e928b1dca5b0c7e6452f801e145e16890e089572eac1498131055a010c3dc83a70742233491d885b04d2)))) (q (q (ReplayFast.packedGroup 6 0x10bc03c8425092e00cc0608063014e0d7c1b181292bfe16c49da84f70642034c0c28d1d10762c7a1b1c0c10bb20c1c12a835105da0d8c1df83bd0de61f4c00a93c5048e13cc280860486c70e64466923b06c6348486c910b15ee440a1b1d1c9227a46b48ca878d080a0a3a1afc30703270a3489390f516264602053c03300c60c1c1468fb11f9a3e7c51e81931f861e3414795ff09ba101417680a71f7e00541de432d800a0b9c16b87c52ae20cb21acd17d063e4432196c00505ce1f142c7832c86673ec47cf8be31ec50cb6221800501520b5c02f80010ece1e2438c8bc300ee197421780790f2e00cc07d98051f22051c1ed887085cf0014162c28d2bcd064e1468fb11f3e3e447e48a3d032509f66058f62818b15f4a2a400581520014062800107ae0cdc3dd890f01c21974a3d80c12c4e0b448a5923f07c636d46ec40c58152000400283370e220b9a002c00505aa031213ad0f505e23fcc8be803b04ce530cba840c7828604d480040c5800a0314af382c502aa00ce1c580332bfd03160028001018a1e14abd80a9067a1eec06341a1989220ec62240c7abce197413a827d2f0a14c40a1918522f620ac68f40c5800a0b5400087bb000a02a4196835f06b203040b3823f065a00043dd80a906be00141ac80c102ce08e406280c70046004c00d825517660ccc221805d1a8e1c443b38b3109ea141427e970d27e6457c0d0866b06c618d426396fd08610d8e0e293af082a114a1acc1d31ac2125a196c443000a02a419695e70cba13dc06882748667000438880a905cf1d9c3c442759f623e7c1578f9080bf02f497f405d9c1639a418f8d7c800b000438880a90f7609d41ac87510eae05c421580cf085e01e4212805f060e0cf43c280e10cba05ac11c80052bfe47d402e82e722820d8c89b42e79c1e0d6c8d8405da24e38548c2400582ca09d40708333060e17841a8969f0236044c00284db00ba0e7c466923b246e491c17384c325ce00541de81c5079258c42f786351c623aa4aef8d5485cf09a477482e70a62138c25442e7a272577c8dd405d84ea449c87a91851e6645ecaef805d105622c455c88a50d8e5692070c0e105ce45fc6358f4685cf05040a18f3280bf02a412a80010ece2ecc067842f085609d422187890a4e017c098835f1a8e059419980c1275e074c700835106de0b9c25e8ce50a850dbe1cf831f119a436488a96811e390b9e173912686bf37ec24b81510715017e00080a90ece09545d987890d3a149c221865d092e4ebc409952f00be351c72d82030a860d4407082e702863662173d0f5230a3ccc8bf82e722f9017e00087670f121a7402f435984ea579a070cfb118d63b9206cc0d901c2449a178d17d0a6245fa070c0d901c10b7602e8dd6859b24847e642a1861a3cba070c8fd1e4d02a616682a104a2000438e80a918ee5412054c00105420b3416e80e1059e1f14024871d04a20a0c16980a905e2540c04742d399225412070c049099a1ab438e82510f760b4c6988bb30efe4be441880e125950b761d882cd070a209c1ea835906be0b741b7813f1e5e0c343ed436f870a0dbc53f435981b20e1c8a09123224e0d6453f43d5859a0004150871d04a21eec5d995048763000448782a087573dbc7e285e31f9d0e9e06884f6870f03649b28f27027e449a1b5c9771e663ec40a0917e86bf3f347cf8fa51a9a3b9216ec2dd224d0bc638e82510f0a1dfc97c82f1106215fc96584d30b9d0d760598f3286673ec42998f9e85430a8404582cc800b45fc89d91c31c1e0012190d03506be415a187d2c915da274a182cbb508850bf6a6582d685e34be43a142dda29a46146a68f32859b0e141b795fe85430a841c2836f18350b1ec038f7c8543098c13a82a102b60b161ea90728543098c13a8385008a0a8405c89cb234a169c07842a18002098c13a828d0f760e14150804500ca09f45d9871106d229fc52384cd051a09d476a91851fe615bc38589e3264a27b4a8242a18cba57fc1c99127229a0dac8c2427da2fe09f489d428d9c3e449cab7918084eb353c2729126849f0bf441c416f87121ad207fd185229a3fcc8bf856f2b4103b607691fd2c1e21a207ecd89214903b61be8e58816303fc573408b906a10ac0c8400f80ce003c9b6407183ca517a025c8ff21ea3ccc15f918080172b34076883480030004005873d009601c41a690e106fa1fcc161837d204639640b285b912b901c6025800100e20b0c16580b10f8d01c60258131001600048118071009e5d6c24b96ed1aea26ac1838335083e0f8c6ac83511be60e744649251011640147f88ffd1ff610ec4a2408b8116403c40d916e811745ac21b973080e31cf4127837d24ae39643c782a712ba16e4ad48413156d012e000804b05860004005873d2046022c1a6837d24ae0a9c00d807123e24edcade408b8002002c81180fd0f8e012c39e811f009e09d43f982a7054a001c40c83070a4e152cbad8427092e0ccc123808b303a05ba13ac04b009e0004005902304a61eac24b808f04ea0a7420c842723c2091a13ac0010016012c08f804f2eb61ea481180fd0f8e36dc033800710320c1c293854b0666022c39688b482df579c32e81390f2503f6025800100160b1c33b80fd06fa047c1668e5902dd03f60258001001619dc16387b9069a26ac1fa841f1ab22f843d4865d173e) (q (ReplayFast.packedGroup 6 0x3cf20c9d1111e9200d4af6414f90860ab43eb95790e9637aa07ec0f9119a0e6c7f98f3300b602ea07cd23b248e09a407e86d1221a00dc5fa40c78e1e4e52054d00306ae45a204fc03b29c1026e1b283612361017616194b680670b0c002c001000a00cc3d487a700ba027c04d80a90f061e042b940a9806600143d387a9013600043db805d2f8e39443d0876328a1026e00280010f6a026c14680330f52027c6fd805d0f4e1edc1b480a914d2306460b859b22fe40048df831103ae44ea054c001000a00cc3d4809f1bf60da404d805d0f6e1e9c0638443062202a44d089ef0b3627b2054c001013e026c00280c7084a10ac217807901b202a401940d98dbe1c643c0830e818f000400280330f52027c6fd836913e200cc00280c7000102a63db8e512a09027e02e8033000a1e9c3d480d90136098c5938001000a026c13187b5051a017401987b70f4e1ea43b180a7013e02a417f93bf085610bc11840a9800a000404d82630f6e0954054803281b3000400287b70f6a038406c809b05ae027e53a805d813e13b404f8e83013e01740198001000a1edc72887a90ec6059c11f809b04c6095407c832d05fe2cc49df861f0c5e594c97c40f984c60954063c7b701533944051c7832a09026e00080050f6e00cc728809a813f027c1258033000a1ea4000809f1bf61ed406c805d06d2306a04fc001000a00cc3db8e5102ca026c13182551b2a26143c1887a81370944030c71d2a090176156800500021ed4030890f05ae056c0a78001000a1ed448780330f5237ec02e830480c300cc00080050f6e39443da876300c2026c74182d6813710ac128871d25f2359a030c033000200143db8e510f521d8c0b2809f01360184131842b019e359c12a81912a0a187c38d87190f063902030c001000a1edc0304063814e140c149405f867a017a030c2cf02c9017618380f8808354dc1e4403380c60ab400080330f060c1c00287b70f6a1d8c020805d015204c40308337084a0b3c05180c72bfe0d4c8918355226d031e1d088cd246e210c1a887a5018e064c133912322763c9c05a95a309d21d22133c9550e563d0c14788d9080a3d3c4698f3c832745a489e8f49016a0b74ad140c79f3e3f244aa8ee4814746048bf914d1e6613a4717833280c302a40988001000a00cc031804100ba0ab43c283070f6e1ed416b80a302aa033cc0485e100c20e84466923b018e03f4690907281fb444413391b6818f3e441338fc480c30b9c03040a9800200140198063008201743db865d01c20b3c0208001000a1edc019806300ba197418387b5068e0dfcaff80a9018e050c89d835b2355031e7cf835b1f8501763c287b506860bf2020c063055a00040198785060e00143db87b500ba029c32e804102ca028cc0482cf04ea0e846fc88cd2476099c86c911118163faa053c0a7018e0c8202ec00100660cf402e40f9a1863f8485281d7210d02a60c98fb080c7018c00080050f6a579c06c80a902aa354485240a98066000400280a90f6a579c146833701b20124b8b85d100c502a600080050f6a362c1624093a1ce45a43818e2a80c70004019835f066e01761b4870c8067000403180330e3a012447c960480833ec47cf827d1f9100ce0318443000200143db87b50ec60bc4a5b8d4700ba09546ca80a906be10ac067836f0136024c0198719281a54dc3e887890d3a5b2c07c4033851a00cc07e8041224e3fcc8bd83732bfd0dbe1af8001000a1ed4067842f0856109422182f1296e365403187b70ec60dbc34e83870ee20c042ae84b102ad0e1e0008781000a110ca5b8d9500ba351c3db87b50ec61e9424b80412cf6234ca9880f880833e5ca5b828d00662f0c07e86ff00823fca1b7c65d08861e2438c83a700650bc603184ed06be000400287b5019e10bc215876300c60a34178804501de055c365951886bf000400287b505890bc63c486df0e32579c212842b085e0c3c03c40638886000400287b70f6a1d8c178871d121e0dac3c4852700c6197421580cf28f60a1c9b985e10d3a27fc6ca802f0aba503c2c187b306a20d7c6ad83631ba6459c1868fc686c745a41868fc886bf0364199839f119a48dc92384a91e8a44e44aa91b6866703648938fb123021a147994063800200143da806285e3000400287b505ae018a173c2f11f610b4e8d58fc30a6246a2019c28d00663e5a054c4a10946161a053c0a71ec5001605480010ece00148fe93af066e1e0c16982e7243a023c5d994470f76187c14689df019e10ac21785c285a700040548767000a47f412a93af0f060b4a196c1d328a6589a190cff3026e45fa173c2552a7903f618f8b54814f3ec409e8fc680670ccc5e14005800a0004054876700661c7419b87c5245600143e2800101521d9c01983370e3a029c3c4854d0a7e1544b91865d059e0cdc38e876701fa10ac21780cf275e5cbcb89952f13f61804a0685a4814f0014054800100660cdc38e82830092018e06c95e68067001400080a90ece095405387810f0a110c3e297230b8a16f42d585510a7e15340478d4705ce0b5c067842b085e055cb138497006654bc03192ed276a503c3004157803651e2053c00500021f1414682e705ae0cb418380a70262172c0b0815730121ce489390f5230a3fcc2a7917c814f000419680a9067a001417382d7051a1f1432e80cf0856) (ReplayFast.packedGroup 6 0x1746fd8035000a1cf43da87b7011229fc04b805b084a0aac03990410a16286c2738a9a80c319743db808880bb00f401a800504a60004149805d1922197453f960f23fa02c4051824e80bb0a4c01e8035000a000432e806100ba110a030c7a7011e094c051405f920a232a02ec56500b9016e054918080b30a4c6fd80b0807b016401e8035000a0004030806700b64db405d87c50aa2017c1c4405b800a01840338059007a00d400080b719221f1406c82630ece125c0f280ad2f0e02949aa84dd264a16f428084f90a4a0054017800b04c61d9c12995e70cba024c063805b01c6460487a870101fe0aa421896470db61b9c0e28789167a0c1c07e40ff8832372207ec2a90862591c37383c7038a205413582230d0222ac34f92430bc212b2071c0e3057a3e4409a8fea81c73f2409a900281b31dbc024842d2c2d018602c803d000a00040308d8b0096579c3d49453254e05ba030c059007a00d4002825300020a4c32e8a750f52012c6488060818f10d473440bb884e36da05bc06706fa36dc13184270edd016600282c9000a00d41298001016e197404482930f6e154402c8388816f1ea49968c91106e54f433580cf013f187c28740939d3a39ac15e8e0c80c707cc9e44059867a03d201ec0010f6a32443dd80590e22001439b80350eb200f432e80630112377c1c4403d807a05ba043c82b05d50166165800480772a6cb248a9e806b00ec04f809300b2027c5a78035000a094c00087370e22358c4ba809f0076000402c8dfb010d016604f803b00b2024e24987c480b3027c5a7803b006a001412980010e6e1c4402c948925965104418801100361fdc9518c5d01ed016601a80010e22001439b8759013e2d3c01d825300b20a741c48767254e0cf43c484b51eb5016601a95e700021c4400287370eb21eec1a8809f169e00ec6c5813104a622eca208be100b205a43168093047e13dc603877d0aae15642a38c5d0a12187c323821b07124a9c976843103de20443ec8e1d0f2d024e183833d01fe0e7446492510d6e0aec049409f969e000401a803b1b160014129873d0f6a027c6ac95fd054e012caf392b10f061e04603409f80021ed401a803b1b161ea404f95e6807f213401f409f892e056c025409b8dca1e22045c36305820a84772405b813645f201dc08b006a001401d86b50116000400280350076016c3e28087013e125caff95e702c23712043c0b12bfd016e39b87bb1ac900ee0458c91006a0014129803b00b61ab4a2984cd291202bca9e861f0c66343400d964680b700ec221808b006a001400080b70f8a171405d82631f2e1d9c3c484970e360584043804b00b6068406b868281771c7448082830f12107c00886e5055102de39b87110f7605941c48d3117c25bd40b88d4708324a3c3ac403b81163244002825300021e0ca82808b006a0014000803b0f8a579c05b9571009502de19b838880771e143bf8783192204c412987370f761be40b283890bba55ec5f096f507ae10643ac84dd0a0a13d431a8e0d1d5236746bf8e991d2e00ec2b785310e1e114204fc767066e1c74594409ba36e0af4886408b806a0014000873d0f6e059403395fd05520df4131871d0092107c142405b9f623d8c7728dcd1f9900d601a800505961f1424980cf0bc2016c2218035000a0b2c3e285c505920b0c156813100023e5ca5b876701161e2427b871b010e02dc4af893d120a234404f839f1906026c18f8f62813f3ec487a80d72779021e1ac8fc480b70c1c01a800505961f142e585c505920b0c15681310002033c2f0805b067a341c05880fc80b7033c2f08079085e10ac21280010f060c1c01a800505961f142dc85cb0b8a0b2416182ad0262058c045823909ee027c26192e70022005401781c500b643d41d7903f2b1e0f6c8c3405b860e0ab409883a1119a216c02d95ff0556026ca0789eb2011016e2ec82ad02620a6cb4f84db077a0f240eb8bcb2c6217bc02d8635010e06146e3409f813e03e407e88cd19060e841ae956c816f1c043a5874709ce1ca47a6409f9f8a44348db809f22f9024e88a8e4f21cd023657e883b15f100d65a7800500021edc1648165006a023416187b70e7a094c212842b085e01e415580d9113a541490d408d80021edc00282c902ca00d43da873d169e04c41838783000237ec00282c905860ab41298425085610bc155950500b201cc25f95ff20825c1c5eb8a1b018e02ea01ac0010f6e0014164816505861ed439e8763169e0ab4129835105320a5c3d4837d085610bc03c80cf0bb213dc01a844321da0c4406c87890aae375422181310df21e2429380e501d2310404687cf0faa053c04980b7119a0e7c8c383d122e902de421874a812709cc886408d8a4e37044f2817b2e822f540eb910d205a06149f54035819e178403c829906a20b240b282c3169e0ab40988253060e1e0c3c292a301ce52c4071816d01fa4104b2b862f09ba02dc91d885b011a1f3c3ea814f006a460436890f4806b0e6c46492510126064c01a86d12dce400a0c9cfeb2216440c21d9730829f3c747a783d11e790236183807908560a64129808d107e146205bc8bf119a0e6c8c090f51fe64534799917b049200d405b86d100b6576445186d51079023614b82c905860ab491d885b029e234c93f8bcb0326075c04686d11695075e78e8eff079e))) (q (ReplayFast.packedGroup 6 0x102a09ccc03263246f4b9097c110963342097c7e9034604bc57d87df031a3dca097c7e9030e07dc7b98f6d11165f0491380e102724ea2031c7e90346086c58e8cc12f86061c31e8f77204a08f45fc403380b2086c063803f08b611c423b8d6b025e12549f184430ef2050435286591a1200cc0314141826203d406985d302822c3c58b81f30b3e129c0848b230b6a3f4cb368fd68283034c2e9818729ea4bc45fd81f7295633e44458f8103e61a8c48685291a1e16d49a7412f826203d410d8d1f163a33ec63c81870c7a07cc42598051c3a3c8c5fc87d9094a08f450c957327c6342c9da8f3e80b3031c01f80590c9a090c10d8bb117461b0c2e9858f025e2e143f487df02824f8c5ce84a70c764e84a738ba682831b0c5d180cb0b6a4f8c5d38b9d2166525409f84ea825f2014121864d0d86031c5d1813108e211dc5cc8651167e07e42da8ba700e61a8c48b405b8fd23e1c7c287df2cda506c65d4059818e00fc22d821b17622e8c55d880500b22e140d187e90fbe06248de8929125a489c4c688250ef22d8c2398b99204a08f463f8b3e80b3086c31e80c7174604c423b80f516c6601409793e3173a02042cf84a700b60164a66412f818e2e8c23b8b630262601407a847117322ec4402803f047a2cfc05881f92a8a4c9c5d38b750f5616d42d78fd10b3e2e72091c49527c504360f888bc82131a8c48b966481fb07cc35140f9970a59e459f40ed835a022a071c191270e5542070c1f1035602da06cc23d203d02ce10d845b14ce02cc9e384712445031e24a901e807f1a3c01f40c5901210fa05dc63d030e072c0fb40b78c7a516c0c381ca816b18f40c381cb26c102ce52d8aab14ce212c54940b197622e642428b3e81535e4485e83db20e1028e0428c1281373c2485682bf20dd021e0438ad0812f4b544e3409397ee0204533408b830e6062044c1872a9a4bca043cb2f090a2c3a039ca5b16c62e8c4f48ba680e33d54671406788923032030c11702c5016e346891080b316d45d3403f8d26346a01ec13d02863b7a01ac1411ec100ce68b859f1a3d00765fe859917ed003e5ba8bb10f222e9a005c00b00fe020c58b400b953600260428a48800b2e740428aba80072b8c61f4001800a002c000801d000600cc53c8d43204601b424b8155250a002400784270826098c47880ad243a2adc84140098e7e1d0436d8d8b009231cc3b796172b3201940f38109021a00243ff403380060014005801d06f601b424b815510fe01c41314003800a002c00e902300da125c0018d432bee583c3e28159084e57fc32e95e7072600f2001c0050016007424b902304a600041bd80331b16054401a829f2912558c20d84270826106432e95e7009618b4388875900063ccc8a6917b230a45d403f882b08762c42001c7bb1766054432e840301720e5422187852546177427780f1009a000c0a282bb221d000e78e8f4d1e5e3d0c0eb8f451e7a1c3c3b08002806b002c002801d006600046c5806d04a65ae4a2086db0dd2012c2b195e680670014005837b06a20074811800104c600d4201829f2912106c213841f0826579c480830700b200fc32e836b0f7600ca01fc00500160074811835106f6016413180012c2e006438e825312021dfc37c802f060e2784b1f8497026205643e284f70eb2137401f4059a29a45ec7d8918522ea02d43b08086807f0e7446688c9248e494447d893b00b21fa42f0805b00c200fc7e640619056123c95784ad22ca10ec8c9405ba3520b4c25440598fae19ac300821b209a0eac01f882b179a0acc247403fa2da466421d8950806b0004005800506f6098c38e8351003a125c811806d04a65ae4a2086e90f8a158c0ac95e70cba00d4216803d011600ca01ecf3300fe1e5a019c2cd006604fc1608fc8806b0564b5c873f11761c74b1f806d281e10c4480961713c216ccb9b81e903b208d43c28015089e081433885ff024e15f401f40339e923b947978f43016a20ac369401d800a0b2401e8033003a0014005806d000200d405c82cb084a10ac03c820b05561f143738551281e03c400a804d13a500d601e8033003a0014005806d0002098cba3905d243a394c3ca83070f061e140ff8035059610942158079019e125c8fe84f70f8a0aaca0785d9044a197406285b112da016c3408c25089a4b9c0a780591a16034c5d08fc880b30164059813f1f91016e2f685eb1bd610e402c8d0b01a62e8202cc0b309ce25ba01ec033003a002c002800100b2098c0a9803c80b301b4ba3921d018235dc09785b9007b0b2c212820b0f8900d63db87a701c2197200ec005059200740028297055a10ac16582c3085e01e4067800b000a0dec1318497070200043e285512b820004005800506f6098c1c087c50aa202e42f0849706a20c1c01a8647295e03c4b4180f9002a0134a9388cd077a0e641d740358aa2173c0918246803b0014005837b092e0b0c174400b800a002c01e80592bfa1cf476e80352c1e007202cc0050592002e02d800b007a000402c8293011237ec6c587bb0162012c60d4059800200d401e805b00b2002c002806114fd0166aff80590cb9018607680b080bb1b6c04d405b801600f401a800504a6000439e8d59054e00843da80610f6e022453a804b0e3a4ac2005c03d006a000402e8dfb00b602c453f95ff00160dd202dc03d0002) (q (ReplayFast.packedGroup 6 0x343a0b2ca870af2331a09cc1f1198239bc685405582561fa453397c102722e946578055201504e65ee818d02561fa453397c1195e3f72084c00f0212048e00f879881c702cc494401f803e0c1c0078059018e116c07180d708f247f4091813921be090c12087e92f2a03d43db87791fb2340c911413983224cb49c3813904361fa40d185bf15e62bec5838487081504e68fe879b277e18940c8932d060e1aa409c4123801e007c183805901c611e48fe878b225a48645ee8bfd0246437c121821b27c60634bf58bf68247003c00f810983224e1c084812281c7003c02c801f03224cb49c380c701c633046708ca1090e486468c810703e206c41108899111a424c677816482734e0434c97e919961b6469587b704060c52071c00f225a038a091c925043504262f09550803f01640d081f10272007c10d85d308e2042406b8695001e4864091842d161e2c8c0b78b168343016400f821b0ba611c4007912d0212035c34a921917e2300c0918bfd17ee05be40387790b223c5209cc059003e086c22d85bf00b2007c10d8471001e44b4084845b1806048c09c8bf68213016400780c708b644b400f821b01c616fc0848165963a090454f410988e2042422d80c7001e016400f821b225a038c2df8cef1116489c9f38b1d2f423382084c0c719f5038e0638bf8803f11c4007912d060e486404780c7270249ac32286992fd20fecae0816f0f524cb4057850f003e54ea02cc10900b2003c12097e901c50426007810902ca01640c89387225a2e140c9cb3f17323d545c9416588e62d8a0b0d0df04350426183805908f2003c90c816128a647f452d8ba716ea1e2c2ca8105021105860079219018e295402c8191225a4e1c9968b3b171a2db45b7812b0722121c7fa405982c205940079219092a4f8c935821b08e201645cc405b8d4e2eb455d8ba7173a174c346863d0356129c02d4189aa8e256a02ccb9d00b22e9a0b8c08309d505be0b7883512b6143c4068789062905be3db9547062905b65cc8a5b264e2dd20b2cb3f225a003a0b0c0c717450566996866b25ed05564468cee829f4e0410d412f83e2365a059c807016504264f4921f28dd018e068806281fb23bc4498b8e816707cc486406387223de202dc5150996164449a89170a6d00ce0e3807f155d003e031800f00665fa410d82450aea031c12085cd01661fa40d180fd162e2bec253818d0fbe016a07ec00f00660904bf480b303461fa412285cd0d861884031821b0ba6031c69a857508b6061c07e84a702aa4d5c494892f1266246c44a8109088611cc0a78d6b025e1a946ed87df19a1053e0f98c030b6e33fa097cd3504262434065852b02d64eac82f410981ae1de49dc821481fb5fa410d85d3048a345c65d88050fbe46f49e3892917ee16dc8f28d0f01fa33e2059c033048a1734361861d261619a41208063001e5fa410d85d3018e34d42ba845b08e211dc22180d701662cbc5878b17100a07cc253814f164616dc35e858515922b440438af30f1603ecaaf88ef11d6227c4c99391044102ce06b81870166129c09c93570cc224bc48d87790a7902ce0c385d31a2e33e440281f3109608545fb888b0b6e04ba031c0c71a3e003c01997e90436091422d8805048217349858b1d0d8619b4310806319821f7c8de93c712522fe44c785b723ce49cc8f28d191942338467d87f52fa9018ebf4821b0aea031c685863b0d4a174c122845b08e211dc67d844310962fe42db91e724e634646508ce109961fd40d694d3160100ce0198063124a2a92031c5e1016600cc55588050ba61a9400780c7153e1a549f18a9b0c76018c524912b0c9a19b4a738aa30a2a132c1038829244a299c21381f1151a06c448a4063953e2a6c25388050bc21a5422d81c7030e179c496898d00c61fa4911810903462094831877727e24a6c2609045206641a4017827a80c7116c23884771526110c0f980628167003c0198243047a02cc52441558b22129c2f097eb20be1e2c94d966d0f79053e2c886a3122e481a0a0c185257904e62538063830e179c9068214801f00cc063800f00c5042654f8a49150e488c552868d100a5242031ca5b170a2e8c2ba82452fd22e745d687e90482173425387df1576068c0c4805ba0c64ffc9d5816a801f00cc063847108ee296c5d18b9916c615d412297e90d261de45ce8bad094e003c59f80b103f209042e6930b15761b0c33481ab0c3a01645d38ac90d7a03ec5ba92ab0441016628a9816801f16dc5d3859109963b64114800e80672494019403f8b6a3322019c0c708b600fc02c821b0066193412180630272016c2398d6b0282194460194e701a6174c08485791a1e509466341418066090c9f1405b80b204e403180d30066090c10d8131018e016a09cc42d006504265fe8ba5021104be3518d0e80c700cc895866d0486016410d80c71a3e018c66093e31a1618ec7bb922517f1018e121864d0d86163c063847108ee33ec63c865117f233bc242888b0c26539c68c403380b2086c063803f08b600cc0d187e900c6034c097813908e605045878afb0fbe07cc0c68213111e4f8c4969229162d05060c3902529ea206c1a290208273018c069821b0262016e07a844327c61de402d412f80b2031c019806301a61fa40d1821b0262116c11e812f01ea11cc601932b111e24b409c8afb010e) (ReplayFast.packedGroup 6 0x222c47088e9131e107c67887f5035a11fc062882d05b21e2c1c28289082104e62218139047257fc24197ed11d6264c20f8cf10fea20b4bea878b133a349207ecca901fa2a9a0a6cb2b19525e94602414781f60b64bb640fd81fa5fb2071c7851a7236342e28d8680b311c441d803700b2342204ec0e7013901663cc842d01c620ec01b800f08b6051c0a6841f09ee302467a81f327ce11f402c889911e63c1c32e888d04365eb468f85ad07fa2ffc693414dace202dc60440e381c620ec1838037001e04e43cb8641029a13dca9f908b1855053601b800f0cb9038e20f883b100e1a2401b800f028e038cb3884f70cba33d46338b8e81c7201c3448037001e116c11c967109ee33d423d8b01189a23bc68f894f112617149bc80e328fe0ff40658d1702ce165c08c8d26828f00dc0078796813b172c04e41398856340201bc42d006d048e12c979c823b410c8c685e3231d041e23e896481bb19b43108c50807700ec06e40e383da07cc80d40d7930a0d2a069c5c52cd5033699681090cd639ea039c31f210101660668cee806f11dc22180371576016401b8b3f13a2273ca8286db08e22e6403995170472327c008841f08562dd41558b9321122d4a039c00f175e11c45cc847700e62dd40c482db092a5fc484b847b172501ce52d89d1139e541436d868929121ea46558857023a2e9c158859b070a4de4b5c89490eaa2464a40878100e5031e0ce864708e9016601b8abb006e11c45cc805903561a9c01b800f03f2201c7338baf0c821a2405b8b75291202bc08480e317261fc410d8ba708fa360c9f340b783f24b6cae34059806e11c45cc803708e205b44e789d114b6522404f8b930856086c23e91ef16a500de23b8037088500ee24e8860806f00dc01d8471161e11c402c80c7016e11dc5688af32fe2427411682db08562c1c6a1915315c1031e11c8ad0816f327c568405988e202dc23b805903122c3c7338807135a2bcca8282db0902453c626838f163a2b842e287810ba90166733800f08b60424071821b0bb62c3ca4481f1160e2c8c0d8847d0cb6069c58e858f00b102de0078b2a806f00ec238845b018e00dc06980b71936284c73395050856107c36d8c37054a33541c7934a816f11c464d8a131cce1a5c23b845b04720624a828bf1020e086c05b8cfb0ef2035a083c1871e0e04bc1bc810706da0d848ac87a719fd034e01d80c7092a201c22d8471006e11dc0c4841f07e20fbc1f695e3019651fc44588e90272048c0698bd116022faa09cc1492bc6086c7088a62824707cc73386412f4a27c4a8280b71942196c4938ca511161e9c913960f27ce325205bc5c5016500de73386410d421a5c0988c9f29124cb40578109180625fc40187f10436174c70e945b0fba02dc445888f111a24d4486892d1292179c9bc803709be14a42b4845082131ea41bb809e81c7046c9ef40c788e2003c0638d0481af035c0f896951116224491388c729b24ea41b082fa813f1ea499680af0ac619ac04f40c7818e00ec007845b03e6201c071888b2d29038e91388e901c632a4bd28b01180a33c411c97f081c7327ca448c0527ce33c2069d4e529d64b02063c03b1cce11dc238800f1a3a341451985c5100e016465497a5180a08e4a8b822d2a0a0fb40748781062902ce34e878109761f8c1484059ab2a1ea41bb403b88ee110c02c869508e2003c22d80d700762c3c5958a49211607cc40386a10b421de4301863f2d2a3c5458b888b01662c8a01dc05908e21a54293800f08b6031c55389a5134e2a4c32081f3124e196c4468aa312924de4290803a818f035c007845b018e16849d18949111a2464995866127f1031e6828927100e222c448922711d2246c4f48d250f4e583c67893e71602301442b8ca880b311dc02c844280fb191c25b405980b2292402c8471001e116c0688b1d161e2cac0f9868b00fa22344a483b3162e0ff4b7881ed1646166c71e405988e2116c02c8a9f01a62a4c0f989a7134a190434583e12a0a2a8c62780c71535034e0078aa6818f165c3598949111a4d8480d817f043602d634e969080b311c422d80d1016a1a2c063849500b2034c67c85a3076602044a48953111a21d410897d71806126c64d40d3aa7e166c2d183e11a1d016634580d108e2116c1fe85bd2de207b40c381f7111e2244446892d118e2524a5293790b3633fc513881b2b2a016465240b38166144c4be40c7816a11c467d8a25144654fc2cd85a31a32148468540b581a211c400780c701a6341451a8a3328fe224443981091a2a020405a95050d3a003c68a808108ee1e04ac687e309763c4c69286011b5e05341fc8f9b1f0902d6007845b1a52038405a8c05035a038a084c00f01a211c4682947f111623a4913880703e628cc2de96f12b2a34946549611180a2c04071d7f119e1034e068847708e2003c22d82471a0a28d451981f3100e51fca82888b1122313c3c088e910e6345404080d3035a2c0405b8ca9032e086a069ccf101a65224b078909303a163c3d382951cbd034e06897d7028e03ec655981d1925031e0078d1c80b30b6c1c8833080ab3d5466d401f95263d54546400f80b2003c063845b2432007c0918191225a4cb408490df0486090469a821b27c6174c02a86a7027205943ef80d314fa2a8c54d84730a2a2d7c0718a9281a707c40698579284a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae2103c2210436018cbe0820703224cb49c3806317ba2fac5e894c7031a11ecbce88a92949081e031865683fb119c221419d80c62f74568950b17d503d60c680f48337066c0ce41ef8b3604141c99732833b193c2de869d096217e40ce855d2cf660946a0411197be573c11740e78a5a0d3a031c27d00c6489433f80e7046a06dc117932d2b0e07bc80a86b119aa284c64d842d085e32dc61b846b0002075c088934d152507be0318235036e09f4117922503fa07ec33f867d03de19b407390150d623c84a7588350ff61fdc105932d085a1e9c907808f08ba00040eb842f040e5f1c47895052546500c0bf885504e61434b2687c712b2032c8eb858f304a264431f8c3c840f018c80a827d0d6208d40db822f085a483c22e800103ae489433f932d040e0e94088912113e1044611a81b7045e0444912867f106a1e9c047932d29d607f40fd90152a2e0bbca8294b12ef1081e031901504fa1ac411a81b7045e10b4907845d0002075c91280fd022a19fc41a87a70f16039c0478a0919d2336c6708233100e081c10d42858a1a256213ec063202a088c3588063046a405421681f301ce06dc13d92b9074a489432a866d08f611fcaff8a3b14721b3c13a809684f720ec67a4275aaba086a139d63d13c2014c9c9411983ae0852073c42700c7039c059811903220234031426b88e609662358000811b4cb40464063816604640c8806301ce4e1c41a820f045219043d3825919aa33fc98d859b25ad096671a950b0b3633a2114ca932a162a32107c191270e553a0e0c61f0fee4a7a062c2050189046610780630c821ac441d8119030a11ac0008473088608a40e080f5111e221498d8cf48453046410786b108d65fd4000420f80c602cc95c81c1039b11ac41d86410d161ac468481f31c6a422c36784cf0b46166c68f821b2bce345c69387570c8e31ea0e0c0e70d621972031c0b300c6538c0ddc191265903d62338c3880c706ec07380b300c60644046d3871e4220d43fb87a709720f044d18c3b285d018e07386b109aa02cc04681bb107611ac57a89b113660004239844301a207040e680f500c5073623981ff0d561254031829529e1018e24a8062838311ac10d8a510fbe2fb20ddcb0f29c602cc0c881bb0d6211740009387160e4cb41d2822908ad06ee0598afa81cf02cc073810b84724b540c88e67265a53949c38f21213a53ac21895510fee042cac39529109255ac3758bce81cf02cc345823901ce0464a718641030a06ec9b191e529fa35dca7881a908b6110c08581cd11062214446894b03ee4de4065858f02d6543c56097f6837708e4087883b0376542c11141bb8d62335c675846b03e638d400086cf0b2e164c0eb821b19ba0964671411981664ae2073c23901661a2c35881c11b4e49cc24b81ef08b6075c21295e729c64ae40c293db041e01dc446894926f2163c0b580e7067e262c80682bb2025043e2dc81190c6206ec0874119823249a461642698fea1224bee42678f0a17e4c1287e10fc619ec7958d1307d50966258978e849f5e3c258886a84971d4c6004249806e1b7413c87831ce908767da865f043a2f0a116c65f043b0c742f18f94816710ac11680b3043a419417681ff29f2107ca2980370d62092441d95e70cba33d41f1868706921e1468f4249816608b4a2994e2845b10ac1164231806e5afca1793bf23fa0f9c1f2861f0ace17f42ff878300fa56fa116c0b3083e04e411680372d7e1a2c358883b049208c4125942f2fa24efc51691fd07c60f9c1f282f30c3e03ec3d3856702521e0c000834f103217f4627821b049e2074a6e424f992a2a346178cdb07260fa2125cc59195a33d4555828b035a0e4c03f868726e252a47928d1f0b1e166c68b87851a4e480c9dd9612849304e46198c59190a32b467a828b08da5dba118c03729f908b605980372d7e0f1ca71807929fa50bcbe893bf145a47f41f183e707ca5dfc30f80fb0f4e159c3828783069e032c40c8c4f0bfa086c5708a491646002c2cd853a81bb08e48f380dd29f102ce01b83c70d161ac403c841f044a53f4000881d08ca2c3c61b8cd5142a284c54993710d0e5414a6e858f19f602cc10d4229960e11ec5794225806e1ac4000883b08ca3422111c83b1a11088601b86b10425087601b86b1042b3644000421388ca0002019c13100650676251819c830358ac0c04205806e36a20f6c00f1ad107a601b8cf683cf19bc2bd403186fa00c20ecc0370801075e01b84788397155c68341c5806e5aaa0d3c47f17cd05ee011817a83430ab4332419d98ea147a0cbc2b917dd062601b8aca82df11ac1ee416d96ae2d620b2c7133055053615c8684828f1a6417141399a860a8c0df93b6825b11b400040c588c2000202cc00f09ed00de01b800f00b2031469740fd8f0a03ac2e28e5c818b016401b800f08b611c423b84f7088634140f980fd180a1214096865d01a233bcbed888b1952489c4748a21043a03140a38d24825b003c02c80fd006e13dc23b8443085a003c2388d05180a12140f98697100a116c595814d109631fc905821b113205fc44688eb131251fc49380c50636347418688250b5a1a741fe87d91a4a4b0468a86370996107c6788e6d025903f6007805908e2341423b803709ee201409c865d085a11dc221800f08e234140f98697100a116c59580fd171e) (q (ReplayFast.packedGroup 6 0x4e04974844f0b6a34ac69682ed025603ac23594e90526190c54d40eb842e04ac23582931491035e23996bf28a60494a8280d70c561e0c13897e90b8233b206bc1252a0a125c315878304e22e6c12340d38c9227840c185ff261e066446a91d8819b096495c4043885a00dc35882150856010c20f801f01ea018c358809f29c601d601b880f024a58649df91fd2d7e031424b86330c5e1fec3fb8d13048e4a8c13c834f02a2056c03a409f806e0bb4832967307ce0f941f192c10c020d241a386470395010e01b86b1042a10ac20f8037003e03d403186b11076000440e8817103e010c04f8641003e03d410580372d7e03344078e672c3254143f1878304f2463c8a491d1223a0d6c1578c1a819b07c434586b10d4209ecaff95e71476347c1458487260e4cd499f858f0b2622843078d270cc625ec2899145228e1e8c3f092a2808700dc021809f848e125a02ad6bf2c01010e01b90652ce60f9c1f283e30c024b04b4f95250e36191cb6a401f80aa010c403846503e6007c07a806313ae27645ee80cd0cae06449c3809f17d62f440e191f6819b0154021801f01ad0156110804380c62fc400fc01f01ea034c06681190246062c7aa827b1416282404f8c9500864f645464043819a04640c58f5501a6282450580f504f6027c64a8481003e048c075880703e21a2c0dc80550c7e167402186b30c22251c9f69343244e144c27d91dd2871062e00f80d3019a046409180eb08ca07c4659847d27ce06c444c8043111a015499581b9150d048e6608f5519c1046621380eb819a03d407581191eaa2c1c5058a0904f6279c04f84811929046606680d301d6007c95c89fd196633045008afb08fa06c447980430b26015429084fa81d7033441d80d3003e1ac450194e32572347c71a89e7039a164c2ce84810cba349c68b96bd2bfd033606981f1003e03d40758223196e33ec0668a0308d6326c66a848703624dec021889919f222340dc932b152503ae06981f1044632dc5878a03049d034e21680370d62084c112801f083e33ec58780f50c8206ac5098a1519aa042464d8487260e010c2c98cf90a4233fa038c0711985007e03180f50d3a062c35680d30322421409180eb003e1a2c3588119270e1e145098cb719aa4cb464d909317922c3c9138ca3128e329a0c5c223024703ac069801f01ea1ac440381190f0a048cc14818b03224cb49c3819b031e282464a8ca30f96336a0cdc9fd191a328c3e580548317201c95c818f084e09ea091c0d301d6201c00f80f50246064499693870316063c2378b0683171194031868b15f610f4646920b0f9605fca8c80548247034c00f92b9039a538a075c06317e2034c00f813101ea018c34580eb0cae275c4ec86ad032204249c3819b17a2531c5f58bf708f6048c4b940eb81a6035e031865714060672069c01f006e1ac4000806301ea1a2c10a883b08ca284c50a8d0917e2107c0848cd51936099c5e4944919f1007e06981fd00c6035c0c89387150e007c53340d78d621974069c6b103fa04640c5823f01d61e142e2978f01a63634b5689e101ad062e0c581fd041a1ac45438a490cba280c114420d8d6204643c280f50d3a1714075978f01a6397cb81856109621e2c28981f1041a32dc1118b0f270e093e320972919a90836345820d270e13ec02a863f0b2e4fbc2b8420d90761ac43cb8d272572345c2cb8e3483fb07f4358803700021194549420b8b8a00dc9fa87852f1e09b43e38b5b09624bd20fec6b1006e000407a821508ca03acb12824f138a027c111418b80c6299c031818b006e075c07585c50f0a397c0fe819d17e107f69c386568317018c358818a80ab015465d411583fa000207ac20b043604540c6803b0c721a2c35887df08d617a4000893308e6225407a84428417086c08a806318061b3a08ac063041a04545ee803b041647f43c587a704df181c6634211806e1e1a106c115196e00ec08a820b041a018c0c8932d024a4e1c10d843d2b7232344fe84fb0f962ee2106c06317b9082e95c8115885a00ec10d86390d160454106820b15f508363588063007604c41238037092d082e916820b25d620740c380e1027604ba105c94b110a25244468947244e07c40c381ab27525f2410641158d62018c10d820b17ba00dc000865712c20452105c06317ba1ac40318037031700042328bf0807700ec10d820b03e21b3c0c5803b150d082e0318a668077086c105826f0436082c0c6803b00c65efca52893311be084411f842f092e116c23983df0886096c5dd421180c600ec108865684df07c4367420b831600ec0318bdd04162584a29827d047e09bc6598487191909f601d821192c2062caa8420b83164ae20deca8d266a29fa0c5c03b043610b401b86b100020f1c0de896128a601e49df87f1022a07c435880010316081e5798ae1267e2c1a08ac11500c61a2c56894a7103a4d120dec0370d62000403194e30316195a08ac06317d5031601b83b48077086c01d80c5022a07c43678cb6831720749894115843600ec0628037085a1ac4000881d26262c3a062c06317e100ee10382210436082c0c8932d270e07cc31c85d30d161ac43508465100e1b3c00085bf150e03140de8cb3191a075c57d93e70362041c98382e105be045444c9227278632ec4468877128e062cbe6859700760842105c1f30d9e) (ReplayFast.packedGroup 6 0x408cac2400d808607b4239800d05da113c021808d014a107cab183b9082611cc17683830b665afc5a3805b0f06004421088cf1b5a03c2052c0a508e60034176844f2d7e010c0468431076e0f8c1a38349018602e43c2878310322f14093944128d9030e1c48783168d0296239800d05da549c8958042801b0034021823d29ed0036006803988e65c9c021400d80860234006841f084e4c5401c8ae116a62eec61389e718b2123460d4039801a029406180cd0202107c5ee8043084e107c239803900c9040602181f1262a107c0698cd1191a123463680390435034e34b846b099d033606180a5001a299c20f80cd0072010a066c21b24464c4a061c0a5001a010c98a841f14b62cfc061821b2702163c5ba81ab00fe0e4c080814b10de489ca1e8bb0818706ac9698b84814b11cc021800d083e109c55d803900ca2bea01cc4270d5202342ec86450d324e0497492f70b6a02b4614803880cb086c0d194168073023423986992702285c0418cec801b010ca7b8243011a00340328039014a086c322869927024ba497b85b514ae030c53a80c5977606aca6c889b110a0eec61e40c382322902052cb5315c231b45dd4065808653dc121808d08621aa423980650436176432286992702034cb1792e925ee33b405680838f762562032c04329ee090c046843108e6020c03283f307ea0f8c987844f25ee0cdc056818f00fe05c40c38eff103e3c0a032c083008653dc00685e1018a090c04684310272063c03f806512b203340cd81870392220c3a694ad0bce02945d24065854a35646b182a30e7e1f1406180110d7201920cdc47312b2033463e81719c8605c20c7ca5b14ce061c31e81f12676220491381bc8107010ca7b800d0bc20314121808d086211cc5248abb15e60e4c04183f307ea0f8c9f8844f066a063a041c04329ee090c0068ad10bc2292457981010726023421881390106358c6a18ff91de20afc7f4418fa8323ed4104881d2089020e04685e129ee010c1218431001a04e44ac80cd18fa2924239808307262bca041cf3502e22b54041848715fd05c6799881d1e7504e60628243011a11cc4619787271a52342e3864b019a48141a3834f0f8a0bd42628506819b11ccb5f92f70a721d3c3a9866d261e0edc69940c5a3f617043c2869b10ce1f0c5ad876b1a6d030e1cb8d4880ab1524419400d808653dc121808d086211ccb5f880f277e586402a80c50c3e1fc43fd87f7001a049490c92e92a0a4a8c13c834f19da032cb59948d04360334061811916722eea08ccabf15b64f4c56e40cd819a04640c3807f1df23bf41578efa82332b440f88206819b292459c8a66801b53dc9df87f70ff61fc4317861f0086090c0468431101e031423980552c3220d4b5f812524324ba4a82879b254609e4676834f01ce086cb59948d00a2003452b85c70a1100364ac970d18fa1ee40ec83a314b6033459b863d00fe0744006888116d623840c78b8b171903365568ab315622ad452781708187290459c8a5e814b20742df409fa5f24efa044c6df078101a63e9961c80cb01d44ac95f100ca01a4052405b85da4f741c187ab024d010e23980c302320334021805b0232030c34b847305da113c0ff94f9202a0234218809f07c6086c1a380cb19e231545958aa7035a061c03f8089103a4f4202dc119018611cc02d80cd883e033202dc0c319e2023402d95e70086023409c819b0186016caff8d7709120a2c9948aa68337030c02d8d2e81d7166c9b840c38086018c08c404388e6016c06182ed008613dc227819b019a027c1f1821b068e032c075419b88e6016c02184f7085a0332061c05b011a11cc02180c32bce00040e5841f180a57fc0f88d2f18a633c2061cbaf0087046402d80c30086195a08cc05b09ed03360e580008187016c23980cd09ed02ce5638489158501d676e90dc80b702344b0805b202a35dc2188231277e016c4b0808d202a10c4239942f07c607fc4078bd903ea28b46bb81b90fee189441a96bf0d5a176c06187a71a261e1462788f1069e002c4ac80cb0f72003403a80b3172a2a9a03acbaf14b62dd45d3868903dd016e9df87f70ff61fc4317861f101e20d44b0847300aa5afc046807505da1ec43d6865318e2125c0478e2304f210b404f821101960464a92821b02be1dd4b2980eb167e016c5d140eb81ea301459c8b2a80eb2584239808d00ea125c11f80ea81a70fcc1fa83e3261e4b0203ac075277e1fdc3fd896108e65afc0468125092e4a8c12381df085a034a03ac961011a066c21680748337258404684730862238c3f48961011a10c410d93bf0fe211cc24b81df033603d45a981cd9726296c59f892b16e9072e2358ccc837331540318b52833b315407a8b5283372ebca0a8ccc80ab009c00d8013004601520c7c28b081d062e04d82bd05763c4208cc8191b6e5962069d76103824c3c9e6801501ce5d6c06940eb886201d6a298074811b023406797e90d3203ac217842b084a11cca9597df089e0bb459f8abb1726296c5ba81b11792226c06bd2f7110a0eec5ce408d81d610bc06784f701ae10bc215880f011903ae075842f00f210ac21280cf08e6125c13586450d325fa4a959381047a113c17692f725d216d46958d2d0256299c2358292811b042c04640eb842e10bc03c842b084a033c23982590c8a1a64bf4952b25ee))) (q (ReplayFast.packedGroup 6 0x315c0848c18819302c4059c00d003d02c65d780b100f210ac067840300e2071c0068b99074a13dc0c895331e4220d4996861f0ff61fdc3cd8b750b8611ec89090b72a0a4a8c24a82711ce902c6038803f149a26d44db81ad0806071c34494a91692222400695050862092c12440a595ae109c60f4071807e0034038801f014a10bc59540a580e2007c62a4087884e30ba038cabb00ab10bc5a9404b8c822eba01fc0d70162029400786a9055a003434b80b3007e107c213807101a607cc232808700fe4d640bf81870436191434c9381028e389c3fc89e118d201540254087883e034c23281ed084e003c3548afb010e01940648e910c8a1a649c0829f053a03fc97b85b509b5034e213841f03da034a038c69714922a4c0f68aab150e1834533403f81621a5c06b80a5001e003401f807101ce07cc23281ed01d601fc9ac817f030e086c322869927025e0494485e507ea01540c0804b809633b2075c465085a003c15680eb15a22c1c0868b1d01e2407a075c80708ca07cc5848ad327ce041c44c82d9111a51fc99580cb2a3a2c7a073c071001a029405880d7007e10b40f68b0f1a1233545f894a70916508c636889b0436221434c83bb25ee33e2038c00d014a02c406b803f152607b45338465085a1a5c007800d15122924636920b29b2086c0bf88992512223447583f511b900fe34b800f055a10c412180e701d61194a5f90df2f2a07b410d87e9007e01c45f58bdd2f82531c206818d0c1624c2038c4652192048c3ef810d196500fe60485d30b1e201c23281f30d2e003c03890c9123e1f7c01f40eba97e07b466a8d09196e2fc467d846b0219039e121800f1526119486f87e924464322059c0b10d2e035c052800f0d520ab400680b3083e109c07381f308ca07b4075810100fe4d640bf81870436191434c9381028e389c37687f913c239d4634804b8f76012a080c465001e021c579839322f503ae5248aab14fe2a1c533848d13cd039e0078a9301ce49ac0328cb681cf08f4069cb0f17e207c40698cb68167035c05880a5001a039c075810108ca07cc34b800f0d520ab40068497047a02cc088807f26b205fc0c3821b0bb2191434c93812f024a24b1785e507ea01540c091f51e86175c64b4111885a2c1a059c23d08ca07cc2168697001e1aa4156800d01e202cc03f81ad26b2022c0bf821b25121764322869927025e041fa87e32c5e01540c091f51e8611fc5e940b395a62b0c05981108203003c24b823d19aa040464d8111855a052a080cbf30bae3272075c0e715262a34232842d001e03ac8bd8101043603b452440eb88fe11ec54040e7801e0ab4075843081af02943fe80d7055a003c07340f188ca11f49f3917b11322234475947f11ba04fc09a82771e8621f47fe40d781ae0294896800f001a04941249505004a005c12882552c4a03c43c283488203003c74886a9055a19149c097812c5e44dc15a8f4309f2230a07cc00f092d035e15680a50187040421840b1814a003406180b1085a107c5c98b9914b62aec5d8847f035a07b459f91ef1a76086c44d869901ad02c606180a5001e1aa4156800d03da04442188b851732296c55d80b108be03e403f80c91e86086c20d86450d3231a2088c42717322e145c98bb1167e1fd45754101801e03ae12184968187029400782ad0186039e24b82431c92033620f800f2432056499687a9015e023c40583772a7a187c3fd8109254609e497487bf069e0d240738165009a00545a081d8818703ac00680a5020244b412481250186033408895048187107c15680cd01860a2c23d813881d700340528101138609240754101801e1aa41568a030862193489590df0cce086c3f4962f1c762e145cc87df225e461c080845f124504461c9899a81d72704a8240a5801a03ac08c80a5083e109c3fe865d1a0a07cc59580d31999029608c80eb014a0ab4006818b0222063e01b816f84263412088c4310136125404bcd052a2633346788a35146634bc9a887f5081a23b457581a911b63014115816f0222025a0c5c11901d60294006818b006e10b40008497048e215c0478465103a2c3466994dd0212086a0c5c1bb014904665d780eb801a007c082800d003e13dc00680a5023210b401b801f092e091c42b86891726296c55d80eb174d04660dd801f09ed04463368274814b0034052841f084e044408c818b092a280c32e95ff1a0a07cc1c990a70906333c0698b2c8317044420f809a823300340528baf0223007c082c7fd09ed02960068119014a125401b8ca9020a063c32e4105855a10c40c89619106a3c843d3861f0c66023c0c58a8b140a339c1c99505020a590c96a909d29ca0444a018273050a21520c5d533269a2a445428c80814b003408c80a501360924000818b0cba57fc0c7c39319e20ab414581710271062e2328a0f142254120b8c489169902961568a5917222dcc052814b85160e4c09cd12910d235646a1914f23160dc47fa4119801a007c08c803709ee0644a9988350f422dd45c98b992a86068208cc497001a007c15684f70232092406180cd1cc60a2c5cc847b14ba44a208cc2ad0862064411a8f210fe20732080cb6908be2d9a066c9f313725412061c9bf137a5412052cb9116e611ec5cb409b800202362358cb480b7483c5bd40398136062c78282c120f5003601c800c8087) (q (ReplayFast.packedGroup 6 0xc347c440ef81aa023c002844304a2094c12b89dd04b6125441740ed871e57fa06aca09011e003c0628a3280530014221825504a200a400b825722ee43c41e9819f1271023e06a80050886023c073c4690001035600284430de209541288017004a1b8ca5b832b01da1e22047c00508861bc412a82510dc6023c1958789264608544dd408f800a110c12a8251002e009407794b6805719aca7d4027920209fc027834c804310bc1514019800a023c00c84a30dde1bcc01586f70942009c370802101aa28d441d8a3b2dde512c6898e770f1247f46e880e681ab0b9406a85bb001e1bcc37087e50dde03c44e88005088609143c4846d084503c606a85bb144a023c2da8bb30f5627cc9c78237304e274410d89a7143e26bc00284430722312a076d32301dd035651a80050886023c24f801909461bbc25080270dc220ec5188a3b2dde25f4a2589a7143e03cc512878901aa3ab2075c93922ee0f4c87840e7800a110c00c86e1069a154c18a40e3867a4e0a06ec07102c5020631d81ad030e0204a2240d786725192069c30b1ed6178c7d440cd86460c5c81c85e322a103160028443018a007c4b0841f084e032423392b881931a2c03186572572538c3208140818b1ac408240c39b763d9a04bc901012d02ce7bc8f7d063a3dd2058c38f21ee438c1b390d6814f1f7c5c240a588d2118c5bd40a3a6e61714b4987c70eaa50d204ed57f255a0caa04bc4293019023691f83fe81174dcc51f4087b00e55541634003800629da042c69d030501c608d8c4280d720740004065999a1f7c694406196f2122c59a405b99622f6c2438c8a80ab2d340b8847f193100fe407883f08a900361118d04800b003401f8005019e10942158079085e5fa402d801f00aa042c6828b2b19e24c0c6974055803e341402a8b2a80b75fa40c9810b09ed015667886091809001601f80050097091407c40058096579c0068005003e063c01f800d000a012c03282390d2e007c02a81f3100e016c21390e92b0649cc5958d532bfe03f46668d2f1466349468e81852a2e027468a808500d5016e006803f000a012c0328055100e07cc00f808d04721a5c02d8061160a32c45028a0719e606149af810f013a339c0718cd919be02140358c9323ce03740d480a3043501ae2c8864309061e444cb93310c2a22040e74061900e07cc01f823925aa01ac0d6807124c6479c08b81bf010e27e466780dd2962069c10d8061110218f40c39368810f3084981821b146e0372038caf10386333c4c3810f11ca33144ca826880d707cc57c8b2d0386103453d8af080ab003402a800480cb007c0c78697003e01540328427165634bc666860d1809019602a8807003e023434b805b00ca01ac5828cb117d21834679406b80d601c45bf8bda80e306b4b11860927ce333c083856d11360b643c588e518ca0e12035caf9159e35745964065900e29945788065160a32c44f38be880cb07cc0e18bdb18a6333a02dc80703e6007c04d8495011a025ca898cf1081257fa02ac01f1a09012e006804b03721ff444b404b809600dc0068005003e05ba025ca0303224cb40068005003e33c40068005003e023468281f3100e33340e18ca8800b00fc02a803729fa13dc02a841f001a225c216803700ca00044108baf007e399c4e78abb17262cfc0258b3727ce226c9138885128e074435980050b1e28bca82405589ee392427b800d084e015401f823f00ca01aca7781b7244a08bc336867d03f6398c02d89f517260e946408b7480d701942138b93032201545c28b3f100e117c0fc81c3265a2dd2032c00d173100fe038803f019e4e04217807908561094053808b001a02cc66a926b047a2c1c67a8beb0d2e183201fc0a7007e019420f8c2e80cb00fc038808b014e003461b806508ca021c9c0926b047a1a6432285d9038e003c3548a750862171c2da85c1015a285c6958ced139a0a4cb5a806b1aae1cea043c08b00e200fc00680a7186e119403281c70436068c0c385bf001e1fa482c81ed2f810196032842d083e2b62032c00f00ca437c5704065814a021c03240a780e2029c0679381085e01e421584030116003c006952b016602c422e83a5232211fc23e926b047a3022058cb0f1a125f7c6378bf0814f022c038803f0162029c061842d0192086c06693810d321914069847f14ea1afc2e3823d0189034e34c8645085a003c53b86bf047a03c45de40cd885a2b82064c0ed15c1030e201843102c2309c79c8c58814f01c401f912d1776030c05381c70162022c038800f007e11f4636821b24d603c453a40a780e244b404580b103e6003c01f80c3085a290455f846527ce2264446947f2656486406680cb15b604ac2e080a6818701c420180c28163003401f8c368117022c05880710116033c217807908561094007800d2a562e64935823d299e2cfa059c6450d3221242e185d9001e1aa489681911e4220d40e086cb0c521a043b481e70a7e4be42a08271069d022e01f8b5280e300fc038808b18aa1094678408b816601c401f808b16a210945c8408b80e2022c058c4251725022e038803f168a107c501888880e301c401f800d01620324045842b00f2341498183a51a5e02342018191265a000424a9533216e11ec654408b835a100c61a889708ca022c10d80d3000200dc24a83ad0ca9034e4ed847f08f6) (ReplayFast.packedGroup 6 0x5c6183963a82df0c1c6ca416b860e502a0b2c3071201058618390fa82bb0c1c9644159860e09920a6c307247d052e1838c5a828f0c1c93a4141860e0a1a09cc30705010496183828282470c1c13f411d860e1e2208cc307060102fe48981c513521a7405f4117a75e0e1208ac005088617fc07b411387e60fd42ff40e78856033c03c83071996039a07bc21b01a703dc0698323064a3f547ec85e31ee104465908a19062e426480885e32141033658180cd28320eac186903b0bc64592069c11d065e3ed2066c0cd01a63ed2087c04b2bcd03dea0c83ab064e41548dc85e3239d03c65ed8ccf091632c2064c005088603c40028443092a03245418108819303dc01b800f08b6008408084f701920614595410d89ee06143cb40f7806e00840028443092a03da084c00523fa514c3cd830081ef298496489408033006408440ed803225c2074c0192a79039600c8e008173006450640b18032541204ac0190129029e00c96fe81430064259409b80324bb204cc0190d55025e00c883e812300649af408380321442038c01925f1019e00c86f8805b006401640658032171434e85d92d75016e2368ae1187a1c7c6234021885e006402d80210b8a10b400b80650c9254143c08e330f8d008612080212bcd016e02d8065848200840ce405b803208fc0028ac50c920904010842d084e005c02d8065284e476c1199537112e17fc0c181e1032a5874335866d08b2038c0b180c100e2074a032c0190c9210b400b84270482008411f801501320664177940300ca225a02dc0190c9200142168c63002e090411f844300ce0cacabf80bd14da301c57680f704ca351417780512a1a016c2ff8179261d019e3248005085a318c11f8067000a110c54180f714c1019e00281d70482008411f80990332500c032d3bf2bcd016e0108897018a026c5a8403f803200fa011c30b1e310086213842d00320ab411f80050886005c087901500ce00843569453277e203c8fe87a7092e1fdc03280b10106028404881e1107e213c9e680232ba6025c011862504820014221815d02f603dc3e389632ec21bac02d821b21e203d405340a1803208fc08790150042514c9df91fd0f4e02c400282ad092e01943fb861f002e541473180670142110a058c633002a02646ff95810992500a041c019000a08fc156810f202a0084a2991fd0f4e125c03293bf0fee187c00b95051cc6019c221808301432564a0187110f72587418a851d10da03dc71981a4810700640028443047e0ab480a945323fa1e9c24b806504b602c49df87f70c4a203c3568017012220fc42793cd0046574c0418097822e0c52041c1e1000a110c576817b2ec224e410d818d16e9019613f8dff03110086120802100870014080811509ed00ee13d8cf08043020c0338241055a08fc0028443012e00ec5628aed0042019460a83c100da45dc02180b904ca24e4b9c90f107a60402021c083012e00142218067055a00ec0108241008501b602e971a80cb08fc0028ac504820ab422189591396010e1c180e4804300146038db705525104010805d02a61f0201dc2ad047e171405081690076408c03694410f8900ee11f85c5014205a404b80e90106019c00b8241055a0014221813109ee03941c2807100864ddc3f4803b00ca43c2072c1012bfe096c05840a1812e043c0418067002e0ab411f80910142272c01080e501da001422187b50291039600c80e52612177c0748091107e171400295f1021a1f1c222817a81db0ab405085c50f8a5cec00c85c5055a019c04880970142272c01087c50706005c0729309036a177c12086db26ce1cd40f586351b2657fa010c0211b6e0e2204bc08300ce0442041c067055a08fc0028443012e009a033c06711c501860308b8680cf043c2248441088e005c156823f000a019ca2982f705f204340768429022605a42e28c07010604644ac87b90715046601894410f7d020e156808300ba0aa2089c019055a054ca10811306fe1f1472a87c30e221e244f285df188103b600c801704820ab411f8005088604c456f816b02c65084089837f01061efc07692e32e7207546a2810109ee00ec12d80652a91020e1568901010503b615680050f7e4b8cb9c80ed0201043600c81e102f9019e08782ad047e00142218aef1cc204640338d9502ce1edc53040ed800a110c12d8d6f2a920f4c60e4067847e0014156811915be39842238241088647f409181d3002603040b381630b7217143dd81e103d60ceca1395f10bfe086c34f806701da0432091c2ad000a398422187bf290e0404aff830104b603044e4411981ae02f46fd8fb914d6543a087c00503ae043a08bc7b702cd04460028443047e578a087c241000a110c052c00108da0292082c1051ae5019601b800f00c904367388e791b7d042e34e95370c01041ea788ea5044e4792082c30d1c0901ee03d88b282034ae466640ff9af2380c18f8e4a813f006400b8a8f013d03f600297f9002600dc547830281f30d6c0a640f3800a110c078c495029103be24a8a6081ab00140eb408f892a00a60028ae4804b0954128962504b9005e4fe800508861bd412a825104a61b8c12b80d5002e3e4c4bc80f1080a0f443f394b5225d005e077808f0dea005c01286e3085e033c3f38029114e5b9454b40f184aa094412982571f2625e420290d721aa)))) (q (q (ReplayFast.packedGroup 6 0x140b280a5044602cc01887b5035e2562059c0a1000a01e40b28767014a02b411180bb0416292c0da801b0182045c24b80011b42079405940bba3fa0402059c0b31f2d02e60fd86df23b102de00280d31b4a0452059c39501663e3415f8ee281670ca47f481331e350296056954e8137001411180a50316026a052c00504460292057c02704c502b60568425170a0284098800b000a5ff411180d1184e0e542368fb0815b001411180c5025a2e0a050ca870096008410781008137088c096899880ab100c02a409983f20012046c08d0115024e0cd800480d3105c034408184ae1f44033401dadd6142c3a9809a801702040e3801d0d3617049918a5b000a4bdc0a780d908da4e0453380e10016033c53a4081803a1a6c991912b1491015e5f28f1a803b03648fd801d0262170428d869b27021aec2d4861d110d007600e81310d36170435d91fb0c9a00140a7805708da03440408ad1012625fc05d40818b821a6c35d864d00ae001400e808103e233bc081888b244e584410c81b1160d007600e869b0b821aec8fd86370c9a015c59f808102062ec45c98b9d0fea06c4245821e8103020434d912b00ae33a2040c01d0d36170404c8ba90d2e07c4002912b25ee053c2368b250102344204ccba7284622640aa800480af109420f8056803b4c8c974864d0c3e00745248005277e44b40578b0f15a24c9c579401da6464ba430f801d000a4efc89680af1526299c05b8a7e803b001499192e90c3e1a6c97b92190b82003c0a793bf225a02bc095801d167e2e6405b8b74803b32fc348818708da04bc00e900080b71e04058405780b62e1434d930b0b82053c02d800500ae1a6c00785e10346407c97b824d08d21b048168eff04b62aba02dc0050d361704007932325ee4e040d187e90436016c2338eca80b702b4236805b030e2bea02dd0531dfd015e2e089e100ae08ec2af89ab0f8d015e4f0820702ca157a01ec135007a3d7c0a18fde807b04f4bc44035806a015c2da800f000a06049c081cd0436187426c84d129ce591412185890eda08540099575098200f2028c05b16a500f6bfe87c7023a1c7438c8bc3300a3ed411683aa806b015c2da9219001e00140c097fd2702073410d861d09b21344a7396452536090c02885890f160854009957502ae00f408a80350fb205ec20f8a5b08da0264b9597a9154102664028a67262615b452140518b6a1ed408c403d8132014201ac03501be00f409b8ef080af16d43d58057023100d609d8034813b027405983231b61015e08d8057000a01443b387ab01421c44a36409d81664294194906e80a3003cabf809d2ffa014472640a18b6a16a408e87c281331d9c388811c812f0f140ec405781821eac2da80570f8606d40d940578b6a1eac04c811b0242030447a82f9012e015c08e85b50f561f0a04cc71d0425015e12a87ef0d362d8428d862309ae1c742ae80e500ae02e204bc255009e5c3c04b869b0132028492a80a68233162c2c4861d28d100f601e890301bd03f64aa88b9127a1cac380981a8093067c2128147092a03f401b81c905a204a40d080490026003c390940d151e081404f8459023207d41bf87be83eb058c11f410d8446003c0864129892a04a201ec9030079067622c8204825304a401b8b5d033904a601b81c901fa06840248cfd04125a8410287cf0e4249bc3f68013033e027c0948459001e074c16887c506fe08fa094c0370462186c04580ce81fb06840248013002200dc0c981c9033e19b433e867f01fa518467e87cd04121574b2087b70b8a16ac0fa8239001e0b0c1c28129047f2dc432e4239801e54bc10241f5806e07d43f440fd8472111c07e4239806e072424a980c83cf0b3c0f34237817e5ff2119c233118108d6224818484675184953844913c9085e2f887e8826f04f409b8ee2827704ec10b40359fee051401a40a98152148c81242318a9a4b42023c0471c8e4392117d07921720f448684135a1563e0c09a8fe4844f37846d983cf1bd906f601b8441037908966f08de9063e35c2111c00f044600dc6664223806e2e1406a8227044a088c01b91fd0f161e9c117826f150d08be01b80c50042553a114c7811c665002113c00f006e0402112c03700c62e12111c03717b908860388f20842f240c7fb81331f6d08563b6811881cf039c00242138e2e1f02108d17b1f860c348b1418b83165f4205fc307017d045e1838116841b0c1c423420b860e2df2104c30723b5009e1838026840f0c1caa9406d860e01b2046c3070119028e18380a281170c1c045409d860e0272002c00508850176183805c84070c1c9224031860e00c20ffc30714d9001e183800683fb0c1cb6641fb860e5c4a0fcc3071bc507d61838d9e83e70c1c48940e5860e03920f7c307258d07b61838d4083d30c1c66541d3860e074a0f3c3071299075e1838aec83a30c1c59941cf860e301a0e6c30716c90626183818883970c1cc1041c9860e255a0e1c307040506fe18389d4837b0c1c4a141bb860e21120dcc3071b0106de1839420836b0c1cb1341ad860e2d0a0d5c3072ead06a61839714834f0c1c97141a5860e5d1a0d0c3072ff1067e18392ba833b0c1c0f4419b860e4a920c9c30726e5063e1839556831b0c1ca1a418b860e5dfa0c2c3072ec50606183877082fb0c1ca09417b860e323a0bcc3072c09) (q (ReplayFast.packedGroup 6 0x24ca9b9539281a1f34af18447014e004401686af10f208c44c18223001e116c27b87970cba034436b8f79028a4d4a016c495000a088c0078127005a10c4062803b1b46579a016c495001e00b4164823e805b003c1c587b7007a1972008c0052d4217144c1816702e606940b7841d0f8a0b54218400787ee49fc3f48195000e011c38987e70dd60664846801703be03542ec940f042e0014213842f182a004417b802d012a4dd43dd8d6c800f0fdc3f480d50332503c0028021084e10bc0f9800702d60bdc1548382808f03541fb87e90332005c0f081df01ba07542ec940f042e001400c8049084e10bcb18801105ee00b402386352f1a01bc4ac8b7114e9011e69f95e880230044411978d008e0e12025c17508b1011e3cf87a507ee005c0028719168e02043e78047009a035422c86732e82008411b40478682023a021d1fd1e421d8c03840098b8a0322001c00300122a7403f8b188013000c5718008808301ec0dd403f98223dc201dc00f00362aa2012c0050076023406781ab00164fc40188025001e03dc00580a48077002c012800f014a4382017c04f00950096005800c8037209c0028a5b0cba003c005800d2ffa601400d401f801a5ff4411401baf562a7a008c0ff020a0c4c1848d7a801b0034008801b005e1254002826301ce02ba008c03b001a00bc00d8011003e00dc131871d00c2091401280e909ed00ee0068011000a00dc03082450259007e017801b006e098c38e801f00090046002803f0022007e3b1811c8023003424a801101ce0102008c041007e006c017800502ca049402e8209006e004402b841f0086011c04d82a9007613dc1c2801f00a9011e10880bb1f65010e07486f102390106017800d003600e201fc01b001a00bc38e8039892a098a01ac005012e01e200dc767000a047438c871d001a00d411e802f003500d601c800d048a0014c028039001e1d9c0178005023a1c7438c871b1d62086c01a821d075500d601c8767000a047438c871b1d6200341228035048655d4ab98127000a00341218767023a1c6438d8eb12aea074cab981a304361c4438e805d048a033c20f82a907161edc01f92850a1500fe126895900a100e6006849500721d9c01f40398ece00bc002811d00021c6440e8bc2803712540358bc2801b00343b38005023a1c6c38c87110e3a1bec02e802f0082003c01b8223040a11040548c89190e006c0e9810906a2010c25f8045063e41dc83d8061026200e41cf88cd10861d2c94b84e120fe1edc83c4039a0f60ab401c82b7008e41ac0db816680c3601400240459f0e3dd41e88f7a80871c4438e842f03c200e4af3401b8e221c7400d80c118460bdc3658021085e109c0f082a712b22dc44628c1a808300343b38005023a1c74017809c801b0114017800500861c74073804b02ca0534056820d001a031c059400d800a0174022804300ce039c0b2841f0e3a012c00882a9041a05341288041005e01b404d80610002044c076800c80cf0014022802f010e0114002820900af113c00ac71d0096005400283e3078210940b2404b800a05042158124808b001401b804302ca05e401f8049019e109400a89ff0dda1d9433683c10339010e017802880831d8c0178005014200a201fc0a1000900be002802f008a5ff40ad81ff004203340e7890f008202ac9f18bb7000100be00281d1019a073cbfe805d041201040178719023a1d9caf995372fd2107c1f382a9007e0014104802f2ffa1c6408e87672a6e107caf997e901b100be020800500ba5ff401081d1019a075c0e7802f03de17dc02683e52fd2107c07182a9007e113c0028001001b13dc230800c807f243ca7e844f112e256438880b0805f0104002820900ba5ff4487813103a203340eb81cf00ae012c021841f0552019c0b680e123fa00fc05880010f6a1edc01786fb004643b418884e9032d038600297fd0096036600297fd121e033402e81cf00820aa40b6803b021e2efc145895902a257fc3da838c80cf001402e81cf0082107c15497fd0096082448781d10ece02f408480670e220362021c04b004210c4501804281bf001404bc00108ce13da020c0050412243cbfe8021019a075c2158079084a05741e0804080af015c20f809680af009c1e183c88047015c18e802281b32564af3402380463c6a066c0cd092a00dc00297fd004205740eb8205041213fc111800f01b20f044b08425021a579c12d900c81b3125401b80052ffa00840ae84ff0152088a066c037151e024a05dc32306163e9a05bc7192a6e50344f282088167044410d40ad8e3a014c09240a5800a012cbfe40a18e3a0472046c0050c8a1a640f4842b0119026e005800f04c60d3438e803100c21a6497b873a80c3098c002821b27e2033c0d580cc806300141fa820d03d2033a013c027015a088c24b82432a9d009e0188027044601841318005014204c400b97fd0f0202c408040278062001411180268113048c09c80150111009e01388ae80c300c40028223004f01e40134031800a088c03c8031016606b48708005015a02cc03c81ad0062029404d8223017a06e40c2932d2ace01845c040b3806201e40528005044602cc0c9820d040e07f405b40b3800a00c4052809b015a088c8709567017a04240788061815a001405081312ffa036c0308c7501e900c603c8c2700f2) (ReplayFast.packedGroup 6 0x60038005006e000401d80c50326004c0a3808901720454ace8034807f001c0028037000200ec062804108ce004c022803d00a607f427b880f085e36e201ec03f064600f2022c007000a004c390818f013e00d2020c32f064a01047d783cb079a3db40b08fbc80830c94197814701723ef41ec8f6c807711a42368b82806f001c0028193002600340b8810b0d3a18043e68027277e037a009c007002500b600382630aa222ba014c007025900660138007012d004e03680008023001c5df400f800e4382004c001000f001c0048005009200dc0b2804102f100260028037000e00ec3e38193002206a42178009001e076a004c49500126032008c495001260340038049006e064c0048429031a013c06784250dbe026430081d701aa19ac3368a1c801f028c0ae4007892a00240028149001a12540038045006e0164008800f038e00b401495510aa215642a38a972cf6041c06a400f801a0114007845b002201442ab85590032086c2df80128033088c0038045001e17ec31b94e9002500460028495000e01140078797085e011caf34007892a012c0028019008a00dc007800d00aa00a402681c50aae015c06d86cb00be10bc21381e3000e0044af380751ca9015e025800d00521544065805702fe0064022816901f60084007845b09ee004c3cb81f71abe4ea202ac04b001a001400495e302ea19fc339803700aa02fa02bc49500ae00a6004802880af001401b8017009a125404880648097002407940198032078402880cb00ee0114111800f08b6012a028c009011d00660048005092a015c24a80050012052424a80050012578c01b80190fd21a7403b80450446003c22d80cb0aae603c025c79726a613da00fd78704050066002804b008a014400c810d03d617f400f4019800a00241118939001a1a7454b80191301015e0068148809712540048bc1000901160028037002e011402d800c808b00dc0c88f210fee187c06a8a03008a1ab400482231046012c0df81ed279a1fa4075404b806e0084064952d2aa10116004803703223c8406a861f0fee01a4427866d0402011401085770bee54dc4114045801200dc0c884950d5a08dcaf1401f8012008400f4041801a5b44067402d9eb20352008c0370fda02da004c005001251840068011017a37ec2a385590aae00b411a85a5008a010400385fa8083002400680110a8e1564a3080bd046a00b402287ed0d0200dc27f8223008212541134045801a151c2ac85a50aae00dc27f92bf0096010602b81f28023002401b8223092a01740b88011135200b43f48051190e01cc0224011801200dc02e8171092a0894004800d0d3a176401b805d02e2125403d94610ece088c00780410a8608c40e1800703064afc30f8f21190e011411781430022197202ec495001201ec02e842f084a033c0de807d00f201aa03ec009001a00dc02496d12e5d01ee22480d480f3089c111406b8ece003434e960900d6176424a94610446003c2a185fb0c4218dc11584f7002653a43cb406b806e005c0c8822080bb12540048037002e088c0b280d50882112402e806b00861c64054406b801e579a02ec009006e059424a800d002e1e0405880478446096c837822304b6003c1ca865d0042043480640138cae3012004c0d50026002402480ee802700240248037151e1fa422480bd01ae1254003801301b65ff463a8f510c3e25049df810c802700dc064869d002607047904013804204344a040098882004c00480c102de03bc24a804702a61f0a023c22303e602a2004c01301de004c2208223008e02f40048449088e00dc0268159038a07cc01084bf03461a742fc849500ba05a448e83a92c6d017616a80aa8013125400980088097088c023c4950151004e0028037001e079c01d849500961efc0b780130042500c08f93bf047d004e0258495006e001401d81e703261104111800f00ba004c05e81412eb2011c0b180cf013201f4061915d0219017624a8037000a00ec0f3805d031201e202ec04b092a00dc002803b03ce064c06785ff0c02191c34e921700d6058c02e404b892a00dc002803b03ce112422381fd03ba10bc06786cb00f21efc0b7816302d2230448e861b009501e6002811f00ba2dc40b787be80bb003c084865c8013001422082230f8e002402e80a880e3033c103406b8f8e003c09885cf23da2dc2033c06b00cd01b6036800480df00bc1f980b480db11b42318b9880cf5c14033918e80d75c14192830b22e5019e18c915a80cb05ac0414061962a01fc54c405f8d9602144d4402d888206d200cc0190059011e023803e808300dc220814b008101765308a8303e5015e01081a280ab00842fb405184461f7c10d404b8d3a022a023c03d055a0b44161805100963d748ea914923a6011c8e84051a0ce418482d8f03206e139c09f80f880970f4c8d191a7226a467c7a0804786b603f201ed18f20860f4c8bc403b85a2069a016c3db21b5006618f830907b63daa003c00500920fdc3f48495000e17642f0940f24fe085c111801706a2035425f86cb003201342fb815d03e605cc0bb8527026208a403285c50fce50343e6804b005a08cc31a87c30f8e136c1bf84f5266d00b66f08de91bea098412d825f073e017c257401987ee001c36584bf01aa001402487e9003212542fa85d924fe2a3c00b8a610e32))) (q (ReplayFast.packedGroup 4 0x26003890f00060094009803702be002401783e30e46012402280530ab6485a004c5e1000e01c40024007804a001c023800f017a004c084803c800f003400980510f020102001c0050012000c12a80070016003c006805b0029002e00480130006001405e810900290026003800500160034bfe800e80070064006800b00261e043be8007000a00240088039005a0134028804b0a8e155c0138035002e091c00f952f0062008c00e80610006018c00d80330f91005e006800b002e0012008c0070022001200bc42d002d00660038046802f005c02d8018806311b4341400780620944003871d008302c401e400780b200141068031002601640028007023e00a401fc005029a06ac02480570c02086a003c007103a002201ec015000900c6018800500165ff40068059029a072c10d81ab00ad00ee215800080530f8c0004027901e010a00ac02909ed000600980050002009c00a80090076031401f8041019e063c0fe803c800f001c0334035800e00d2011c0070045016600380e680af001c0694055800e36e2029c007156d014600396be809b001c6e0404b800e549a024c007261d011e00388ae808b001c2274037800e125a00ac007043600140c987eb2db200dc87f801501a500fe00280cf02c900de00280cf01110006000803f004d) (q (ReplayFast.packedGroup 2 0xc00285c50aba10ac0a6400b801600340128007001200a40098005041a00fa005c025000e00ec004c007004a004c002800b031a081c36f84250012485c0eb83c10089002600280070016064c004821b121e000c0128013006e057c0278021005601540be400b8012086c0128013000e01bc1f192170089) (ReplayFast.packedGroup 0 0x4a004c0058007001200a402980490002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41085 : (runProg 6 (evenMask 217) (s41085,get4 s41085 0) p41085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h78 h88 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3047 u124 124),Z7139,(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R (R Z4460 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1358,(R (R Z5300 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2206,Z6298,Z2206,Z2206⟩⟩,⟨⟨Z159,Z3432,(R Z7305 u16 16),Z159⟩,⟨Z931,Z4825,Z931,Z931⟩,⟨Z1586,(R (R Z5496 u60 60) u124 124),Z1586,Z1586⟩,⟨(R u109 Z2328 109),(R Z6502 u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z308,Z3620,(R Z7432 u88 88),Z308⟩,⟨Z1091,Z4994,Z1091,Z1091⟩,⟨Z1881,(R (R Z5740 u60 60) u124 124),Z1881,Z1881⟩,⟨(R u49 Z2525 49),Z6758,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z460,Z3854,(R Z7655 u88 88),Z460⟩,⟨Z1193,(R Z5120 u78 78),Z1193,Z1193⟩,⟨Z2032,Z6084,Z2032,Z2032⟩,⟨(R u120 Z2772 120),(R Z6925 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 (R u62 Z3174 62) 64),(R Z7184 u16 16),(R u65 Z27 65)⟩,⟨Z750,Z4624,Z750,Z750⟩,⟨(R u92 Z1441 92),Z5344,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2230 107),Z6342,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3467,(R Z7330 u16 16),Z185⟩,⟨Z981,Z4882,Z981,Z981⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5563 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6586,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z345,Z3683,Z7490,Z345⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R (R Z5840 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2557 113),Z6787,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3994,(R Z7710 u95 95),(R Z507 u78 78)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5165 u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2064,(R Z6140 u95 95),Z2064,Z2064⟩,⟨(R u120 Z2818 120),(R Z6959 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R Z7232 u88 88),(R u1 Z44 1)⟩,⟨Z821,Z4735,Z821,Z821⟩,⟨Z1497,Z5390,Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z6388,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,(R Z7363 u16 16),(R u65 Z232 65)⟩,⟨Z1008,Z4922,Z1008,Z1008⟩,⟨Z1779,(R (R Z5629 u60 60) u124 124),Z1779,Z1779⟩,⟨(R Z2485 u128 128),Z6634,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z366,Z3737,Z7536,Z366⟩,⟨Z1139,(R Z5074 u78 78),Z1139,Z1139⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u113 Z2617 113),Z6835,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4146 u78 78),Z7783,(R u107 Z557 107)⟩,⟨Z1304,Z5210,Z1304,Z1304⟩,⟨(R u120 Z2089 120),(R Z6188 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6988,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨Z113,Z3372,Z7274,Z113⟩,⟨Z901,Z4771,Z901,Z901⟩,⟨Z1527,Z5438,Z1527,Z1527⟩,⟨(R u45 Z2310 45),Z6438,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z273,Z3572,Z7407,Z273⟩,⟨Z1057,(R (R Z4949 u60 60) u124 124),Z1057,Z1057⟩,⟨Z1849,(R (R Z5684 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R Z6715 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z397,Z3795,Z7584,Z397⟩,⟨Z1156,(R Z5097 u78 78),Z1156,Z1156⟩,⟨Z1993,Z6010,Z1993,Z1993⟩,⟨(R u49 Z2694 49),(R Z6889 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u92 Z605 92),Z4337,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1334 92),Z5247,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2155,(R Z6236 u16 16),Z2155,Z2155⟩,⟨Z2982,(R Z7059 u16 16),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3121 45),Z7143,(R u1 Z9 1)⟩,⟨Z688,(R (R Z4502 u60 60) u124 124),Z688,Z688⟩,⟨(R Z1381 u28 28),(R (R Z5311 u60 60) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2213 43),Z6308,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z164,Z3439,(R (R Z7312 u16 16) u95 95),Z164⟩,⟨Z936,Z4838,Z936,Z936⟩,⟨Z1590,Z5512,Z1590,Z1590⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6514,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z323,Z3639,Z7442,Z323⟩,⟨Z1096,Z5001,Z1096,Z1096⟩,⟨Z1885,(R (R Z5751 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2529 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z475,Z3874,(R (R Z7663 u88 88) u95 95),Z475⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5127 u78 78),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨(R Z2785 u126 126),Z6932,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3216 64),(R Z7190 u88 88),(R u65 Z31 65)⟩,⟨Z772,(R (R Z4664 u60 60) u124 124),Z772,Z772⟩,⟨(R u92 Z1447 92),Z5356,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2235 107),(R Z6356 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z190,Z3493,(R (R Z7336 u16 16) u88 88),Z190⟩,⟨Z986,Z4897,Z986,Z986⟩,⟨Z1753,(R (R Z5578 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6592,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z349,Z3707,(R (R Z7504 u88 88) u95 95),Z349⟩,⟨Z1112,Z5046,Z1112,Z1112⟩,⟨Z1944,(R (R Z5854 u60 60) u124 124),Z1944,Z1944⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z4054,(R Z7769 u95 95),Z512⟩,⟨Z1270,(R Z5177 u78 78),Z1270,Z1270⟩,⟨Z2077,Z6158,Z2077,Z2077⟩,⟨(R u120 Z2822 120),Z6964,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,(R Z7240 u95 95),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4748 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1501,Z5396,Z1501,Z1501⟩,⟨(R u107 Z2272 107),(R Z6402 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z244,Z3545,(R Z7368 u16 16),Z244⟩,⟨(R u92 Z1023 92),Z4929,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1784,Z5637,Z1784,Z1784⟩,⟨(R u49 Z2492 49),Z6646,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,Z7562,(R Z377 u16 16)⟩,⟨(R Z1143 u88 88),(R Z5079 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,(R Z5982 u88 88),Z1981,Z1981⟩,⟨(R Z2651 u56 56),Z6851,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4166 u78 78),Z7788,(R (R Z586 u16 16) u28 28)⟩,⟨Z1312,Z5223,Z1312,Z1312⟩,⟨Z2093,(R Z6202 u95 95),Z2093,Z2093⟩,⟨Z2893,Z7004,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,Z7285,(R u65 Z118 65)⟩,⟨Z907,Z4785,Z907,Z907⟩,⟨(R u62 Z1537 62),Z5456,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u109 Z2315 109),(R Z6458 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z286,Z3589,(R Z7415 u95 95),Z286⟩,⟨Z1067,Z4961,Z1067,Z1067⟩,⟨Z1856,(R (R Z5690 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2513 113),Z6724,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3811,Z7600,(R Z404 u88 88)⟩,⟨Z1160,(R Z5104 u78 78),Z1160,Z1160⟩,⟨Z1997,Z6018,Z1997,Z1997⟩,⟨(R u113 Z2718 113),Z6902,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4360 u60 60) u124 124),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1338,Z5253,Z1338,Z1338⟩,⟨Z2178,(R (R Z6248 u16 16) u88 88),Z2178,Z2178⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7070 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3150 109),(R Z7175 u16 16),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4536,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1385 u28 28),Z5328,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2218 43),(R Z6320 u95 95),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z172,Z3455,(R (R Z7320 u16 16) u88 88),Z172⟩,⟨Z959,Z4854,Z959,Z959⟩,⟨(R Z1596 u32 32),Z5526,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u45 Z2336 45),(R Z6570 u95 95),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z331,Z3653,Z7456,Z331⟩,⟨Z1100,Z5011,Z1100,Z1100⟩,⟨Z1889,Z5801,Z1889,Z1889⟩,⟨(R u113 Z2549 113),(R Z6774 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z484,Z3881,(R Z7697 u95 95),Z484⟩,⟨Z1204,(R Z5133 u78 78),Z1204,Z1204⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨Z2807,Z6937,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3258 u128 128),Z7198,(R u1 Z36 1)⟩,⟨(R Z776 u95 95),(R (R Z4684 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R u92 Z1463 92) u124 124),Z5362,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u107 Z2239 107),Z6368,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z194,Z3500,(R (R Z7340 u16 16) u88 88),Z194⟩,⟨Z992,(R Z4912 u78 78),Z992,Z992⟩,⟨Z1768,Z5593,Z1768,Z1768⟩,⟨Z2435,(R Z6612 u95 95),Z2435,Z2435⟩⟩,⟨⟨Z353,Z3713,(R Z7514 u95 95),Z353⟩,⟨Z1119,(R Z5057 u78 78),Z1119,Z1119⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4118,(R Z7773 u95 95),(R u43 Z531 43)⟩,⟨Z1279,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1279,Z1279⟩,⟨(R u120 Z2081 120),(R Z6170 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2833,(R Z6973 u88 88),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,Z7259,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4755 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1514 u95 95),(R (R Z5405 u60 60) u124 124),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2297 45),Z6416,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z261,Z3551,(R Z7386 u16 16),Z261⟩,⟨(R u92 Z1030 92),(R (R Z4934 u60 60) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u107 Z1815 107),(R (R Z5651 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2497 49),Z6676,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z381,Z3763,(R Z7571 u88 88),Z381⟩,⟨Z1148,(R Z5083 u78 78),Z1148,Z1148⟩,⟨Z1985,Z5993,Z1985,Z1985⟩,⟨(R u120 Z2661 120),(R Z6857 u95 95),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z7813 u95 95),(R (R Z590 u16 16) u28 28)⟩,⟨Z1316,(R (R Z5232 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2102,Z6216,Z2102,Z2102⟩,⟨(R u113 Z2928 113),(R Z7010 u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,(R Z7296 u16 16),(R u65 Z128 65)⟩,⟨Z922,Z4793,Z922,Z922⟩,⟨(R u96 Z1546 96),Z5463,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u109 Z2320 109),(R Z6466 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3596,Z7421,(R Z295 u78 78)⟩,⟨Z1072,Z4974,Z1072,Z1072⟩,⟨Z1869,(R (R Z5699 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2517 113),(R Z6736 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,Z3817,(R Z7608 u95 95),Z429⟩,⟨Z1164,(R Z5109 u78 78),Z1164,Z1164⟩,⟨Z2017,(R Z6040 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z6913,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4410 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1346 92),(R (R Z5265 u60 60) u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2197,(R (R Z6262 u16 16) u95 95),Z2197,Z2197⟩,⟨Z2999,Z7098,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z3167 62),(R (R Z7180 u16 16) u95 95),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z4592,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1394 92),Z5335,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2226 107),Z6332,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z178,Z3462,(R Z7325 u16 16),Z178⟩,⟨Z968,Z4871,Z968,Z968⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5537,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z6580,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z335,Z3672,(R Z7464 u95 95),Z335⟩,⟨Z1104,Z5028,Z1104,Z1104⟩,⟨Z1913,(R (R Z5820 u60 60) u124 124),Z1913,Z1913⟩,⟨(R u113 Z2553 113),Z6780,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,Z3885,Z7702,Z500⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R (R Z5145 u60 60) u78 78) u124 124),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2056,Z6133,Z2056,Z2056⟩,⟨(R Z2812 u56 56),Z6942,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3263 u95 95),(R Z7215 u88 88),(R u1 Z40 1)⟩,⟨(R u96 Z811 96),(R (R Z4726 u60 60) u124 124),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1471,Z5382,Z1471,Z1471⟩,⟨(R u43 Z2243 43),Z6378,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,(R Z7347 u16 16),(R u65 Z221 65)⟩,⟨Z999,(R Z4916 u78 78),Z999,Z999⟩,⟨Z1772,Z5620,Z1772,Z1772⟩,⟨Z2479,(R Z6620 u95 95),Z2479,Z2479⟩⟩,⟨⟨Z359,Z3721,Z7532,Z359⟩,⟨Z1129,(R Z5062 u78 78),Z1129,Z1129⟩,⟨Z1965,Z5964,Z1965,Z1965⟩,⟨(R u113 Z2612 113),(R Z6824 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4134 u78 78),Z7778,(R u107 Z547 107)⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨(R u120 Z2085 120),Z6178,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2872 120),(R Z6977 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z7263,Z88⟩,⟨Z883,(R Z4763 u78 78),Z883,Z883⟩,⟨(R Z1518 u95 95),(R (R Z5416 u60 60) u124 124),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2303 45),Z6426,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z268,Z3559,Z7402,Z268⟩,⟨Z1042,Z4940,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z5675,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),Z6696,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z388,Z3773,(R Z7575 u88 88),Z388⟩,⟨Z1152,(R Z5091 u78 78),Z1152,Z1152⟩,⟨Z1989,(R Z6000 u95 95),Z1989,Z1989⟩,⟨(R Z2678 u124 124),Z6871,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4244 u60 60) u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1326,Z5241,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6226,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z146,Z3412,(R Z7301 u16 16),Z146⟩,⟨Z927,Z4805,Z927,Z927⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5485 u60 60) u124 124),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2324 109),(R Z6486 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3603,(R Z7428 u88 88),(R Z299 u78 78)⟩,⟨Z1083,Z4986,Z1083,Z1083⟩,⟨Z1876,(R (R Z5722 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z6749,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3822,(R Z7639 u88 88),(R u65 Z446 65)⟩,⟨Z1168,(R Z5115 u78 78),Z1168,Z1168⟩,⟨Z2022,Z6052,Z2022,Z2022⟩,⟨(R u62 Z2754 62),(R (R Z6920 u16 16) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u45 Z634 45),Z4452,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1350,(R (R Z5289 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2202,(R Z6276 u16 16),Z2202,Z2202⟩,⟨(R u107 Z3041 107),(R Z7113 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3105,Z7140,(R u1 Z4 1)⟩,⟨(R u109 Z664 109),Z4466,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1360,Z5302,Z1360,Z1360⟩,⟨(R u43 Z2210 43),Z6300,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z160,Z3433,(R Z7307 u16 16),Z160⟩,⟨Z932,Z4826,Z932,Z932⟩,⟨Z1587,(R (R Z5500 u60 60) u124 124),Z1587,Z1587⟩,⟨Z2329,(R Z6504 u95 95),Z2329,Z2329⟩⟩,⟨⟨Z309,Z3632,Z7435,Z309⟩,⟨Z1093,Z4995,Z1093,Z1093⟩,⟨Z1882,Z5742,Z1882,Z1882⟩,⟨(R u49 Z2526 49),Z6760,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z463,Z3861,(R Z7656 u88 88),Z463⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z5122 u78 78),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u120 Z2773 120),(R Z6926 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z3176 62),(R Z7185 u16 16),(R u65 Z28 65)⟩,⟨Z751,(R (R Z4638 u60 60) u124 124),Z751,Z751⟩,⟨(R u92 Z1442 92),Z5346,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2232 107),Z6344,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3488,(R (R Z7332 u16 16) u88 88),Z186⟩,⟨Z983,(R (R Z4886 u60 60) u124 124),Z983,Z983⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5566,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6587,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z346,Z3684,Z7492,Z346⟩,⟨Z1109,(R (R Z5039 u60 60) u124 124),Z1109,Z1109⟩,⟨(R u109 Z1931 109),Z5842,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2558 113),Z6788,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4016,Z7714,(R Z508 u78 78)⟩,⟨Z1254,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1254,Z1254⟩,⟨Z2067,Z6150,Z2067,Z2067⟩,⟨(R u120 Z2819 120),Z6960,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,(R Z7234 u88 88),(R u1 Z45 1)⟩,⟨(R u96 Z822 96),Z4739,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨(R u43 Z2251 43),Z6390,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,(R Z7365 u16 16),(R u65 Z233 65)⟩,⟨(R u92 Z1017 92),Z4923,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1780,Z5631,Z1780,Z1780⟩,⟨(R Z2486 u128 128),Z6638,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z369,Z3741,Z7537,Z369⟩,⟨Z1140,(R Z5075 u78 78),Z1140,Z1140⟩,⟨Z1975,Z5976,Z1975,Z1975⟩,⟨Z2626,(R Z6848 u95 95),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z558 107),(R Z4148 u78 78),Z7784,(R u107 Z558 107)⟩,⟨Z1305,Z5214,Z1305,Z1305⟩,⟨Z2090,Z6190,Z2090,Z2090⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7001 u95 95),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,Z7276,(R u65 Z115 65)⟩,⟨Z904,Z4772,Z904,Z904⟩,⟨(R u62 Z1528 62),(R (R Z5440 u60 60) u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2312 45),Z6440,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3574,(R Z7411 u88 88),Z276⟩,⟨Z1063,Z4951,Z1063,Z1063⟩,⟨Z1850,Z5686,Z1850,Z1850⟩,⟨(R u113 Z2510 113),(R Z6719 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3799,(R Z7597 u95 95),(R Z400 u88 88)⟩,⟨Z1157,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1157,Z1157⟩,⟨Z1994,Z6012,Z1994,Z1994⟩,⟨(R u113 Z2708 113),Z6892,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u92 Z607 92),Z4338,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1335 92),Z5250,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2175,(R Z6238 u16 16),Z2175,Z2175⟩,⟨Z2992,(R (R Z7060 u16 16) u95 95),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3143 109),Z7156,(R u1 Z12 1)⟩,⟨(R Z692 u16 16),(R (R Z4504 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1382 u28 28),Z5319,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2214 43),Z6314,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z165,Z3451,(R Z7314 u16 16),Z165⟩,⟨Z941,Z4844,Z941,Z941⟩,⟨Z1591,Z5516,Z1591,Z1591⟩,⟨(R u45 Z2333 45),Z6518,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z328,Z3641,(R Z7453 u95 95),Z328⟩,⟨Z1097,Z5006,Z1097,Z1097⟩,⟨Z1886,(R (R Z5793 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2530 49),(R Z6770 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z477,Z3875,(R (R Z7664 u88 88) u95 95),Z477⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5129 u78 78),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2047,Z6112,Z2047,Z2047⟩,⟨Z2787,Z6933,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3220 64),Z7191,(R u65 Z32 65)⟩,⟨(R Z773 u95 95),(R (R Z4681 u60 60) u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u96 (R u92 Z1450 92) 96),Z5357,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u107 Z2236 107),Z6358,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z191,Z3495,(R (R Z7337 u16 16) u88 88),Z191⟩,⟨Z988,(R (R Z4902 u60 60) u124 124),Z988,Z988⟩,⟨Z1754,Z5580,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6594,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z350,Z3708,(R Z7506 u88 88),Z350⟩,⟨Z1113,(R (R Z5048 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1947,Z5856,Z1947,Z1947⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4102,(R Z7770 u95 95),(R u43 Z519 43)⟩,⟨Z1275,(R Z5178 u78 78),Z1275,Z1275⟩,⟨(R u120 Z2078 120),Z6160,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2823 120),Z6967,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,Z7246,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4750,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,Z5397,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z6404 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z247,Z3546,(R (R Z7372 u16 16) u95 95),Z247⟩,⟨(R u92 Z1024 92),Z4930,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u43 Z1789 43),(R (R Z5640 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2493 49),Z6648,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,(R Z7567 u88 88),(R Z378 u16 16)⟩,⟨(R Z1144 u88 88),(R Z5080 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,(R Z5984 u88 88),Z1982,Z1982⟩,⟨(R (R Z2653 u56 56) u60 60),Z6852,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4168 u78 78),Z7789,(R Z587 u16 16)⟩,⟨Z1313,Z5224,Z1313,Z1313⟩,⟨(R u120 Z2094 120),(R Z6204 u95 95),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u49 Z2902 49),Z7005,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R Z7293 u16 16),(R u65 Z125 65)⟩,⟨Z908,Z4787,Z908,Z908⟩,⟨(R u62 Z1538 62),Z5458,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u109 Z2316 109),(R Z6460 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z289,Z3591,Z7417,Z289⟩,⟨Z1068,(R (R Z4963 u60 60) u124 124),Z1068,Z1068⟩,⟨Z1859,Z5692,Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6725,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3813,Z7601,(R Z405 u88 88)⟩,⟨Z1161,(R Z5106 u78 78),Z1161,Z1161⟩,⟨Z1999,Z6022,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z6904,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u92 Z611 92),Z4374,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1342,(R (R Z5255 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2192,(R Z6250 u16 16),Z2192,Z2192⟩,⟨(R Z2996 u124 124),Z7073,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R (R Z7176 u16 16) u88 88),(R u65 Z20 65)⟩,⟨Z696,(R (R Z4542 u60 60) u124 124),Z696,Z696⟩,⟨(R u92 Z1388 92),Z5331,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2223 43),Z6322,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z173,Z3456,(R Z7321 u16 16),Z173⟩,⟨Z960,(R (R Z4856 u60 60) u124 124),Z960,Z960⟩,⟨(R Z1597 u32 32),Z5527,(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6572 u95 95),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z332,Z3656,Z7457,Z332⟩,⟨Z1101,Z5023,Z1101,Z1101⟩,⟨Z1890,(R (R Z5804 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2550 113),(R Z6775 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z485,Z3882,Z7698,Z485⟩,⟨Z1207,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1207,Z1207⟩,⟨Z2051,Z6120,Z2051,Z2051⟩,⟨(R Z2809 u56 56),(R Z6938 u95 95),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3260 u95 95) u128 128),Z7200,(R u1 Z37 1)⟩,⟨Z808,(R (R Z4698 u60 60) u124 124),Z808,Z808⟩,⟨Z1466,Z5364,Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R Z6370 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3501,(R (R Z7341 u16 16) u88 88),(R u1 Z195 1)⟩,⟨Z993,(R Z4913 u78 78),Z993,Z993⟩,⟨Z1769,(R (R Z5595 u60 60) u124 124),Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R Z6614 u95 95),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z354,Z3715,Z7516,Z354⟩,⟨Z1126,(R Z5058 u78 78),Z1126,Z1126⟩,⟨Z1959,Z5958,Z1959,Z1959⟩,⟨(R u113 Z2603 113),(R Z6820 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4120,(R Z7774 u95 95),(R u43 Z532 43)⟩,⟨Z1281,Z5194,Z1281,Z1281⟩,⟨Z2082,(R Z6172 u16 16),Z2082,Z2082⟩,⟨Z2839,(R (R Z6974 u88 88) u95 95),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,Z7260,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1515 u95 95),Z5407,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2299 45),(R Z6418 u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z262,Z3553,(R Z7390 u16 16),Z262⟩,⟨Z1031,Z4936,Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z5658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),Z6682,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z383,Z3764,(R Z7572 u88 88),Z383⟩,⟨Z1149,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1149,Z1149⟩,⟨Z1986,Z5994,Z1986,Z1986⟩,⟨(R u120 Z2666 120),Z6863,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4186 u78 78),Z7828,(R (R Z591 u16 16) u28 28)⟩,⟨Z1317,Z5234,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6218,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z7016,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,(R Z7298 u16 16),(R u65 Z130 65)⟩,⟨Z923,Z4794,Z923,Z923⟩,⟨(R u96 Z1547 96),Z5473,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u109 Z2321 109),(R Z6476 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,Z3598,(R Z7423 u88 88),Z296⟩,⟨Z1076,(R (R Z4976 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1870,Z5701,Z1870,Z1870⟩,⟨(R u113 Z2518 113),Z6739,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,Z7628,(R u65 Z434 65)⟩,⟨Z1165,(R Z5110 u78 78),Z1165,Z1165⟩,⟨Z2018,Z6044,Z2018,Z2018⟩,⟨Z2731,Z6915,Z2731,Z2731⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4412 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1347 92),Z5267,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2199,(R Z6266 u16 16),Z2199,Z2199⟩,⟨(R u43 Z3015 43),(R Z7109 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u62 Z3169 62) 64),(R Z7181 u16 16),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z4596,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1395 92),(R (R Z5337 u60 60) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2227 107),Z6334,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z179,Z3463,(R Z7326 u16 16),Z179⟩,⟨Z969,(R (R Z4873 u60 60) u124 124),Z969,Z969⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5539 u60 60) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),Z6582,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z336,Z3675,Z7483,Z336⟩,⟨Z1105,Z5030,Z1105,Z1105⟩,⟨(R u109 Z1918 109),(R (R Z5825 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2554 113),(R Z6781 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,(R Z3978 u78 78),Z7703,Z501⟩,⟨(R Z1224 u56 56),(R Z5159 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2058,Z6134,Z2058,Z2058⟩,⟨(R u120 Z2815 120),Z6943,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u62 Z3267 62) 64),Z7218,(R u1 Z41 1)⟩,⟨Z812,(R (R Z4728 u60 60) u124 124),Z812,Z812⟩,⟨Z1477,Z5384,Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z6382,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,(R Z7349 u16 16),(R u65 Z225 65)⟩,⟨Z1001,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1001,Z1001⟩,⟨Z1774,(R (R Z5622 u60 60) u124 124),Z1774,Z1774⟩,⟨(R Z2482 u128 128),(R Z6622 u95 95),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z360,Z3724,Z7533,Z360⟩,⟨Z1130,(R Z5065 u78 78),Z1130,Z1130⟩,⟨Z1967,(R Z5968 u16 16),Z1967,Z1967⟩,⟨(R u113 Z2613 113),(R Z6827 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4138 u78 78),Z7779,(R u107 Z551 107)⟩,⟨Z1299,(R (R Z5205 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2086,Z6180,Z2086,Z2086⟩,⟨(R u120 Z2878 120),(R Z6978 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R Z7268 u95 95),(R u1 Z89 1)⟩,⟨Z894,(R (R (R Z4765 u60 60) u78 78) u124 124),Z894,Z894⟩,⟨Z1519,Z5423,Z1519,Z1519⟩,⟨(R u45 Z2305 45),Z6430,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z269,Z3566,(R Z7403 u95 95),Z269⟩,⟨Z1044,Z4944,Z1044,Z1044⟩,⟨Z1833,(R (R Z5677 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2506 113),Z6702,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z390,Z3774,(R Z7576 u88 88),Z390⟩,⟨Z1153,(R Z5094 u78 78),Z1153,Z1153⟩,⟨Z1990,Z6002,Z1990,Z1990⟩,⟨Z2681,Z6872,Z2681,Z2681⟩⟩,⟨⟨(R u92 Z599 92),Z4296,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6227,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2956,Z7044,Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z151,Z3415,(R Z7302 u16 16),Z151⟩,⟨Z928,Z4808,Z928,Z928⟩,⟨Z1583,Z5487,Z1583,Z1583⟩,⟨(R u109 Z2325 109),(R Z6488 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z300,Z3606,(R Z7429 u88 88),Z300⟩,⟨Z1088,(R (R Z4988 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1877,(R (R Z5729 u60 60) u124 124),Z1877,Z1877⟩,⟨Z2522,Z6750,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z449 65),Z3823,(R (R Z7652 u88 88) u95 95),(R u65 Z449 65)⟩,⟨Z1186,(R Z5116 u78 78),Z1186,Z1186⟩,⟨Z2025,(R Z6056 u88 88),Z2025,Z2025⟩,⟨(R Z2757 u56 56),(R Z6921 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4457 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1351,Z5292,Z1351,Z1351⟩,⟨Z2203,(R Z6280 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z7119,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R u45 Z3108 45) 62),Z7141,(R u1 Z5 1)⟩,⟨(R Z665 u78 78),Z4494,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1371,(R (R Z5304 u60 60) u124 124),Z1371,Z1371⟩,⟨(R u43 Z2211 43),(R Z6304 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z161,Z3434,(R (R Z7308 u16 16) u88 88),Z161⟩,⟨Z933,Z4833,Z933,Z933⟩,⟨Z1588,(R (R Z5507 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u45 Z2330 45),Z6506,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z310,Z3633,(R Z7436 u95 95),Z310⟩,⟨Z1094,Z4997,Z1094,Z1094⟩,⟨Z1883,(R (R Z5744 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u49 Z2527 49),(R Z6764 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z471,Z3866,(R Z7657 u88 88),Z471⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R (R Z5124 u60 60) u78 78) u124 124),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2043,Z6096,Z2043,Z2043⟩,⟨(R u120 Z2776 120),(R Z6928 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z3183 62),(R Z7186 u16 16),(R u65 Z29 65)⟩,⟨Z755,(R (R Z4640 u60 60) u124 124),Z755,Z755⟩,⟨(R u96 (R u92 Z1444 92) 96),Z5347,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u107 Z2233 107),Z6350,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z188,Z3489,(R (R Z7334 u16 16) u88 88),Z188⟩,⟨Z984,(R (R Z4891 u60 60) u124 124),Z984,Z984⟩,⟨Z1731,(R (R Z5569 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6588,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z347,Z3688,(R Z7501 u88 88),Z347⟩,⟨Z1110,Z5041,Z1110,Z1110⟩,⟨Z1939,(R (R Z5844 u60 60) u124 124),Z1939,Z1939⟩,⟨Z2574,(R Z6794 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4038 u60 60) u124 124),Z7721,(R Z510 u78 78)⟩,⟨Z1255,(R Z5172 u78 78),Z1255,Z1255⟩,⟨(R Z2072 u56 56),Z6152,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2820 120),Z6962,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,(R Z7236 u88 88),(R u65 Z62 65)⟩,⟨(R u96 Z823 96),Z4745,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R u107 Z2269 107),Z6394,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3525,(R Z7366 u16 16),(R u65 Z237 65)⟩,⟨Z1018,Z4924,Z1018,Z1018⟩,⟨Z1781,Z5633,Z1781,Z1781⟩,⟨(R u49 Z2490 49),Z6640,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z372,Z3756,(R Z7542 u95 95),Z372⟩,⟨Z1141,(R Z5076 u78 78),Z1141,Z1141⟩,⟨Z1976,Z5978,Z1976,Z1976⟩,⟨Z2628,Z6849,Z2628,Z2628⟩⟩,⟨⟨Z559,(R Z4156 u78 78),Z7785,Z559⟩,⟨Z1306,(R (R Z5219 u60 60) u124 124),Z1306,Z1306⟩,⟨(R u120 Z2091 120),Z6198,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7002,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,Z7281,(R u65 Z116 65)⟩,⟨Z905,Z4773,Z905,Z905⟩,⟨(R u62 Z1529 62),(R (R Z5451 u60 60) u124 124),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z277,Z3575,Z7412,Z277⟩,⟨Z1064,Z4954,Z1064,Z1064⟩,⟨Z1852,Z5687,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z6722,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3800,Z7598,(R Z402 u88 88)⟩,⟨Z1158,(R Z5101 u78 78),Z1158,Z1158⟩,⟨Z1995,Z6014,Z1995,Z1995⟩,⟨(R u113 Z2712 113),Z6895,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u92 Z608 92),Z4339,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1336 92),Z5251,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2176,(R Z6240 u16 16),Z2176,Z2176⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7062 u16 16),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3145 109),(R Z7173 u16 16),(R u1 Z14 1)⟩,⟨(R Z693 u16 16),Z4510,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1383 u28 28),(R (R Z5324 u60 60) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2216 43),Z6316,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z166,Z3452,(R Z7316 u16 16),Z166⟩,⟨Z957,(R (R Z4846 u60 60) u124 124),Z957,Z957⟩,⟨Z1592,(R (R Z5518 u60 60) u124 124),Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z6522,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z329,Z3649,Z7454,Z329⟩,⟨Z1098,Z5007,Z1098,Z1098⟩,⟨Z1887,Z5796,Z1887,Z1887⟩,⟨(R u49 Z2531 49),(R Z6772 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z478,Z3876,(R Z7669 u88 88),Z478⟩,⟨(R Z1200 u95 95),(R Z5130 u78 78),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨Z2801,(R Z6934 u88 88),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3237,Z7193,(R u65 Z34 65)⟩,⟨(R Z774 u95 95),(R (R Z4682 u60 60) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u96 (R u92 Z1451 92) 96),Z5358,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u107 Z2237 107),Z6360,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z192,Z3496,(R (R Z7338 u16 16) u88 88),Z192⟩,⟨Z989,(R Z4904 u78 78),Z989,Z989⟩,⟨Z1755,(R (R Z5585 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6596,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z351,Z3710,(R Z7507 u88 88),Z351⟩,⟨Z1114,Z5050,Z1114,Z1114⟩,⟨Z1949,(R (R Z5861 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u49 Z2586 49),(R Z6806 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4110 u60 60) u124 124),(R Z7771 u95 95),(R u43 Z522 43)⟩,⟨Z1276,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1276,Z1276⟩,⟨Z2079,Z6162,Z2079,Z2079⟩,⟨Z2828,Z6969,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R Z7257 u95 95),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,(R (R Z5400 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2275 107),Z6406,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z249,Z3547,(R (R Z7373 u16 16) u95 95),Z249⟩,⟨Z1025,Z4931,Z1025,Z1025⟩,⟨(R u43 Z1793 43),(R (R Z5644 u60 60) u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2495 49),Z6658,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z7569 u88 88),(R Z379 u16 16)⟩,⟨(R Z1145 u88 88),(R Z5081 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,Z5986,Z1983,Z1983⟩,⟨(R (R Z2654 u56 56) u60 60),Z6853,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4170 u78 78),Z7791,(R (R Z588 u16 16) u28 28)⟩,⟨Z1314,Z5229,Z1314,Z1314⟩,⟨(R u120 Z2095 120),Z6206,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2921 113),Z7006,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3388,(R Z7294 u16 16),(R u65 Z126 65)⟩,⟨Z920,Z4788,Z920,Z920⟩,⟨(R u62 Z1539 62),Z5459,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u109 Z2317 109),(R (R Z6461 u88 88) u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z292,Z3593,Z7418,Z292⟩,⟨Z1070,Z4966,Z1070,Z1070⟩,⟨Z1862,Z5693,Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6729,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z3814,Z7602,Z406⟩,⟨Z1162,(R Z5107 u78 78),Z1162,Z1162⟩,⟨Z2000,Z6024,Z2000,Z2000⟩,⟨(R u113 Z2720 113),(R Z6905 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z613,Z4394,Z613,Z613⟩,⟨(R u92 Z1344 92),Z5262,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2194,(R Z6252 u16 16),Z2194,Z2194⟩,⟨(R Z2997 u126 126),Z7078,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3153 u126 126),(R Z7177 u16 16),(R u65 Z21 65)⟩,⟨(R Z697 u16 16),(R (R Z4544 u60 60) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1389 92),Z5332,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2224 43),Z6326,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z176,Z3458,(R Z7323 u16 16),Z176⟩,⟨Z962,Z4858,Z962,Z962⟩,⟨(R u96 (R u92 Z1663 92) 96),(R (R Z5529 u60 60) u124 124),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u45 Z2338 45),Z6574,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z333,Z3661,Z7458,Z333⟩,⟨Z1102,Z5024,Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R (R Z5808 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2551 113),(R Z6777 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z489,Z3883,Z7700,Z489⟩,⟨Z1213,(R Z5142 u78 78),Z1213,Z1213⟩,⟨Z2053,(R Z6124 u88 88),Z2053,Z2053⟩,⟨(R Z2810 u56 56),Z6939,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3261 u95 95) u128 128),Z7206,(R u1 Z38 1)⟩,⟨(R u96 Z809 96),(R (R Z4700 u60 60) u124 124),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1467,Z5368,Z1467,Z1467⟩,⟨(R u107 Z2241 107),(R Z6372 u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3503,(R Z7344 u16 16),(R u1 Z200 1)⟩,⟨Z995,(R Z4914 u78 78),Z995,Z995⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨Z2472,(R Z6616 u95 95),Z2472,Z2472⟩⟩,⟨⟨Z356,Z3716,Z7518,Z356⟩,⟨Z1127,(R Z5060 u78 78),Z1127,Z1127⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,⟨(R u113 Z2604 113),(R (R Z6821 u88 88) u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4126 u78 78),Z7776,(R u107 Z542 107)⟩,⟨Z1286,Z5196,Z1286,Z1286⟩,⟨(R u120 Z2083 120),Z6174,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2867 120),(R Z6975 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,Z7261,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4760 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1516 u95 95),(R (R Z5409 u60 60) u124 124),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2300 45),(R Z6420 u95 95),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z263,Z3555,Z7398,Z263⟩,⟨(R u92 Z1035 92),Z4938,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u107 Z1819 107),(R (R Z5660 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2500 49),Z6684,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z384,Z3765,(R Z7573 u88 88),Z384⟩,⟨Z1150,(R Z5087 u78 78),Z1150,Z1150⟩,⟨Z1987,Z5996,Z1987,Z1987⟩,⟨(R u120 Z2667 120),Z6869,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u92 Z594 92),Z4234,Z7844,(R u92 Z594 92)⟩,⟨Z1324,Z5235,Z1324,Z1324⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6220,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),Z7018,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z139,Z3399,(R (R Z7299 u16 16) u95 95),Z139⟩,⟨Z925,(R (R Z4796 u60 60) u124 124),Z925,Z925⟩,⟨Z1550,(R (R Z5478 u60 60) u124 124),Z1550,Z1550⟩,⟨(R u109 Z2322 109),(R Z6480 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3601,(R Z7425 u88 88),(R Z297 u78 78)⟩,⟨Z1077,Z4978,Z1077,Z1077⟩,⟨Z1873,(R (R Z5706 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2519 113),Z6742,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3820,(R Z7634 u88 88),(R u65 Z437 65)⟩,⟨Z1166,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1166,Z1166⟩,⟨Z2020,Z6048,Z2020,Z2020⟩,⟨Z2734,(R Z6917 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u45 Z631 45),Z4418,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u92 Z1348 92),Z5279,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2200,(R Z6268 u16 16),Z2200,Z2200⟩,⟨(R u43 Z3018 43),(R (R Z7110 u88 88) u95 95),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u62 Z3171 62) 64),(R Z7182 u16 16),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z4600,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1412 u95 95),Z5339,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2228 107),Z6336,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z180,Z3464,(R Z7327 u16 16),Z180⟩,⟨Z979,Z4875,Z979,Z979⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5541,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2360 109),Z6584,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z340,Z3680,Z7484,Z340⟩,⟨Z1106,(R (R Z5033 u60 60) u124 124),Z1106,Z1106⟩,⟨(R u109 Z1924 109),(R (R Z5829 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2555 113),Z6784,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z505,(R Z3980 u78 78),(R Z7705 u95 95),Z505⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2060,Z6136,Z2060,Z2060⟩,⟨(R u120 Z2816 120),Z6944,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,Z7223,(R u1 Z42 1)⟩,⟨(R u96 Z813 96),(R Z4733 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1489,(R (R Z5387 u60 60) u124 124),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z6384,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3519,(R Z7351 u16 16),(R u65 Z226 65)⟩,⟨Z1002,(R Z4920 u78 78),Z1002,Z1002⟩,⟨Z1775,Z5624,Z1775,Z1775⟩,⟨Z2483,(R Z6624 u95 95),Z2483,Z2483⟩⟩,⟨⟨Z363,Z3733,Z7534,Z363⟩,⟨Z1131,(R Z5067 u78 78),Z1131,Z1131⟩,⟨Z1968,Z5970,Z1968,Z1968⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4142 u78 78),Z7780,(R u107 Z554 107)⟩,⟨Z1301,Z5207,Z1301,Z1301⟩,⟨(R u120 Z2087 120),Z6182,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6980 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R Z7270 u95 95),(R u1 Z91 1)⟩,⟨Z898,(R Z4767 u78 78),Z898,Z898⟩,⟨Z1525,(R (R Z5428 u60 60) u124 124),Z1525,Z1525⟩,⟨(R u45 Z2306 45),Z6432,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z270,Z3569,Z7405,Z270⟩,⟨Z1045,Z4945,Z1045,Z1045⟩,⟨Z1837,Z5679,Z1837,Z1837⟩,⟨(R u113 Z2507 113),Z6704,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3793,Z7579,Z392⟩,⟨Z1154,(R Z5095 u78 78),Z1154,Z1154⟩,⟨Z1991,Z6006,Z1991,Z1991⟩,⟨(R u49 Z2682 49),Z6879,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z602,(R (R Z4302 u60 60) u124 124),Z602,Z602⟩,⟨(R Z1330 u28 28),(R (R Z5244 u60 60) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6228,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u62 Z2963 62),Z7051,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨Z152,Z3417,(R Z7303 u16 16),Z152⟩,⟨Z929,(R (R Z4810 u60 60) u124 124),Z929,Z929⟩,⟨Z1584,(R (R Z5491 u60 60) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2326 109),Z6498,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z304,Z3610,(R Z7430 u88 88),Z304⟩,⟨Z1089,Z4990,Z1089,Z1089⟩,⟨Z1879,Z5732,Z1879,Z1879⟩,⟨(R u49 Z2523 49),(R Z6752 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3825,(R Z7653 u88 88),Z455⟩,⟨Z1187,(R Z5118 u78 78),Z1187,Z1187⟩,⟨Z2026,Z6066,Z2026,Z2026⟩,⟨(R u120 Z2763 120),(R Z6923 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4458 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1352,(R (R Z5295 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2204,Z6294,Z2204,Z2204⟩,⟨(R u107 Z3044 107),(R Z7137 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 (R u45 Z3115 45) 62),Z7142,(R u1 Z8 1)⟩,⟨Z676,Z4496,Z676,Z676⟩,⟨Z1378,Z5306,Z1378,Z1378⟩,⟨(R u43 Z2212 43),Z6306,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z162,Z3437,(R Z7311 u16 16),Z162⟩,⟨Z934,(R (R Z4835 u60 60) u124 124),Z934,Z934⟩,⟨Z1589,Z5509,Z1589,Z1589⟩,⟨(R u45 Z2331 45),Z6510,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z320,Z3635,Z7440,Z320⟩,⟨Z1095,(R (R Z4999 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1884,Z5746,Z1884,Z1884⟩,⟨(R u49 Z2528 49),(R Z6766 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z472,Z3868,(R Z7658 u88 88),Z472⟩,⟨(R Z1197 u88 88),(R Z5126 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,Z6102,Z2044,Z2044⟩,⟨Z2779,(R Z6930 u16 16),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3211,Z7189,(R u65 Z30 65)⟩,⟨Z761,(R (R Z4662 u60 60) u124 124),Z761,Z761⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (R Z5349 u60 60) u124 124),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u107 Z2234 107),Z6352,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z189,Z3491,(R (R (R Z7335 u16 16) u88 88) u95 95),Z189⟩,⟨Z985,(R (R Z4895 u60 60) u124 124),Z985,Z985⟩,⟨Z1742,(R (R Z5574 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6590,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z348,Z3690,(R Z7503 u88 88),Z348⟩,⟨Z1111,(R (R Z5044 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1943,(R (R Z5851 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2575,Z6797,Z2575,Z2575⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4040 u60 60) u124 124),Z7723,(R Z511 u78 78)⟩,⟨Z1261,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1261,Z1261⟩,⟨Z2076,Z6154,Z2076,Z2076⟩,⟨(R u120 Z2821 120),(R Z6963 u95 95),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,Z7239,(R u65 Z63 65)⟩,⟨(R Z825 u78 78),Z4746,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1500,(R (R Z5394 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u107 Z2270 107),Z6396,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3531,(R Z7367 u16 16),(R u65 Z239 65)⟩,⟨Z1019,Z4925,Z1019,Z1019⟩,⟨Z1782,(R (R Z5635 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2491 49),Z6642,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3758,(R Z7544 u95 95),(R Z375 u16 16)⟩,⟨(R Z1142 u88 88),(R Z5077 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1979,Z5980,Z1979,Z1979⟩,⟨(R (R Z2650 u56 56) u60 60),Z6850,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z565,(R Z4160 u78 78),Z7787,Z565⟩,⟨Z1307,Z5222,Z1307,Z1307⟩,⟨(R u120 Z2092 120),Z6200,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7003,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,Z7283,(R u65 Z117 65)⟩,⟨Z906,(R (R Z4781 u60 60) u124 124),Z906,Z906⟩,⟨Z1536,Z5455,Z1536,Z1536⟩,⟨(R u109 Z2314 109),(R Z6452 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z285,Z3578,Z7414,Z285⟩,⟨Z1065,Z4960,Z1065,Z1065⟩,⟨Z1853,Z5688,Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R Z6723 u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3810,Z7599,(R Z403 u88 88)⟩,⟨Z1159,(R Z5102 u78 78),Z1159,Z1159⟩,⟨Z1996,Z6016,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z6901 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z609,(R (R Z4358 u60 60) u124 124),Z609,Z609⟩,⟨(R u92 Z1337 92),Z5252,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2177,(R Z6242 u16 16),Z2177,Z2177⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7066 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3147 109),(R Z7174 u16 16),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),Z4534,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1384 u28 28),Z5327,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2217 43),(R Z6318 u95 95),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z167,Z3454,(R Z7318 u16 16),Z167⟩,⟨Z958,Z4848,Z958,Z958⟩,⟨(R Z1594 u32 32),Z5521,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6526,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z330,Z3652,Z7455,Z330⟩,⟨Z1099,(R (R Z5009 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1888,(R (R Z5799 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u49 Z2532 49),(R Z6773 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z480,Z3880,(R Z7683 u88 88),Z480⟩,⟨Z1202,(R Z5131 u78 78),Z1202,Z1202⟩,⟨Z2049,Z6116,Z2049,Z2049⟩,⟨Z2804,Z6935,Z2804,Z2804⟩⟩⟩,⟨⟨⟨Z35,Z3248,Z7197,Z35⟩,⟨(R Z775 u95 95),(R (R Z4683 u60 60) u124 124),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u96 (R u92 Z1456 92) 96),(R (R Z5360 u60 60) u124 124),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u107 Z2238 107),Z6366,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z193,Z3498,(R (R Z7339 u16 16) u88 88),Z193⟩,⟨Z990,(R Z4905 u78 78),Z990,Z990⟩,⟨Z1756,Z5591,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6610 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z352,Z3712,(R Z7510 u88 88),Z352⟩,⟨Z1115,(R (R Z5055 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1955,(R (R Z5867 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4112 u60 60) u124 124),(R Z7772 u95 95),(R u43 Z528 43)⟩,⟨Z1278,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1278,Z1278⟩,⟨Z2080,(R Z6169 u16 16),Z2080,Z2080⟩,⟨Z2831,(R Z6971 u88 88),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,Z7258,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4754 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u95 95),Z5402,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u107 Z2277 107),Z6414,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z258,Z3550,(R (R Z7375 u16 16) u95 95),Z258⟩,⟨(R u92 Z1029 92),Z4932,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1807,Z5646,Z1807,Z1807⟩,⟨(R u49 Z2496 49),Z6674,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z380,Z3762,(R (R Z7570 u88 88) u95 95),Z380⟩,⟨(R Z1147 u88 88),(R Z5082 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,Z5988,Z1984,Z1984⟩,⟨(R u120 Z2660 120),Z6854,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4178 u60 60) u78 78) u124 124),Z7792,(R Z589 u28 28)⟩,⟨Z1315,Z5230,Z1315,Z1315⟩,⟨Z2097,Z6214,Z2097,Z2097⟩,⟨(R u113 Z2924 113),Z7007,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3392,(R (R Z7295 u16 16) u88 88),(R u65 Z127 65)⟩,⟨Z921,Z4791,Z921,Z921⟩,⟨(R Z1540 u32 32),(R (R Z5461 u60 60) u124 124),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2319 109),(R (R Z6464 u88 88) u95 95),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3595,Z7419,(R Z294 u78 78)⟩,⟨Z1071,Z4970,Z1071,Z1071⟩,⟨Z1866,(R (R Z5695 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2516 113),(R Z6732 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,Z7603,(R u1 Z414 1)⟩,⟨Z1163,(R Z5108 u78 78),Z1163,Z1163⟩,⟨Z2006,Z6029,Z2006,Z2006⟩,⟨(R u113 Z2725 113),Z6908,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,Z4402,Z618,Z618⟩,⟨(R u92 Z1345 92),Z5263,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2195,(R Z6258 u16 16),Z2195,Z2195⟩,⟨(R (R Z2998 u124 124) u126 126),Z7086,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u62 Z3162 62) 64),(R Z7179 u16 16),(R u65 Z22 65)⟩,⟨Z724,Z4550,Z724,Z724⟩,⟨(R u92 Z1390 92),Z5333,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2225 43),Z6330,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z177,Z3460,(R (R Z7324 u16 16) u95 95),Z177⟩,⟨Z967,Z4870,Z967,Z967⟩,⟨(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),Z5531,(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6576,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z334,Z3671,Z7459,Z334⟩,⟨Z1103,(R (R Z5026 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u45 Z1904 45),(R (R Z5815 u60 60) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3884,Z7701,Z495⟩,⟨(R Z1222 u32 32),(R Z5143 u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2054,Z6126,Z2054,Z2054⟩,⟨(R Z2811 u56 56),Z6941,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3262 u95 95) u128 128),Z7211,(R u1 Z39 1)⟩,⟨Z810,Z4708,Z810,Z810⟩,⟨Z1468,(R (R Z5370 u60 60) u124 124),Z1468,Z1468⟩,⟨Z2242,Z6374,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z206 1),Z3505,(R (R Z7345 u16 16) u95 95),(R u1 Z206 1)⟩,⟨Z996,(R Z4915 u78 78),Z996,Z996⟩,⟨Z1771,(R (R Z5605 u60 60) u124 124),Z1771,Z1771⟩,⟨Z2476,(R Z6618 u95 95),Z2476,Z2476⟩⟩,⟨⟨Z357,Z3719,(R Z7531 u95 95),Z357⟩,⟨Z1128,(R Z5061 u78 78),Z1128,Z1128⟩,⟨Z1964,Z5962,Z1964,Z1964⟩,⟨(R u113 Z2605 113),(R Z6823 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4128 u78 78),Z7777,(R u107 Z545 107)⟩,⟨Z1287,Z5201,Z1287,Z1287⟩,⟨Z2084,Z6176,Z2084,Z2084⟩,⟨(R u120 Z2869 120),(R Z6976 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3345,Z7262,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨(R u45 Z2301 45),Z6422,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z267,Z3557,(R Z7399 u88 88),Z267⟩,⟨(R Z1038 u88 88),Z4939,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1827 107),Z5662,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2502 49),Z6694,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z386,Z3767,(R Z7574 u88 88),Z386⟩,⟨Z1151,(R Z5090 u78 78),Z1151,Z1151⟩,⟨Z1988,(R Z5998 u95 95),Z1988,Z1988⟩,⟨(R u120 Z2673 120),Z6870,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z596,(R (R Z4242 u60 60) u124 124),Z596,Z596⟩,⟨Z1325,Z5239,Z1325,Z1325⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6222,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,Z7023,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z141,Z3401,(R Z7300 u16 16),Z141⟩,⟨Z926,Z4798,Z926,Z926⟩,⟨(R u96 Z1556 96),Z5482,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3602,(R (R Z7426 u88 88) u95 95),(R Z298 u78 78)⟩,⟨Z1082,Z4979,Z1082,Z1082⟩,⟨Z1875,Z5719,Z1875,Z1875⟩,⟨(R u113 Z2520 113),(R Z6748 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R (R Z7635 u88 88) u95 95),(R u65 Z440 65)⟩,⟨Z1167,(R Z5114 u78 78),Z1167,Z1167⟩,⟨Z2021,Z6050,Z2021,Z2021⟩,⟨(R u62 Z2751 62),(R Z6919 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u45 Z633 45),Z4450,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u92 Z1349 92),(R (R Z5282 u60 60) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2201,(R Z6274 u16 16),Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R Z7112 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u62 Z3173 62) 64),(R Z7183 u16 16),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),(R (R Z4612 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 (R u92 Z1440 92) 96),Z5340,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u107 Z2229 107),Z6338,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3465,(R Z7328 u16 16),Z184⟩,⟨Z980,(R (R Z4880 u60 60) u124 124),Z980,Z980⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5553,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6585,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z343,Z3682,(R Z7489 u88 88),Z343⟩,⟨Z1107,Z5035,Z1107,Z1107⟩,⟨(R u109 Z1925 109),(R (R Z5836 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2556 113),Z6786,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3988,(R Z7708 u95 95),(R Z506 u78 78)⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5164 u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2062,(R Z6138 u95 95),Z2062,Z2062⟩,⟨(R u120 Z2817 120),Z6950,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,(R Z7229 u88 88),(R u1 Z43 1)⟩,⟨(R u96 Z820 96),Z4734,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1490,Z5389,Z1490,Z1490⟩,⟨(R u43 Z2247 43),Z6386,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,(R (R Z7362 u16 16) u95 95),(R u65 Z227 65)⟩,⟨Z1005,Z4921,Z1005,Z1005⟩,⟨Z1778,Z5626,Z1778,Z1778⟩,⟨(R Z2484 u128 128),Z6630,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z365,Z3735,Z7535,Z365⟩,⟨Z1138,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1138,Z1138⟩,⟨Z1972,Z5972,Z1972,Z1972⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4144 u78 78),Z7782,(R u107 Z556 107)⟩,⟨Z1302,Z5209,Z1302,Z1302⟩,⟨Z2088,(R Z6186 u88 88),Z2088,Z2088⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6983,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z7272,(R u1 Z100 1)⟩,⟨Z900,Z4768,Z900,Z900⟩,⟨(R u62 Z1526 62),Z5435,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u45 Z2308 45),Z6434,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z272,Z3570,Z7406,Z272⟩,⟨Z1056,Z4946,Z1056,Z1056⟩,⟨Z1841,Z5682,Z1841,Z1841⟩,⟨(R u113 Z2508 113),Z6713,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z394,Z3794,(R Z7580 u95 95),Z394⟩,⟨Z1155,(R Z5096 u78 78),Z1155,Z1155⟩,⟨Z1992,Z6008,Z1992,Z1992⟩,⟨(R u49 Z2688 49),(R Z6885 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4304 u60 60) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1333 u28 28),Z5246,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u62 Z2965 62),(R (R Z7056 u16 16) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z158,Z3418,(R Z7304 u16 16),Z158⟩,⟨Z930,(R (R Z4823 u60 60) u124 124),Z930,Z930⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨(R u109 Z2327 109),(R Z6501 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z307,Z3613,(R Z7431 u88 88),Z307⟩,⟨Z1090,Z4993,Z1090,Z1090⟩,⟨Z1880,(R (R Z5735 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2524 49),Z6755,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3830,(R Z7654 u88 88),Z459⟩,⟨Z1190,(R Z5119 u78 78),Z1190,Z1190⟩,⟨Z2029,Z6068,Z2029,Z2029⟩,⟨(R u120 Z2764 120),(R (R Z6924 u16 16) u95 95),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4459 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨Z2205,Z6296,Z2205,Z2205⟩,⟨(R u107 Z3045 107),Z7138,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41085 ok41085)
