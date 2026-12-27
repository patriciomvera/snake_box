import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 9003056039848619868208) (lf 57349)) (node (lf 417827) (lf 1144030866671910996) (lf 417827) (lf 417827)) (node (lf 35738222026781) (lf 116559775957036) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305045) (lf 7010609499510527197192) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907717) (lf 3342663) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 1143993478645547024) (lf 24741897609229) (lf 24741897609229)) (node (lf 55530505183301) (lf 954863182198341686) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577798375) (lf 8781532961585907662860) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3309941) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 783713199668314140) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 9150593976835685220424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 8707664924895688933396) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 1116979577059827742) (lf 1253401) (lf 1253401)) (node (lf 12685058197) (lf 783713200876404766) (lf 12685058197) (lf 12685058197)) (node (lf 1827033) (lf 950362886474530852) (lf 1827033) (lf 1827033)) (node (lf 16712130805) (lf 7010564478907416199204) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1335443) (lf 3162407) (lf 8781505966376422457404) (lf 1335443)) (node (lf 8412526040113556504708) (lf 6862873421732043227152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244511) (lf 9150422825756193669166) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272225) (lf 6272559594774731063308) (lf 15101272225) (lf 15101272225))) (node (node (lf 13624500363) (lf 3539279) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 6420178589958019465240) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 136351656640566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908967) (lf 6936714440123032567822) (lf 1908967) (lf 1908967))) (node (node (lf 9731940489) (lf 878285499884830736) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 819750793317302300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695949) (lf 9150593980134220103758) (lf 1695949) (lf 1695949)) (node (lf 1908913) (lf 846766900637040676) (lf 1908913) (lf 1908913))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 9150422816960100646942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 1071972721200316458) (lf 6510288969) (lf 6510288969)) (node (lf 8523800687) (lf 6936741474914936373286) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10000375941) (lf 3326257) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 6715326490739862650896) (lf 15637733513) (lf 15637733513)) (node (lf 69823216672799) (lf 9150593962542034059310) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 8781388846397831544844) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3539291) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 95667712540696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 136351925076026) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 765699907515662356) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 878304192119652376) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816619602099) (lf 102258876825628) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843345) (lf 950352988990685192) (lf 1843345) (lf 1843345)) (node (lf 13724918087124272316468) (lf 882802294725836848) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10478164998020038557708) (lf 900827140340645946) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16711606425) (lf 9150512888952648220702) (lf 16711606425) (lf 16711606425)) (node (lf 761939) (lf 1071979319478042684) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 6936768498711723900970) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 810727102059282448) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196298398) (lf 112162266251316) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 6936768482219049484300) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 3211625) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 1116976278525181976) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 1117005965339246656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676909) (lf 9002749779680795328532) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 109964249595932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412501) (lf 1144026463994478620) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 950352989795991572) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 9002758795676143108132) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559963) (lf 9150395803058917769260) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056415) (lf 846764700003172360) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 9003083058147849257002) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 8560136024794692288562) (lf 1106053)) (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (node (lf 35738221977629) (lf 139649520484396) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 8781496930589865377800) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 112159850332176) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115941660810297348) (lf 1144014369366474806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 720657313769357326) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225005488064806924) (lf 3424633) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 7010555477762724118670) (lf 927828389891653660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322848423038629232654) (lf 139651399532616) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203773485231) (lf 8707709960891962720276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056275853262856) (lf 13087522846) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16443154581) (lf 6862999530218191224862) (lf 16443154581) (lf 16443154581)) (node (lf 1728711) (lf 1062972118612672548) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 7231970443788607258660) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3309863) (lf 8707908141265799938108) (lf 872488965)) (node (lf 10847144912192639614982) (lf 783705503086903312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956087) (lf 11677466670) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 8707529812508821061644) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 3473749) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059277) (lf 7526983234382605828120) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302181895) (lf 12482773050) (lf 5302181895) (lf 5302181895)) (node (lf 1908965) (lf 6936741461720796839950) (lf 1908965) (lf 1908965))) (node (node (lf 11879456905) (lf 878288798419763216) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 927837185984806940) (lf 11879702701) (lf 11879702701)) (node (lf 1843407) (lf 139651802185806) (lf 1843407) (lf 1843407)) (node (lf 16577896691) (lf 765703206855852070) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959660571) (lf 13087703092) (lf 3959660571) (lf 3959660571)) (node (lf 12282388647) (lf 918821190502973470) (lf 12282388647) (lf 12282388647)) (node (lf 5973286937) (lf 1004406082808283184) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889919) (lf 8560081975002093977638) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 9371657637358869921808) (lf 15637717129) (lf 15637717129)) (node (lf 105015911309487) (lf 100067638165556) (lf 105015911309487) (lf 105015911309487)) (node (lf 8929278100447367282850) (lf 6936723446222775697420) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 7379508360984463310872) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101532535098123534344) (lf 927851479636181056) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846282987) (lf 855771900063236116) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 918841536568459288) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213631667) (lf 109955995140124) (lf 133603213631667) (lf 133603213631667)) (node (lf 679955) (lf 1004392886252634124) (lf 679955) (lf 679955)) (node (lf 134706483601589) (lf 1098976176351641650) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399822) (lf 12483584058) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2039961) (lf 9150593953745941037086) (lf 2039961) (lf 2039961)) (node (lf 1007711) (lf 6567671468958578475016) (lf 1007711) (lf 1007711)) (node (lf 3293443) (lf 8781442906086034505770) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 819734301314039824) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592317) (lf 123157382692916) (lf 4362592317) (lf 4362592317)) (node (lf 15906676933) (lf 8781442889593360089100) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585063) (lf 9150503878454858579992) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249052438445024641036) (lf 14227767360) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 6494019607249497178132) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 286748) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 1144030862041055260) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 122606687879206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 8560054952304818077732) (lf 16712130791) (lf 16712130791))) (node (node (lf 123705863954585) (lf 954875282128011340) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276715) (lf 100067101294636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 8781388844198808289288) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 8560090987698906873904) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 8560172053591711318066) (lf 1597573)) (node (lf 10773348927598900822020) (lf 16644595832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 103916332548268) (lf 98967723868206) (lf 103916332548268) (lf 103916332548268)) (node (lf 1843423) (lf 5460875833932270125068) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3440973) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350157) (lf 123154966773776) (lf 33538393350157) (lf 33538393350157)) (node (lf 117111478853765) (lf 9150512902146787754038) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 747685508603494414) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992845) (lf 3187075) (lf 88520417992845) (lf 88520417992845)) (node (lf 8781505959783715618958) (lf 10603446300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 116561923440716) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 9002866873271107174420) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780631) (lf 837764099630121004) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 6863008537417445982238) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 1004406082137194534) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 9002857874867945439268) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 9003083092232709718120) (lf 2483134469)) (node (lf 15503515783) (lf 900799095143366672) (lf 15503515783) (lf 15503515783)) (node (lf 34638576148527) (lf 9150503890549486485550) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 855771899526365196) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3408215) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812916909) (lf 6862963498122637312024) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503794375) (lf 109963645616186) (lf 15503794375) (lf 15503794375)) (node (lf 2040041) (lf 6936777490517815869454) (lf 2040041) (lf 2040041))) (node (node (lf 3422773267) (lf 900827137522073616) (lf 3422773267) (lf 3422773267)) (node (lf 1450157) (lf 1144009971319816220) (lf 1450157) (lf 1450157)) (node (lf 1679561) (lf 136353669906516) (lf 1679561) (lf 1679561)) (node (lf 16577880243) (lf 1071947981517602854) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550660251) (lf 900827140072210486) (lf 12550660251) (lf 12550660251)) (node (lf 16577454263) (lf 1116979577060065310) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 950367286131720252) (lf 16711885013) (lf 16711885013)) (node (lf 1148555359906676926) (lf 7010609516003201613862) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 1044931881714614408) (lf 9150359758868735950864) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 140200551866543) (lf 900818886352961588) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047258181) (lf 6567806579146423091212) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 819738699360550936) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012101) (lf 13422362688) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 1071944682177413140) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 123151745286172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 1004406080392364044) (lf 1728659) (lf 1728659)) (node (lf 134705544077493) (lf 1062952876890751036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105014166282395) (lf 116559171977280) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576115755) (lf 139648580960286) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 6936615357632695353352) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 7010609518202224869418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913990596238000266) (lf 9150422809263519252496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1597507) (lf 7527109351664846848054) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 7010609501709550452748) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 3309933) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221931) (lf 8265096191712208519192) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906480331) (lf 17046683712) (lf 15906480331) (lf 15906480331)) (node (lf 13503584176538450182190) (lf 6936768486617095995412) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10268893331) (lf 139651063988252) (lf 10268893331) (lf 10268893331)) (node (lf 12148170917) (lf 6641602572536254922782) (lf 12148170917) (lf 12148170917)) (node (lf 974937) (lf 122607493185586) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 6936768495413189017636) (lf 17114783975) (lf 17114783975))) (node (node (lf 1008894837821472912) (lf 13691805772) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224227824150620029098) (lf 11543248940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956932425629850) (lf 6936741458422261956616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293461) (lf 8560136023695180660784) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 9003074055346641010738) (lf 1597575)) (node (lf 15369347237) (lf 17047249022) (lf 15369347237) (lf 15369347237)) (node (lf 12685050028) (lf 9150404811357684154414) (lf 12685050028) (lf 12685050028)) (node (lf 1843297) (lf 6936615359831718608908) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3408207) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 83567178907672) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670172896167502018) (lf 116560447045686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843598311496) (lf 882793497424855054) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 97316511015049) (lf 3383707) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622097) (lf 1116987273641295900) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405532717199) (lf 9372062994310682837068) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958065) (lf 747687708834709540) (lf 1958065) (lf 1958065))) (node (node (lf 14563877013) (lf 878304193596047406) (lf 14563877013) (lf 14563877013)) (node (lf 34638307680279) (lf 9150404802561591132190) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288981) (lf 950363986388828202) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 8707908128071660404772) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 1116971880478375952) (lf 11208532105) (lf 11208532105)) (node (lf 69823216705583) (lf 9371873826633658515502) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 6936714439023520940044) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 783709902341521432) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646665) (lf 113262180548666) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 8707709957593427836942) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 13087408144) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 1144013269854748700) (lf 32439284441139) (lf 32439284441139)) (node (lf 1679505) (lf 139653010145376) (lf 1679505) (lf 1679505)) (node (lf 66528306159701) (lf 882798996190953514) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478020865789331144716) (lf 12215148598) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12282405017) (lf 109961766567966) (lf 12282405017) (lf 12282405017)) (node (lf 16711885001) (lf 1062952873400983612) (lf 16711885001) (lf 16711885001)) (node (lf 8523817025) (lf 8781496947082539794470) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 783705504295010320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833759) (lf 12080119860) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 8707628891700623392780) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3260771) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123601455) (lf 900803493190172696) (lf 61027123601455) (lf 61027123601455)) (node (lf 7181295691) (lf 13690830912) (lf 7181295691) (lf 7181295691)) (node (lf 1639370194860933164) (lf 6567779561946705330196) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136283269) (lf 100066497314844) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661834773) (lf 13422362652) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762089264516544363790356) (lf 950352989393338382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1103514964915290292) (lf 1044939577892864062) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014032031887) (lf 1335360) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550600218) (lf 7379508371979579588652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 6936642379230459625480) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 8781496949281563050026) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9731907719) (lf 3227973) (lf 9731907719) (lf 9731907719)) (node (lf 33538393350187) (lf 927820693310537744) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8781496932788888633356) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600842271574581174406) (lf 3342703) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 136349643374616) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 8265096218100487585864) (lf 15906611405) (lf 15906611405)) (node (lf 17114718443) (lf 8707655917696434176020) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460787) (lf 94568603549726) (lf 134702859460787) (lf 134702859460787)) (node (lf 581655) (lf 122608298491966) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 8707655926492527198244) (lf 2039929) (lf 2039929))) (node (node (lf 123156108083344) (lf 13826023502) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227823600260169882) (lf 9150503889449974857772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 7010555456314998652936) (lf 6510321693) (lf 6510321693)) (node (lf 3473689) (lf 8707718983484380266544) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 9003074054247129382960) (lf 90117)) (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 33539064504349) (lf 9371900847131911159852) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305037) (lf 7231970428395444469768) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004101) (lf 3375433) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 9150485859658302554128) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336097181701) (lf 1008906378532094006) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257863) (lf 8707908114877520871436) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 3342709) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 86865713807388) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 123158724870216) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 9002812830075578630164) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261021641035644936) (lf 1116979577060089886) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16443220149) (lf 9150368773764572102686) (lf 16443220149) (lf 16443220149)) (node (lf 1777863) (lf 1004406082002976804) (lf 1777863) (lf 1777863)) (node (lf 16712114409) (lf 8707664933691781955620) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8560172059089269456956) (lf 1597587)) (node (lf 1368103) (lf 684626312492679184) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 102266258800686) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 6493920523659648335884) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 6641539518842936737816) (lf 103915460059301) (lf 103915460059301)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 8707601871202370748430) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715085) (lf 89619861569552) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430800) (lf 95661806960668) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101190345) (lf 123159127523406) (lf 15101190345) (lf 15101190345)) (node (lf 130857723297968) (lf 855774099891798052) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 2080612379) (lf 1144021519413788718) (lf 2080612379) (lf 2080612379)) (node (lf 11437512780695877238806) (lf 102265185058846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 1098994318964588586) (lf 8120967257) (lf 8120967257)) (node (lf 8523735103) (lf 8560054953404329705510) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1450149) (lf 711647910256951312) (lf 1450149) (lf 1450149)) (node (lf 69823216607263) (lf 123156980039726) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 9002749775282748817420) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 6715425574329711493144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9372062984415078187066) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 792721505279934484) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944596496389) (lf 89620398735384) (lf 15944596496389) (lf 15944596496389)) (node (lf 133602945179827) (lf 1008908577555300380) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008919579920498832) (lf 855758701561626632) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 13724904574675183108148) (lf 1044931881311469616) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302559) (lf 918841538850160698) (lf 1302559) (lf 1302559)) (node (lf 1482905) (lf 113260301500446) (lf 1482905) (lf 1482905)) (node (lf 761931) (lf 1098994320172548156) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 7231916403891613597738) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3277119) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 9150395787665754980368) (lf 129204361732267) (lf 129204361732267)) (node (lf 1144019320927797406) (lf 7822347327737772490804) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638241477) (lf 7231916387398939181068) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3228009) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585067) (lf 10201071640) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679437) (lf 13825065024) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 6567788569145960087572) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087049461892) (lf 112163272884252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661720085) (lf 13825064988) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 950362885400789012) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 6494019616045590200356) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843072142) (lf 954873085252239432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528627387) (lf 98967589650476) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826971) (lf 6272631650169745866760) (lf 1826971) (lf 1826971)) (node (lf 3260685) (lf 6936777509209513541680) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 8781496953679609561138) (lf 1138821)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (node (lf 35738221912093) (lf 7379508373079091216430) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 9002857859474782650376) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3539273) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 9150512881256066826256) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 109963377180726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 6051198666989325418510) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225005488064806920) (lf 3449251) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8781505959783715651750) (lf 954849988058529820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879339945998) (lf 9150512914241415659596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203773452495) (lf 8781496937186935144468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056275853246472) (lf 810742501865848876) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 103915996881045) (lf 810734798640676894) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023635) (lf 1071972720797663268) (lf 2023635) (lf 2023635)) (node (lf 8523833451) (lf 8560136017098110894116) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 8781695117560772362300) (lf 2483101701)) (node (lf 12282355879) (lf 810727101253779472) (lf 12282355879) (lf 12282355879)) (node (lf 35738356146207) (lf 1144009971319963694) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 738678309214519308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 3490133) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884139) (lf 7600770210677578252312) (lf 130304812884139) (lf 130304812884139)) (node (lf 6912794631) (lf 1144016568389730362) (lf 6912794631) (lf 6912794631)) (node (lf 136904835899593) (lf 6936768483318561112078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879587985) (lf 878301992559493136) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 954858784151683100) (lf 1450159) (lf 1450159)) (node (lf 15101190289) (lf 9150593983432754987092) (lf 15101190289) (lf 15101190289)) (node (lf 16846332147) (lf 792724804620124198) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 1144021519816441908) (lf 3959676955) (lf 3959676955)) (node (lf 16577388723) (lf 927828389891932190) (lf 16577388723) (lf 16577388723)) (node (lf 8120901657) (lf 1062972119417978928) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824383) (lf 9002803832771928522790) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 6420241635954756255760) (lf 1450121) (lf 1450121)) (node (lf 105015911309471) (lf 8264979113515059462196) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 7231871351402665394188) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3473761) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637904994347) (lf 7527082313574408159256) (lf 34637904994347) (lf 34637904994347)) (node (lf 13490512069) (lf 954873077803057216) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 882793497827508244) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213598867) (lf 112155286831132) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 950352989259120652) (lf 1745107) (lf 1745107)) (node (lf 136905641205973) (lf 855787294031331388) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777367054) (lf 13087752250) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136351657132184) (lf 123155906297886) (lf 136351657132184) (lf 136351657132184)) (node (lf 680011) (lf 6936606350433440595976) (lf 680011) (lf 680011)) (node (lf 3318163) (lf 9002803834970951778346) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 9150404794865009737744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362592305) (lf 136351522422836) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 9002803818478277361676) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3178861) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 112160387203096) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 15033172032) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438324303) (lf 6936741465019331723284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691192343) (lf 1335324) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950764785684) (lf 15033171996) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9002984002601856041108) (lf 116009886548010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 8707628904894762926116) (lf 16712130743) (lf 16712130743))) (node (node (lf 123705863954577) (lf 954875284275494988) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911211163) (lf 7822257251347178405932) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 9002749773083725561864) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 9002812845468741419056) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8781532982476628590642) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1144050655733727352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916332548268) (lf 6863008546213539004462) (lf 103916332548268) (lf 103916332548268)) (node (lf 1827023) (lf 720654015100207116) (lf 1827023) (lf 1827023))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 59927477755949) (lf 136349106503696) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377247941) (lf 113261912113206) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 792721504877281294) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 810742494416699420) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 9150593979034708475980) (lf 13893165199) (lf 13893165199)) (node (lf 1958125) (lf 8560172037099036901396) (lf 1958125) (lf 1958125))) (node (node (lf 88520954912905) (lf 878304193461829676) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 819741997895434270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 950356289807319082) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 8707718976887310499876) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 918813493921284112) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148511) (lf 112161863598126) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 882793497290637324) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512007) (lf 9150503897146556252218) (lf 13490512007) (lf 13490512007)) (node (lf 1908937) (lf 7010609502809062080526) (lf 1908937) (lf 1908937))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 837768490630152220) (lf 11879686289) (lf 11879686289)) (node (lf 13758963857) (lf 139652204838996) (lf 13758963857) (lf 13758963857)) (node (lf 16846315699) (lf 792727003643379754) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 918841538581725238) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 10603724830) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 1044951124644003900) (lf 14564368537) (lf 14564368537)) (node (lf 1148553160883421374) (lf 7231970444888118886438) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 94567664025616) (lf 1400875) (lf 1400875)) (node (lf 140200551866527) (lf 918833285130879028) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258149) (lf 6936741460621285212172) (lf 7047258149) (lf 7047258149))) (node (node (lf 43431850270731) (lf 3162467) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941189316623) (lf 7822239225953552613400) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 927853678659469376) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 1098966279941685268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061900174174208146) (lf 136347495432220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 855760900584882188) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 1071960076145508412) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88521357582479) (lf 116553870237760) (lf 88521357582479) (lf 88521357582479)) (node (lf 94902964506261946789871642) (lf 7600842279266732589100) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 614427) (lf 720657313366704136) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 7231970447087142141994) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 102264245534736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 565315) (lf 7600896327959819272246) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 7231970430594467725324) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3342701) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 9150539907251877609496) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980237) (lf 9150503904843137646664) (lf 13758980237) (lf 13758980237)) (node (lf 13503516619794991923246) (lf 7010555462912068419604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671562903) (lf 819744752982736926) (lf 10671562903) (lf 10671562903)) (node (lf 12148170901) (lf 6862963501421172195358) (lf 12148170901) (lf 12148170901)) (node (lf 729111) (lf 103364831109180) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 7010555471708161441828) (lf 17114783927) (lf 17114783927))) (node (node (lf 123156108132504) (lf 1144026463994478627) (lf 123156108132504) (lf 123156108132504)) (node (lf 9224227824150620029082) (lf 7527172396562072010796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 7010528434717234380808) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 8707709976285125509168) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 7231979464182001549372) (lf 1204363)) (node (lf 12148056197) (lf 684626310076760080) (lf 12148056197) (lf 12148056197)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 8707502790911056789516) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3440975) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 954846689523630104) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 9371900852629469298742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843598295112) (lf 1071944681774759950) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 9731956873) (lf 3473791) (lf 9731956873) (lf 9731956873)) (node (lf 35737416605713) (lf 11543085084) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532684431) (lf 139651667968076) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941737) (lf 765702107344224292) (lf 1941737) (lf 1941737))) (node (node (lf 10805780617) (lf 107214061174830) (lf 10805780617) (lf 10805780617)) (node (lf 65425170161703) (lf 100066161770526) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385289) (lf 950367284923760682) (lf 5973385289) (lf 5973385289)) (node (lf 1144052310303654074) (lf 8781695104366632828964) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 9663905808) (lf 1450151) (lf 1450151)) (node (lf 69823216705567) (lf 9150539919346505515054) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 7010501415318493364236) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098436) (lf 3359067) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 7600842268271616311320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 9150539925943575281722) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 8781496933888400261134) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 1144021517400522768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 100059853537308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843401) (lf 139654620758136) (lf 1843401) (lf 1843401)) (node (lf 64329148440629) (lf 1071950180540858410) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711606453) (lf 9150503881753393463326) (lf 16711606453) (lf 16711606453)) (node (lf 14564270233) (lf 1062972120223285308) (lf 14564270233) (lf 14564270233)) (node (lf 8523620417) (lf 8781695105466144456742) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 9150368766067990708240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551768223) (lf 7822320306140008218676) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564517) (lf 8781415867995595816972) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 3309923) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060943) (lf 918817891968090136) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 1144026463994478656) (lf 13893214411) (lf 13893214411)) (node (lf 13429720636300764741676) (lf 6936714443421567451156) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810731505810817156) (lf 107214597963804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299827) (lf 927853678659469340) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 846754800841752590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027413064843444) (lf 6494001601647080685604) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 105014031999119) (lf 548928) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178115550791936065562) (lf 7527082324569524437036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810635) (lf 9002677715489687502856) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 9002857878166480322602) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10268778631) (lf 3260741) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131661) (lf 1008885487811166224) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 9371783759039157452854) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9002857861673805905932) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971431) (lf 9372062965723380514840) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738445) (lf 9150539933640156676168) (lf 14832738445) (lf 14832738445)) (node (lf 16040943791) (lf 9002803822876323872788) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 950352990869733412) (lf 974871) (lf 974871)) (node (lf 8121131113) (lf 8781442902787499622436) (lf 8121131113) (lf 8121131113))) (node (node (lf 303139) (lf 14227767331) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 112161729380396) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 8781442887394336833544) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 9002866888664269963312) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90119) (lf 3473693) (lf 9003083061446384140336) (lf 90119)) (node (lf 1368227) (lf 15033172003) (lf 1368227) (lf 1368227)) (node (lf 33539064438813) (lf 123156845821996) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832804045) (lf 8560136001704948105224) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268844169) (lf 3408201) (lf 10268844169) (lf 10268844169)) (node (lf 33538124898317) (lf 109960827043856) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734412128261) (lf 1116992771199598646) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 9003056020057410568204) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 3252619) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 900806791724777500) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 136352864600136) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 7010609506107596963860) (lf 16040714415) (lf 16040714415))) (node (node (lf 10330573011789929414664) (lf 1116999920575774750) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148056213) (lf 95668115193886) (lf 12148056213) (lf 12148056213)) (node (lf 2023641) (lf 1004407181514620964) (lf 2023641) (lf 2023641)) (node (lf 16712114393) (lf 9002812838871671652388) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 8707746011679214305340) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 83572547584016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35738356211759) (lf 9371783754641110941742) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 6936642381429482881036) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 711652308303462424) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302198343) (lf 900822184887844922) (lf 5302198343) (lf 5302198343)) (node (lf 16712016103) (lf 9002749776382260445198) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456909) (lf 79169333723152) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381414416) (lf 900815587817930780) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1695945) (lf 136353267253326) (lf 1695945) (lf 1695945)) (node (lf 1990771) (lf 1071946882005975076) (lf 1990771) (lf 1990771))) (node (node (lf 1946378259) (lf 1116999922052169780) (lf 1946378259) (lf 1946378259)) (node (lf 11437512784544503480342) (lf 9371783745845017919518) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288921) (lf 846773492539424816) (lf 6510288921) (lf 6510288921)) (node (lf 115457101795695841518534718) (lf 9002776811174164250662) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 13221601413) (lf 13221601413)) (node (lf 1351817) (lf 9150296708473952649232) (lf 1351817) (lf 1351817)) (node (lf 96114251527134608856891438) (lf 136351119769646) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990851) (lf 6272640659568023879692) (lf 1990851) (lf 1990851))) (node (node (lf 774698310208405636) (lf 3375457) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 6862999526919656341528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532535098123534404) (lf 139650460008506) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 801728704534691860) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 107212584779800) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816485367955) (lf 1116994970222805020) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 87970326142988) (lf 696403) (lf 696403)) (node (lf 136905641320661) (lf 1071953479075741744) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960965571011592206) (lf 954870335869190202) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2039989) (lf 9371873817837565493278) (lf 2039989) (lf 2039989)) (node (lf 1007709) (lf 1044957721847988286) (lf 1007709) (lf 1007709)) (node (lf 3252619) (lf 8560081977201117233194) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 98965710602256) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371806279240076607646) (lf 113261777895476) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638241445) (lf 8560081960708442816524) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3260777) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810447) (lf 7822320290746845429784) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 1008922871206674496) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 6936723450620822208532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087250813060) (lf 116559171977244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524299813) (lf 1117009263874179100) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406084) (lf 116009483894820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 6936741473815424745508) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399648939) (lf 9371756731943835041836) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 6567779555349635563528) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 7010564485504485965872) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 9002857882564526833714) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1144037463741677664) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 33538661785629) (lf 7822230230848925761582) (lf 33538661785629) (lf 33538661785629)) (node (lf 1040479) (lf 8781505937789120135176) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 113259361976336) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 9150503894947532996662) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 6936642382528994508814) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225005488064790536) (lf 3506553) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8781442908838841073806) (lf 1008893184392282140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879339913230) (lf 113263388508236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203773452463) (lf 9002857866071852417044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929301) (lf 878300894926897196) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702859460773) (lf 9150395795362336374814) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023647) (lf 950352991003951142) (lf 2023647) (lf 2023647)) (node (lf 8523833403) (lf 8707709969688055742500) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 8781713131959281877052) (lf 4630585349)) (node (lf 15503581351) (lf 819734300642738192) (lf 15503581351) (lf 15503581351)) (node (lf 69823350956079) (lf 9150485876150976970798) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 792721504743063564) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3539285) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 86871619387416) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 7822320309438543102010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 7010555459613533536270) (lf 16712016101) (lf 16712016101))) (node (node (lf 6493974569610265067656) (lf 878304191582781456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879702673) (lf 1116988373152940060) (lf 11879702673) (lf 11879702673)) (node (lf 1695889) (lf 123159530176596) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 846768000148668454) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 878304194132918326) (lf 10671579283) (lf 10671579283)) (node (lf 12819292327) (lf 954849988058808350) (lf 12819292327) (lf 12819292327)) (node (lf 15101272277) (lf 1098975073886953520) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443678942) (lf 6936777503711955402790) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1908913) (lf 6641602564839673528336) (lf 1908913) (lf 1908913)) (node (lf 140200551866551) (lf 9150422829054728552500) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315726437) (lf 8560036924712169029644) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3490145) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349391) (lf 7600869289869380583448) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490512009) (lf 1008916274136809536) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1044923084413141012) (lf 16040943787) (lf 16040943787))) (node (node (lf 83417800140907063963435012) (lf 1008913529116033048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 113254932676636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 1004399483322499084) (lf 1728707) (lf 1728707)) (node (lf 136905641205941) (lf 882808891795603516) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86441664369572064459407374) (lf 109964249595968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 136350046027806) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 7010393326728413020168) (lf 1007699) (lf 1007699)) (node (lf 3326211) (lf 6936777505910978658346) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 100065222246416) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362575921) (lf 139650057355316) (lf 4362575921) (lf 4362575921)) (node (lf 16443547845) (lf 6936777489418304241676) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3195245) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585039) (lf 7822347312344609701912) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124504285601153036) (lf 16643981376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438291535) (lf 7231889370199221420052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691241495) (lf 548892) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764670996) (lf 16643981340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 729171) (lf 122607358967856) (lf 729171) (lf 729171)) (node (lf 17114783987) (lf 8781415881189735350308) (lf 17114783987) (lf 17114783987))) (node (node (lf 123705863905425) (lf 1117004868713644108) (lf 123705863905425) (lf 123705863905425)) (node (lf 138001528610987) (lf 102266124582956) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 6936723444023752441864) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 7010609521500759752752) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8781695112063214223410) (lf 1204359)) (node (lf 12148121765) (lf 1144050657881211000) (lf 12148121765) (lf 12148121765)) (node (lf 12685099188) (lf 819750793988456494) (lf 12685099188) (lf 12685099188)) (node (lf 2089183) (lf 6051171644292049518604) (lf 2089183) (lf 2089183))) (node (node (lf 10403029131) (lf 3490125) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 9372062961325334003728) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361843598311524) (lf 801728704132038670) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 35737416622125) (lf 837764092583575580) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714383) (lf 123158993305676) (lf 16040714383) (lf 16040714383)) (node (lf 1958121) (lf 8781532965983954173972) (lf 1958121) (lf 1958121))) (node (node (lf 10805780629) (lf 13087637548) (lf 10805780629) (lf 10805780629)) (node (lf 1499191) (lf 7600878300367170224158) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 950357389318963242) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816699) (lf 9002866882067200196644) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 927820693310242832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 9150512897748741242926) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 6272631652368769122316) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3473751) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 9371720692151699734552) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503843527) (lf 112162668904506) (lf 15503843527) (lf 15503843527)) (node (lf 16712016073) (lf 7231970431693979353102) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 1116999919636250640) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 1116991671687872540) (lf 1450129) (lf 1450129)) (node (lf 1843405) (lf 136354475212896) (lf 1843405) (lf 1843405)) (node (lf 9224480056519836713138) (lf 846770199171924010) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 837756402512576650) (lf 954870335600754742) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653868811560468630) (lf 1144001175226941470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1062952873400885308) (lf 16711950553) (lf 16711950553)) (node (lf 9408965512754617893054) (lf 8560136018197622521894) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 6715398548333900709904) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015642808479) (lf 927840484519837748) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315693637) (lf 7231889365801174908940) (lf 7315693637) (lf 7315693637))) (node (node (lf 43431850270727) (lf 3195235) (lf 43431850270727) (lf 43431850270727)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 1008918473160097856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 6125057704176870785044) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 1144021517937393688) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 524316) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 882782498349154316) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498612) (lf 1098981673909780540) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 105014166282391) (lf 123158389325888) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 95669054717996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007643) (lf 6051198663690790535176) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 8560136020396645777450) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 900799095143661584) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 7822257256844736544822) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 8560136003903971360780) (lf 7449944167) (lf 7449944167))) (node (node (lf 7600842263877932630150) (lf 3244399) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 116558433779736) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 112163608428616) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 7231916391796985692180) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893319) (lf 878301993499017246) (lf 10268893319) (lf 10268893319)) (node (lf 16443154611) (lf 7822194193255813709854) (lf 16443154611) (lf 16443154611)) (node (lf 680007) (lf 116011094507580) (lf 680007) (lf 680007)) (node (lf 16577781943) (lf 7231916400593078714404) (lf 16577781943) (lf 16577781943))) (node (node (lf 123156108132496) (lf 1144026463994478659) (lf 123156108132496) (lf 123156108132496)) (node (lf 9224227824150619963546) (lf 7822320301741961707564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321749) (lf 8781415865796572561416) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 8781496952580097933360) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 8560145037491505184828) (lf 1335435)) (node (lf 15369281669) (lf 6641512492847125954576) (lf 15369281669) (lf 15369281669)) (node (lf 35738356244535) (lf 9371765740242601426990) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305049) (lf 9002650696090946486284) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 10200776728) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 6493992582353198022670) (lf 16712016103) (lf 16712016103))) (node (node (lf 97317584773263) (lf 3277185) (lf 97317584773263) (lf 97317584773263)) (node (lf 1369129474381430828) (lf 1144008871808172060) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8781650092016033906830) (lf 116562057658446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906709681) (lf 792723705108496420) (lf 15906709681) (lf 15906709681))) (node (node (lf 14563942553) (lf 918841538044854318) (lf 14563942553) (lf 14563942553)) (node (lf 11437260579116744491030) (lf 9371765731446508404766) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901717) (lf 1044951123436044330) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 9003074047650059616292) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 1368201) (lf 1143993478645252112) (lf 1368201) (lf 1368201)) (node (lf 34638307647519) (lf 116559910174766) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 8560027917512914272268) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3391835) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 7822203197156533583896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 116560715481146) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 738678309751390228) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220629) (lf 107212584484888) (lf 1220629) (lf 1220629)) (node (lf 92487031319405306755432466) (lf 1008906378532012060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101141137) (lf 630578720192692232) (lf 15101141137) (lf 15101141137)) (node (lf 66528306045013) (lf 846773497706807344) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10478164998020038606868) (lf 1144021519950659638) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1499289) (lf 112160789856286) (lf 1499289) (lf 1499289)) (node (lf 16711884953) (lf 1071960072789844028) (lf 16711884953) (lf 16711884953)) (node (lf 8120967233) (lf 9003083055948826001446) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 95667175669776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 860289795624386718) (lf 109963242962996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778560549) (lf 9002776796880513089548) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3342691) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743847) (lf 927825091357048856) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772262603) (lf 954876376337989696) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 7010501419716539875348) (lf 15906726061) (lf 15906726061))) (node (node (lf 954846693886673028) (lf 107214866432028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 29140480991253) (lf 1008918473160097820) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 116009215361044) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 6567788577942053109796) (lf 2023543) (lf 2023543))) (node (node (lf 8191075032088930599054) (lf 1597504) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105016045559987) (lf 7600869300864496861228) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 738678308946083848) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 8781695107665167712298) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490004103) (lf 3293509) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416811) (lf 1116971880478670864) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 918834384642506806) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8707718963693170966540) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 139648178307096) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906480269) (lf 116561655005256) (lf 15906480269) (lf 15906480269)) (node (lf 17114718439) (lf 6936777493816350752788) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282224791) (lf 954870333990141982) (lf 12282224791) (lf 12282224791)) (node (lf 134702322573461) (lf 6715398556030482104350) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 950356289404665892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 9002803831672416895012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (node (lf 35738222026805) (lf 113261241024556) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241820701) (lf 6936777487219280986120) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 8707746005082144538672) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 7010609522600271380530) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 15033720928) (lf 1400995) (lf 1400995)) (node (lf 35738221977645) (lf 136350985551916) (lf 35738221977645) (lf 35738221977645)) (node (lf 123160135106764) (lf 8707709954294892953608) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 13490135177) (lf 3424585) (lf 13490135177) (lf 13490135177)) (node (lf 59927477723179) (lf 9150503874056812068880) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 12214337590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 9003074034455920082956) (lf 16577847527) (lf 16577847527))) (node (node (lf 1224988445433233416) (lf 3375481) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 918821190502694940) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339946054) (lf 9372062992111659581512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203773485263) (lf 8560136008302017871892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1261056275853262868) (lf 10940039198) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16443154597) (lf 9371729702649489375262) (lf 16443154597) (lf 16443154597)) (node (lf 1777815) (lf 1044925280483434532) (lf 1777815) (lf 1777815)) (node (lf 1121531563521933528) (lf 7010609514903689986084) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1089541) (lf 3260711) (lf 8781532987974186729532) (lf 1089541)) (node (lf 10847144907794593103878) (lf 711647907975233552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356211743) (lf 927837185984954414) (lf 35738356211743) (lf 35738356211743)) (node (lf 942181) (lf 7231790286609372577804) (lf 942181) (lf 942181))) (node (node (lf 15944059559947) (lf 3424597) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 7379409281792660979736) (lf 130303739125925) (lf 130303739125925)) (node (lf 6912860231) (lf 918836583665762362) (lf 6912860231) (lf 6912860231)) (node (lf 16712016101) (lf 6936723447322287325198) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715081) (lf 107212047613968) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 918829986595848220) (lf 11879702701) (lf 11879702701)) (node (lf 13893181585) (lf 9372062995410194464846) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 1098968479770247204) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378251) (lf 12080930868) (lf 1946378251) (lf 1946378251)) (node (lf 12819292339) (lf 900806791725056030) (lf 12819292339) (lf 12819292339)) (node (lf 8120901705) (lf 950362887279837232) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 6936768496512700645414) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 11074183301) (lf 11074183301)) (node (lf 1908901) (lf 86871082516496) (lf 1908901) (lf 1908901)) (node (lf 96114251527134608856825886) (lf 139649654702126) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1990819) (lf 6494001588452941152268) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 3408225) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 810731500105793560) (lf 1433647) (lf 1433647)) (node (lf 12101460469257547055112) (lf 918844280247222336) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 846764700808478740) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213615283) (lf 12482723868) (lf 133603213615283) (lf 133603213615283)) (node (lf 942163) (lf 950349690724188172) (lf 942163) (lf 942163)) (node (lf 136905641320629) (lf 846774597218435122) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399830) (lf 1116994973108994106) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711590041) (lf 116558836432926) (lf 16711590041) (lf 16711590041)) (node (lf 761883) (lf 720652915320127496) (lf 761883) (lf 761883)) (node (lf 3285391) (lf 8707655929791062081578) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 6863008529720864587792) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356260913) (lf 116560312827956) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 8707655913298387664908) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770711055) (lf 109961363914776) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 1117009263874179136) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1067481769849749676) (lf 9002758786880050085908) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 116561319460892) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 14227767324) (lf 64325524299797) (lf 64325524299797)) (node (lf 8117540287063797563540) (lf 122606553661476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114800375) (lf 7231889378995314442276) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521357598865) (lf 1144024269602144328) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001394393259) (lf 9150404810258172526636) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056403) (lf 6936714436824497684488) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 7231925414389403238448) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 9002866889763781591090) (lf 1335429)) (node (lf 10773348923200854310916) (lf 16644333688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 103916399665325) (lf 9150395804158429397038) (lf 103916399665325) (lf 103916399665325)) (node (lf 778271) (lf 9003056017858387312648) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 116557896908816) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377215173) (lf 112162400469046) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 738678309348737038) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651726) (lf 1116979577059786780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 9371873843126332932172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773255855) (lf 8560145015501272629268) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893333) (lf 819749701120606252) (lf 10268893333) (lf 10268893333)) (node (lf 134702859460757) (lf 98966650126366) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 950362886608748582) (lf 2023623) (lf 2023623)) (node (lf 8255266875) (lf 8781496945983028166692) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 9003074060844199149628) (lf 1409392645)) (node (lf 15503646887) (lf 79169132396560) (lf 15503646887) (lf 15503646887)) (node (lf 69823350956063) (lf 109962840309806) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 846764700271607820) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511117) (lf 6641602569237720039448) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893181639) (lf 9150485882748046737466) (lf 13893181639) (lf 13893181639)) (node (lf 16712016073) (lf 7231916388498450808846) (lf 16712016073) (lf 16712016073))) (node (node (lf 3422724115) (lf 107212047908880) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 11677319196) (lf 11879686289) (lf 11879686289)) (node (lf 15101173961) (lf 9371954912317672259668) (lf 15101173961) (lf 15101173961)) (node (lf 16846348531) (lf 855775199403425830) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579275) (lf 107214598045750) (lf 10671579275) (lf 10671579275)) (node (lf 12819292311) (lf 1008893184392560670) (lf 12819292311) (lf 12819292311)) (node (lf 14564368585) (lf 1098975073887051824) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443547838) (lf 9002812839971183280166) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 1908873) (lf 7600833256674315042832) (lf 1908873) (lf 1908873)) (node (lf 105015911243935) (lf 102266661453876) (lf 105015911243935) (lf 105015911243935)) (node (lf 7852597349) (lf 6494019602851450667020) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060971) (lf 98966247473176) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564270277) (lf 1117002666804314176) (lf 14564270277) (lf 14564270277)) (node (lf 16846250155) (lf 1062937482922655764) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371454885892) (lf 1116999920173121560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929061901273753084066) (lf 116553870213148) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990867) (lf 950362884863918092) (lf 1990867) (lf 1990867)) (node (lf 136905641074869) (lf 1044938478381236284) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88521357615247) (lf 112163272884288) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399027) (lf 9372062969021915398174) (lf 34638710399027) (lf 34638710399027)) (node (lf 679963) (lf 720654014831771656) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 8560090984400371990570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 9371765723749927010320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1441187619047702576) (lf 837769590544482358) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 8560090967907697573900) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3244397) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 113259898847256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601103884) (lf 1144050653250650176) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438094895) (lf 6567833605142233874452) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691175943) (lf 1597468) (lf 3691175943) (lf 3691175943)) (node (lf 12685058227) (lf 17046683676) (lf 12685058227) (lf 12685058227)) (node (lf 729159) (lf 116010423418930) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 6567833613938326896676) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521290481808) (lf 1117004870861127756) (lf 88521290481808) (lf 88521290481808)) (node (lf 7010609527555859234970) (lf 9371783753541599313964) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056347) (lf 6494019600652427411464) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 7231970450385677025328) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 9003056040948131495986) (lf 1335431)) (node (lf 11611185285) (lf 17046986878) (lf 11611185285) (lf 11611185285)) (node (lf 12685099180) (lf 8264961095818015064110) (lf 12685099180) (lf 12685099180)) (node (lf 1826975) (lf 6567680478356856487948) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 139647641436176) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377182341) (lf 9150539923744552026166) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621353597059760200) (lf 846764700405825550) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 88520417992841) (lf 3359103) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941189365777) (lf 954857684640038940) (lf 26941189365777) (lf 26941189365777)) (node (lf 113813078204559) (lf 136353133035596) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040927409) (lf 9003074038853966594068) (lf 16040927409) (lf 16040927409))) (node (node (lf 10268876937) (lf 878301994572759086) (lf 10268876937) (lf 10268876937)) (node (lf 34638307680295) (lf 7822239229252087496734) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 950362886877184042) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 8781532974780047196196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 4630683653) (lf 4630683653)) (node (lf 1368229) (lf 1008885487810871312) (lf 1368229) (lf 1368229)) (node (lf 34638576082975) (lf 113261375242286) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 6493992581253686394892) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 6641611576436974796824) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486430125394151096454) (lf 9150512904345811009594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 8560136005003482988558) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 12080021532) (lf 1466419) (lf 1466419)) (node (lf 15101173905) (lf 9372063005305799114848) (lf 15101173905) (lf 15101173905)) (node (lf 2007157) (lf 855777398426681386) (lf 2007157) (lf 2007157))) (node (node (lf 33537050976269) (lf 1008906383028650038) (lf 33537050976269) (lf 33537050976269)) (node (lf 1499317) (lf 9150485867354883948574) (lf 1499317) (lf 1499317)) (node (lf 15101272217) (lf 1062965523153518652) (lf 15101272217) (lf 15101272217)) (node (lf 8523817057) (lf 8707709970787567370278) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 2617434119) (lf 2617434119)) (node (lf 32438747488267) (lf 6862972500923845558288) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200551833775) (lf 954862082686713908) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315693605) (lf 8560054939110678544396) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3228003) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 102264782405656) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302231115) (lf 1117004865827602496) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194860933196) (lf 6493992585651732906004) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 117110136316053) (lf 107212987154460) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 918844280247222300) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632900) (lf 1062926485121818636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004367540) (lf 882809991307231294) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 105014166282383) (lf 524323) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 6862999537914772619308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608356753915930) (lf 6567707497755597504520) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 8707709972986590625834) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 918813493921579024) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 9150422830154240180278) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8707709956493916209164) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600842271574581174410) (lf 3285391) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105904807) (lf 123155503644696) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758931085) (lf 113263120072776) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538181550126) (lf 8560081965106489327636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12282175639) (lf 89620801388574) (lf 12282175639) (lf 12282175639)) (node (lf 103915996995733) (lf 9150359766565317345310) (lf 103915996995733) (lf 103915996995733)) (node (lf 778311) (lf 116011228725310) (lf 778311) (lf 778311)) (node (lf 9372063017957968363702) (lf 8560081973902582349860) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1008894837821472912) (lf 1144026468625399884) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224218816401005428890) (lf 109962706092076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321741) (lf 6936768480020026228744) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 9002857881465015205936) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 8707718990081450033212) (lf 1597579)) (node (lf 125906229502117) (lf 6715299469142098378768) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356244527) (lf 837765192497971246) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304993) (lf 720657313635139596) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476885643) (lf 3490127) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 1143997876691763224) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 6567779558648170446862) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715087) (lf 136352529055779) (lf 10805715087) (lf 10805715087)) (node (lf 1369121227842879504) (lf 810743593928343580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101190349) (lf 9371900865823608832078) (lf 15101190349) (lf 15101190349)) (node (lf 1941681) (lf 801730904363253796) (lf 1941681) (lf 1941681))) (node (node (lf 7969714099905612644488) (lf 11678277678) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578662) (lf 837756396404949022) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385241) (lf 1062965521945559082) (lf 5973385241) (lf 5973385241)) (node (lf 8523833455) (lf 6567806593440074252326) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 13221568645) (lf 13221568645)) (node (lf 1908903) (lf 6420178585559972954128) (lf 1908903) (lf 1908903)) (node (lf 69823216672815) (lf 9371900848231422787630) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3440987) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 9150368770466037219352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 123157785346106) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 747685509006147604) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944596496403) (lf 878288798956634136) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319406406267060242) (lf 12214255644) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1646737) (lf 950349690455752712) (lf 1646737) (lf 1646737)) (node (lf 66528305913909) (lf 855780696961564720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020038606860) (lf 102265520652346) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2039991) (lf 8265069173412979130398) (lf 2039991) (lf 2039991)) (node (lf 9150593986187708924056) (lf 1071972722408276028) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 211114689232992) (lf 6567833617236861780010) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 9371729694952907980816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1144019321196298414) (lf 9150503893848021368884) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906709733) (lf 6567833600744187363340) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 3178857) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 954846689523925016) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 1008919572671742016) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 8707601874500905631764) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087250813074) (lf 13086752796) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412517) (lf 13690830876) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 122606285127700) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 6936723459416915230756) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104918) (lf 139651063988288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 7822230229749414133804) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 792721504474628104) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 9003056036550084984874) (lf 3195149) (lf 3195149)))) (node (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898341) (lf 9664200720) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734412161093) (lf 927841584031465526) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 8707745985290935238668) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458746027) (lf 774706000279355420) (lf 131404458746027) (lf 131404458746027)) (node (lf 130305886822541) (lf 9371900862525073948744) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7010564470111323176980) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058213) (lf 6862972508620426952734) (lf 12685058213) (lf 12685058213)) (node (lf 1777875) (lf 1004399484933111844) (lf 1777875) (lf 1777875)) (node (lf 136905775554793) (lf 6936777502612443775012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 14228676692) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 9150539918246993887276) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241755165) (lf 9002812823478508863496) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 8781695110963702595632) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p31040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44dc3f348979232225a0c5c20721f1060e0c585730305453e30881e9229d46263c3912f21c545ee30a917aa30f17542e281bca30b44dc435461b8bf2182426b91810fca1fa448c88fb112e232c284856f0c35460e2a2859d02961cfc2fe855a891b152c2465181815e0422867c54b219d45fe25284c8a2fb1094237517b8e061ec28bcc7690d3a1e1a8bbc5950f0e1abc25b51758c2a1d9c3d7517381ce07e28a4c59f229120d647d8834a2e3051c0de516f81fe06fa82fd11d030d1fde2ff80af0fee417c0dd516d82b2054c012516b8c2e05f40d881e4a2d306a420181450379459e05781ba89b7136c2f8516582a200928b1c4cd0b2945860a585fd0e7e43928afc5dd0bbe0fca87bc61721ed4576308914ea2b7145407b51598742455e1eb915590a6216e48a885aa2a7151423f8556a2a300ec0644851923221428a7c5b70c451c26384914c915f2464457857ca29b1db43b8864890e321cc438491b9236227647d889ca29701cc0c45149828e061a8a3c7612085451619c904ea287185c2299046a283153c2f8513f80e6061289ec5a10c3542ce2a590b2902b21cc40a513b901e0e8442ac90b10a944e6464913792161fda89ac7690eca1922881c0af0b5201cc2528d3d031215f43f98919115d440630481ab0c36231448c8169086e4402405d103101544ce3c987910c9144c6020815b00360332897c54f0f221cd2896c6090c3544ae1728ff4a25318543ca84530f6915a62a586050ad115962a58568891b12342b24f339e8a3ccc1708f2aa24f152c2b248cd919e2332892c1690b3e061a891c137069944860d484010379447e0de911d90021fd288dc1a302d243640e35119a0a2061a88bc16921e5445630a845b0e061eca871c6a721c5444e384870d0c9144463a3874d0c91443e0a390e58a8a4392886c6610eb1442e19c8813209e233c42f51098672401a883c6f9220b1bf4324510392322312880c80b038d06be0d780df03b943a62cf854521d143fe46690fd919e21ba87dc5450b3e05a40a481870fe61fd448c8915101622940e385c70ab543e6363826e922f246448b50f7889605f482350f584660ed2864c44d219143ce30784210356071a878c0af00e6371a877c8a5110b245444250ed86720f5a453c90b114d43ae1c18418a1d3156c0c390e7914a24543fa50e58ab6229c48588030379438e3b386150d3a19243c986f90f5943862a5874b0d92192286fc8cf1025200648a8800a1bb202c48c8866a1b7068c82490d9837a435e40589190ffd43560b99046a1a7169430d50d1835e077a107c039041d433e302848d0acd43362d58188a1971a3c3468594a1931e54863c7730f5d4316327877b0d29430e1ba872d00461922860c6570db51fee46787faa17f025c06250bd88d60c72833c7fd102d23d633690668227044c0624825904a1e8c48288f50de142ee3638097055a09c2847d08f1031033e04f85f08197032c00580cea0fb1a2c366907d046941de1049076a17319b43aa50b78d7e0b94048825ca0ef04dc1be9076a16b024416f825ca16718042b450b18c521b6a857c47309ca122a856c275083142ae00480f086eb08241ba872d06a121f6461887ca153208440b50a78c6218fc37350a5826e01040ad50a388e6155424450a1859a02440fd827704b1427e2d78594a13b1b7432450678ac61d6a481c04920cd1f3e3e78902a13720f4471c90511c51f7e48987dea13320c43e28df88f831f04003509785b20c7284ac1810795424e33a869492031b3c2f848ef920a23ba191d0830645128623b84ff0941210e23986590aaa122a3fec91110851f4e0c487cb8fa61ff20a7c743029e1f2c480509188ee128247fc0690b2921ee239848b0e8621ec47b88fea11f244c41d48f38f9e23ca410c9111041423604784e51c1a097a845c4e311d61b6a3e2c7c51049237631587cf11b9422623c80650a361a2425b50878d861b142f85085863a420e410891110714206236831ca0ff023c13d8258908f208c417c913105d1f1e3e388468fe311dc02586710939127e23b804b0ce2127a3e5c7cb0fe120b6488882ca0fb004c137507b8fc241e64828878a0ef1cb41a9507591de206e482881a91af1f1446b862a9c1b1b6c416891111d537e60ff805505be089a6fac7e501f3246440540f781ee004c07c4df380a619e41134def9bde37cc6fc82e31bf537ce16782cb1c1937be6f78df505b237ca839c09b0d8e09ca838c8fb111137ae308854b0b5a16526edc6110b6a188a6eacdd51bb60d746f54dd586c20d7c6ea506f812e0a84062506d8d9e09ba3ccc7990f2e1922835d04d03ca41a60d78024a0cf11dc2b1866d09411b2e16380d720cd1b2636586c90be1419e55080db15554196463869b922a229234cc69b0c4a1a62051c1af0145418e2fe855903764186453905f9216200a82ec5f90376186c82dc801122a231a44fc4d709d11f463e8889e864f0984193830ea0b31e543d850578f2a1ccc1a950558d9a09ca829c18920a3202c48c87f2a09f06a420183d687e31b442f843ef87e217bc1f7504d82f206b40f2504b860e08d2824c60f034640fa823c1b103bd411620e904386720e82043c58f0b0a021c26a504186720ff41b5503f884e40ea81ec085033d40ee0b681c6a073025404c85f0a06f04dc1a8503583f6083a819c041018d) (ReplayFast.packedGroup 6 0x1c1c32452658cd21272931c7610ef9496e3d687af0dd2106c92d850ca077068c81d52618346071a92fc4b70b29497606c91f0a4b7228440a81c8a4b31ffc07c8897245f48bc0e252579106131292ac0f90391494e31c8754a4a319b424c524f8e561d52926c0930189492e3ca87b480f701ec0ba819ea493068c0de524789ae2192922c0450935490e252911aa483079491fc0eb01da0092439c06310e548f6405912ca4771d9c3d6523986921cd2356c6ad0c9148de3389090919722744655233a466156a91ad19f24671a6c918c8c7225948be2bc8508a45b11f426a522b886606ac8e552298ba6071283fc5ad20fd489e2c7851ca44b11640ef522388fa13a2910c0450939487e0b480d9030a487689b91f6a43711f490cc13d0acd47d68fa84c6a42f17ac28052158b5e1d2c2479126907f1dcc22c87b48f931f2441f521389da48464498804a41f016c044520d88a6481a905c089241300540ad52078f2a1eba902c7af0f5a106c37481cb0a16480e44e8810a403174c27451ff808203121a1c76f06861cd28fec1b103c947ee01e8088a3f3006c0ad51f7901e226c48e51f58af2062228cc6c90a3213828f9c16b031147c62528508a3df22ec47051ed807e126a8f5c169034607128f4c91b0a0d139e23f919f09ce224c45451bd8bf611fc8de919ea3cf05e401251e589863d3a2f6c5ed0a39478e0ee81b108bd1d6e336849c8eaf1d6c3188756a3c340d48478324a3bf135c28451dd8ba614228edc653206947660bc813aa1df43bc26351d7915e228a8eac68b0469474e40d9034a3a3034428451cf88aa4642870c5ff028e438245ec7c911794716331849ca32308ac188513d809619c4110511b89ae141a887c5f92391440689390fb80921272870c47f233e22b43e59148a18705ac8a450b58bfa472446490afa26e4522846c6d50e4541fe3008622a0fb44dc46491c8a0d700f401f8566a0c701842ca505d912e2232825c74521c1247630591c49233195484649158bfa4642489c60f223524462fe910e90f7196443d490b8c2e41aa484c54520c52416304905c91f7169488048f98c1e43ea47bc209218523b6304913c841f197410748e983fa42d246dc655215d2366103907c919f07fc83f41c98c1e0722439c20520950cfe100833e8677080419d433d84020cf2113c1fd044d08960fe822484bb07fc12e425983fe096212fc1ff04bd096e0ff825a890f11cc243448988e61222245c4730915084e0fd82128a13182c284455b8a8a156a2abc5450aad073630781cc838b183c0e241cb8c1e072a3d2c60d0f49143e305850e8a1b182c28645078c16141a285c60b0a1508460fd8210841b07ec106486190e62182427c873109d220646788808fd7233c3f54807919e201a3e1c9050f851f5e48287d69177244c45d4877922621da40cc9131031235648988ec912723ec44947e991f61fa2458c90b116122de48589089097242c42548b5922a22d2447c915111d219648c88b690b3246442c44ad90ca12b2469c86511f1230e43288e890ff219443f47db91861f6a460c8f71239218e47b88628fdf23dc3f748bf922222fa3e0c9110f8118ae46c862a917f234c31548bd91b618aa45dc8d50c55175e46085d6917322fc2eb48b79176175a45ac8bd0bad15f645a857c916722e42be48b1916615f2440c8b70af91f36458857c895b220425640078f9a001a3e1c7c3000d473633c822983fa08a28e5c16d038f183c0e351c98b4a44b2246c5af0c0a12328e3c17303bd40fe307903ea1a3185c86851238412448a421c037108542de0ff90b6a0e7081c839506d840e41b282cc61520b1415e1049056a0ab081c82a42218406088224cc47709311cd62a787348277154409d4235840a08d2135c20704d5188e30886228acf152c2b3456b8a9615aa270c47b09c1126e23b849a893b11dc24e44b788f212da139c20704e509b6103826c84e3081c138426f840e09ba28ec6130a391ed630a87b48f5b18543d647b18c2a1ec21a9c20906a50d461048350869b08241a6434f84120d3a81bc209206d078e30b81e283bb185c0ee50478c2e411a0efc61703bd078630b81e08f5f18543d747b38c2a1eca8b5c44b22d544be3b6912ea177081c85d504d8c2e41320f2c61703c947160e285d30a11470e00a8160a1a7169430481892272434a357c6af0f0d47060b583a4a37f216c40648ef8ece44520d7c617035d21e636d88ef10f1222644488fb0ff2060a452c8a5122a1fd40c14895919e2252442c4a5113e131c442888ea37b43bc26251bb82e6450a8dcd11f030509a613486e6a36f032c0578e2ea36b07a487b50d58c2207a486a51b38a6e07ba8d8c60f02d2071a8d7c5fd028e4482443c90b110d15662a28147224241842ac51ada272060a87ec46f230a0622409c81321fa11ba8d5d0ff08dd46568ca846e901321cc40451a98bfa051c0c1911d2241469e433846ea2f7116c8bd4845920a21128d2c803226e060a8d1c78d086a4512863c61708b2431a8d0c8971105467e2a28558a33b02bc0df519b8c22188c8ccc54103dd465e2fe90e9828e43a28cac80110d1464e44b87e4a2cf17fc8b350e58bfa43928c8c14b21c9463e0a581bc8f93001c46187c8a31b05a40c3503b8c1e110481d50c98c2a43228c5c60f087a40ea455c8cf11551fb643987eca1f3)) (q (ReplayFast.packedGroup 6 0xed29d9c6bb04b94ec6443917ea75f311c62187b718890fce1b883f29957110c65553ad984e036452c53ab8d721b6a9d4c10106494e9e854938ea74b168466553a3885e10a42118b90886b110421a8b9ea743047c0fa439f85f20e7a9cfc05327114e762198caaa7371ef469c50a1905a42829ccc81f11e61b629cbc3ad08c5430635c90c0a72b1afc12e53938e3613529c8c6750d2d4e3e02a82eb271130565be842f18294e2e30a938b271e4e44612842b19554e469c7938b085e110c60f538fa716185430b8ba516fe4e362168b9ea717185430b938b271a10e42118b80a71b18549c58617170e107c5da538b88761084615c43718554e2633d8226a70f026c82a527f8b3249fa9c2c6972707230c415538180b603ca1cfc6130c2e026c03180fa873b0e7c2bd839ca6ff026c17c826ea6fb00ac81a537ba0ea1b6a9bbc67526ed4de60479370a6ef194c97f9375806240d29b9c4d30fe14dc635f82cf063e20bc12e508380aa420a858c30104dd420e33c82d3063e420c11346258c4a42c24f4c9eb13d200929b7c0ef22d50ece2c987ad0f5e1a2c18283b304694db63968350a66f00ec0879336a6d7156c8309166a6d3197c3338786a6cf018c995480b8ade15e4896880b038d01fe2d9807f02aa067a9b2ce611ee20a6c7f9536384da09cc04b82c4a6c30a9402180cca6bf3df414b8e6aa15742ac063535da6ba3f547c582771fe14d769ae827905163da29aecf7704fe3f129adc6cd25154d669ac8f8b1cea0a347f85359a6b239941458e3ca6b30a5c1488f76a6af1c042a1534fa6ae4d3c72982831c714d3e144934ea6af39dc7c682811fad4d569aa8285052e3daa9aace5904fe38fa919c017003245327fccff924663e4c1498f86a4670a2c147901e9ff33dcc7fc82991fd9263e2cc92329317263c4c541658b3205929a9c40312294d46057810c931f263c19c8990909f1cfc427534f85363d9294bd29710194d363fa8801037148c64009230909f460c0a588ad109e0db29a5c6cd04d94d260b592e78b4a4b9a9a3c01b02c54d1681c930701894d0e2ce916090e701040b141c18d1621ca0dcc1b90b8e07029a0c50b267f170c896533d8f621ecc3b89132a677172c4585339808a4cde04980c6a66b025c06353338a864cc628a8722a65f011c0258566a65b18d4007864702b61d542b2532b846a1dc434587b4874707f410083a2a65340e4063532790222274407860f01b2129445893258b9614220c3c5ab030d4c8e2d6860126361cb481b931ca6431cb498fc6670ea94c6689393190ac91cce1a787330e621eba98ec7550cda159a98dc565224e04dc98cc04902b54c5e2ee85df07e94c561168690a6271c0c3d987b10b0a1dc42ee85670aca19b489953118012031a987d0cb0469433e2d790cea61b0b241ec530b8d8a1382984c2d31e614c1e02080450acd47a637784a509ae47a43d2530584aa3f02981d02909864092834c65f04a1078697981e303c205ec83440e5a29a1eca070c0e101ca009203cc08100f20092959c04325654c0604980f48e131ebc38487b0a5ff1a5c97ec8c3103d4bee3368648a5f306c40f052f78b0e164426a52c9a5ee4b241ae83591e414bde7628f4706c63c7a97ac80b23914bce0d6817903bd4bc643f8486a3b306b48ec52ef85aa1e928f0c65323c10dae39f91830296100c19c836aa5db2b5419c8ad6a5d71a5c03b92e98fb6239a8e9c3250cae474c41e52e7828a17e482fd05f22d14b9601d80c6a5c7135c28552cd815e11fc71352c7a58e4b3491552e18432453296fc26107dd4b762f587b0a55305ac95452db8e660d428f3c17b23cd4b660578e1ea58b051c2cf81a32589455e19c843322ae4b1a96bc0e703c54b563818722a5a7221c3bd84c4a1d317f40b590e8a5a3068c8d852cf8b5601cc8f952c782da4b1a966d0df10ad4b2e06e928fa51e0732964cec706ae3af2963c433228d4b160b691192395487e252921e9157156c1b5c8ab06d51d7e3b0875f19454afe95f92c7258a3f0414b8e4ea58f09dc146828b1ca54b1613f82811cc14afe95f8f711c6e0a147b152bfa57e38d41488f64a58709dc147828b1fad4b0613f82831fe54afe13d82791c714af6099817ea5773fdc73582851f95470e00491c2a573011c95bc66f04414ad62988088a54b05a488c91b0a54701cc869521f80e6487a340c6830d021652950d2a525420d6c95152b38cd60adc11044658c2e185423252b182d6061a952cf55254a3d22957c47f233d4ab639f8a64a5570fcc83683eea55305a45cc52a781220b3412c52a586ae3c9a951c3651e3d4a867a3835f1e414a7e156818aa53b09841fa426784ce1922455c8ab109945560b58e13867210d43b191a322aa0e82417c82f1075373e7098dcf020a3a4a94dc7030f654a660a28186a52f20040df5295900e217a0b2c80b24fd057e0b2800d02bd4a4e005808889cf166c27352918086031246ec0ef0a3901be46e806f000d4a3e901850ca51b05240c3528b812e09ba944c8510fe54a1e88387aca50b11ec2f852838cde1d4a940c70320b149fe2fa912ca4fb03e446288eca4f719fc89952798b26079293bc43d01ae072a93ad1330f5949ce0d59271886e0722937c66b24db010c110526b8f2a0fca914c0d92452142a934c0d9020d499e06c81c490ff21fc40f470b8e16) (ReplayFast.packedGroup 6 0x536e039810aa67f204407c889d118a4cfc28445c78f5a1ebc374841b268207242e385d3225a232c28554d98bee44b28a0c6490f324502a6bc5c72259535626b80d9245d4d0640880f9113a23149a0527181ae49c2a69c6e9061953461838250a99f44bc88354cd880a2fc2a65c13d233d43d622490f48ab7051c2ad54c9801e00840ad548f880a523aa63d3ef0f5d531625488bca98700ac32b8210a983011c0b153fba7f604b2a5fc73f11f152262139488a97b234c41554bb827a4482a5cc5670eb61592a5bc337227552d60b68427039552ce104820507694e8e21793a2a9070d04a4154b1834605149524b39967205245b454af8412081c1f754ad8816523aa55c4a5098d0d1e3d68347220d52a63348667224d514ea29856aa94f228440a81c4a94b44748c654a3890622f2a50c5dd293f1ebc3d6870308b9527606e92e2a447135c911505382d2414c0e243438e920d0a8dfd1bf07b1526e02d8024a93305a40b68ad4a92f02bc23f8908a92b00ac108549396ce2d6423f8b5ea89732c4a258cb4a9232a3c542847f1511491627b9244917f22fc47e548f8bfe02cc0df548d986e036452e5445a88a0722a45c31902154c5e2079316a91310ac6095487815a06faa42c4a50989520e224947ca90340e42704b218856109c590547f80c603c2a3ec40f25bd50fe23f943f248551ee98380c6a423135c90884e8a8f3124c9f254778856109c60d54498e065122a3ac409168d495692a8866a8e717c436484e0a8e314442ca50b98ace42e42b2546f88fa513aa36c0d1061d496606c84d724b206fa916c4a3245951ae13082bea8d3202445054658fa221ba872c59d0e7e4392909c0af2426467298bc261262d43960d1814b08124392637c44118dd50fea1f9464a8cf11fca32c59d0bf6155aa31c44904560cac188545da8ba31a2a2dc0d909ae516aa30c773089a492aa2fc6690931517639f8d2c9577036455d545ba406072aa2cc3f528af1b44270545586320422a29c47d0989497626b925ca8a3162c3d6528188a24a02859c5ad2165513e09e86aca89b16b4983909ea89711fc65e54498ee6115c3da54478ee6115c94d54459bea0422a21c7730f59510626b8966982f10ac2138c16a87f2274454543d89ae225c4328575223550ee31a86470ea950e6370866f057d494e3169252a86f18cc32287548eef18ec322877727f950d6322864108f64f7aa19c52501e548de02d80f08097012c91b54318e261eb2a17c8b1117150b687c810aa0e70bf4839542b808e506aa14c09301e1509e09b8352a38b432465f509f8b5a42cc3ad86ac8b87028413944b38966427a277c6c704e113ae27585c309dd134626891c486e704dc1b983508f371cac3cd407d896601f426a54258c5e18fc3aa542381b21422a10c7730f6516062c085f0a83f135c902541d8dde036c971541b8cd60882a0cc0970191505e2968d22a82b03e492444af8c2612bc84f541384c20c2a9dec43727795046645807314d94d5e9ab8722a81f036492d540d81ae0722a05c25507b15026835819ea747109c2108c7a92eb4e8c4ba8ba4a80f002400580f0a80b135c06c81c52407480c28450cd87fa0ffc5f15051884205a49de90512199500e35086a9226550067bc92771f8d4ffe62c873f19d14ff623c854d0b294fee05e80c100494fe673585551c452e767f78ff70aaa3bc24bac4211739259e2a285fb116925964b28967004925664ad8959004925ce4b9897500494fde4c3898900494fd622792f8a08f113c82353f38ee61db41a852c182fa11540f152af8bf64aba5cec41d08462e728abc1ab22ad46762ff919ca53305ac94c51bd8b3646f2931c5ab24c510d62148434931f17d44c7527784ee4b02924c16d24ed47ce2d591f2895b17e4924447588ea12b29f3c61527cd0ece03383b2a6c3025c9b0522582fa4892107c1fb041d236e01988da91b30bec46c52358b3217d491a46ad8b5a1ab295cc39125710d1e1a3912ea7e337ac29d9088a7df1dc43b69133220e1ec284fc54b213d14662f8809d0a314fb60d881dca7d7135c8f853e993ba1ef450853e78a9a11e42de87670b294f962d68601224d4f8e3018622a7c311dc32286330b66159c89381570ea94f7e3cd85f0a7bb082c9a7829926a90fae1f585f0a7b74d8c15e4e27815e389a0bbc77302ed4f662d88566a7af16f42a684790ed605de0bb8594a7ab100c0d481bca7a7443c82d916882cb05940e350b1881242c29e8c45303e54f0e19c8f46a163052c2fe90da9d8b3b141af8ebc97a727dc4f3847f1401293e37486930e451ab6300856687ab114490343d387aa17541e946a58d4a1ab2488c59f1221292e5258bd301ae293a525c0dd01b2292a6d5c09b0d9a42c26c4d3c31b120a2c14c8daa9b1335fc1498d888943011433484a0a79f1bfc37d8648933f267c4d08648a79b036c5e1529f812e4a7a9e5c209040e0fda9e4c6d30c9137ce0fe8df2a78f0dbc1fc53c5a5fa1a529e1cdbb1b520a3c6c153c1812e09aa179c11d05e603da6a8c6bf04b53536393833c9a934f046a68d51051635229e0d3c11afe0a446c153c1851a0a5c6d447cf8f9e207a9dfcc050f7630229dec1ab23614eee40e87db00e94ee63ed881ca6f309ec9bc4bf389ca2fca9dbc19503e5017e02f805b06194e769ce8bb498df10ec63753b586de))) (q (q (ReplayFast.packedGroup 6 0x44dc0c2813d279251346e55269815e53543f29268ab831f0443a848aab7f1d3ca7555bd889e47f2addc03b011256e600980c6837717f40a381baab6f17fc057889eab6b1d9c90655b381f24982ad8c13d22cd51568ca81be9beb50346fa9454a4b3068c0579258ab5f53543ff55ad84aa3cd2ad5c2951c0d56a63a2874b22255036215940cab4f039c9fa47eb8fd621baad2c6630f0d19fe316867f0eb21e1aad1c72b0be142be8578802a67313dc99c55158ca25452ab0c1b10f2a114c1fa4df98cf61afc170956091d320844168df90c5223a29c1c22727061a52ad0c42f02d2516aa91c4d72a461422acfc45b01de1ed42f585ef0a3a16440f2559da0fe0654859533b90222274407860f094a037499d850e96fb106c94d920716f9566e04a80c6ab33109c2108c76ab2f18e4ac555958412081c1fc559382e60772ac8c76102da10cc2d380d903564c9c0e65489813a03d25c8ce2d01fe377a5bed4892b222e4420f8b7cab2310742128b7e82ef18540bb558f88fe333aa44c42129115206a4085f0ab1b0a247b152ad95264ab454753ffa7fe33b2ac5c4cd00c212daa4ac65b29295626102820706195396a728c3cab0f1c0491d55858d261e1aac1c16b2532051420487f30fea22bc40085cf0b8206f2ac0d0c92a524d2c3d6557fa4861684465c5f7119549deabf92c324ee3f02abfcf711f1a09f47b2557da1ae463e2fe918e8a37146c07b557b83ce46eaabcc5bd0ece05cc30b81e922ba17642ee85df0b2a48ec84481dc85e7075c1795577833a06442ca46f385aa1bcaabac17303d24fb2ab9c4a50b5622cc3e5914aaae300f40b152cb894a4b2aab7c5d50a1155b60d484052815232e465912c8bab183c44d88a1116220542ea5289a28e4a2494c50dd884a11bc86e955aaad7438c3c8923aa0bf051482f47a1894a16a40b4860f0fe61f2c07c88972362490c2e787a1116555a62da87670f0d559e40991caa99b41aca5c53c98c0241ac84f53a782922292984c17d22e7077c8b981e4a3c71e54209509988025332806d09911d13e163b387b29eff15342a785e50bce4f22793c35d06c23c9a6bbcd791aee1652781d3e914153b866228c430f7a30a276cd3a704213a6e8f184629d233a447a293091d353a4674882db05d63caa748ce9305aa3a421b2ced9201a559c1b283571e053b6676c8ee11f220d847bf4ee186b20d9c7c24ed99db23b6c1ad8ee0aacf403477e835f1e1940361b4836306ba40329aac40117d94d3e9a79355053a0a1c71a55658e4e0ceaab1c65b06d200d410853b9805a4ee403b5561844e001412e555f82fa546caaec5ef03c9556e06e816d039555660f6915ca29716a48a555578bee4722aaac05b2601229645292aea9ab225c07c81a329a948462ff90b327ca04f423e92110371202e06e842b0392202c901417582ea079c07181dc90f71554393887aaaa70e9c1a6414d825e0532aa8c4b109a9553e336922086fb0df481b554d802a006c07a4139869a448c09c819eaa9704d40da53b9a772083aaa4c5ff1a2924160d18904aa8f026c13948478b4617e491884ac84b3114c0d8920720b2164c6d581e4844b09644238224a98b129ca6249a5a7ce2692aa2c09b04d5550e2a8854b02c5550627a82c0a81316cc0aa9408aa7f1cb41a7553d8ca237cc2438877104554ee0828de0aa7345b485954f9a306052c456880903714d9e02d8089001603d29b2d36529f149e628c9278a6574cac9b3817b03c954de3678270aa6b039c8b5531d8b66181498e8568aa6700bc0db80b4aa63139404680b8aa5f01541698226a6cb54bc9b2828b051a39da9b2d52f1cce0a5c9b2552f85320a6c1478e60a9f354bca7c8e37053a4d92a7cc29329f154be7bc8e3f05223e32a96d0cb24bd54ae3b183a4aa531b3c136552786524f3c3915525828a244a285c4d701b6142ca91d1932301548609a815aaa3f152c2a78758aa3b48f492445058aea141445a551b8ee61ed248dc7190f5917562e781cc8af7072c0e485790af6174c2ea850f12361e920f1c17303d2078aa8cc7950f59545e014864d09ca54562618486a8370a9ca0d5513869a0d3c00a863904694d4e0d493528da31b441375511828e4a92355c1ab08420722351c6ab0d4644caa6bcce90f7634ca9d1c1cb039215cca6b5341912e03e4914523990224d0444e856f0a1925d69d189748edf1dbc91c52af8b364aba2e1c6d10b8545de8bc9176a6d717f49b553458a964d12996c021265943862cf90e0923307fc48c5227a44e1ecaa87c4dd0da50dee1bd950d8e5a1d6261ac0d901ae30d2a85c4270856306264dc427085e326aa53c0d9294e142aa84d0c9190d541e3ca923aaa0b03742e34a178f76285aa81ccd10f763422a80cced0f7634eaa7fd0cf1a094cfe06c85a111da1294462933f112e2472925c451249553f6381923aa9f719bc3ac54f9852a38e2a7bc047044153d63338758a9e715442a78350917f22fc3a054f18ece53be3588786a9d30374a7454ed91961422a75c5b10ad1477644b80f901b2072c0e4857923b9515606b9454a9d310ac0e554e78856308aa72c73f18214a162a69284a9c740bc7ed827d1fed53860b48186846708cc18544db8c26136a917c89701f217542e8922e892b12542b354df81ba2a32a6ec87711c148a606c92290af21432938c1ab24e1) (ReplayFast.packedGroup 6 0x2c4e8258786956b11fc442449b8092126a559c7eb08dd2ac60b5914a955f051496c4a5183061fe43f4810c9497068c2cf95109323169494c498da1be48aa209c85d10aa0e72208d25508dd06460c88a5108220edc1de83bf17e2104c5bc898d02fa431ca1087732192511c2f791e30f221c042a081e527e255343ab815f06a60ed411b836517c5104e2088bf1077e104c4c6c98d1811104e0c88a5108220ef45f894212192511c374870117aa14ec2158ab317da2ff45fb816903564b2a208c41307922fc4208898d8f72301a208c41314a2064420890d517d22de4604819120b20f0c528841921aa4a04380854117e2109c0c880f714963acc23687191d591cce2ff92588823064420983c317e210445f48b771635104e5f48b75078a06445288bf1131a2644208841316262c5458e841d07fa0ce4399900688272dd41e2819114a22fc44c68991082216d455a8f850ece1ccc9aa87af0f22104c0af8b7b1e0a2ac4557814717bd2dee5f88a51084a57d45ea4ab19e0a401c0a2833915612ad65f28bef0812107419c900722462ad40a28f0496ef30245f68be326aa294e3998993883a44224c8d5c5181126365f18be917e210a458d853517e2102420c8ab317f605142ff8f4b12263c145bc913103d639c40578a52931701cc9d3441397e226448668413083a401c4c58339131a2dda4c8c99313222ddea78874b220d2dd66038b7518121ee45f84b7594a206445f883cb17d22acc58d8b750a82294a5bac16b16ea452c5ec4b758fe61fd407c880120922de45b98bed26aa06a48ce853517f52dce3ca81b104b24f1cab04b19a23a4ac258bd0c3223a46ba528ca5117ba2fc2528c3c517c60f145288191077e1d9c903873308262fc47c2870317aa2fa45f68425219a4422528d3bf17e129360d192a4832329345f895ff03220f0c1db8c070f722c6c5f88a51162e2acc5f48c092186114c3fa8bed100246ba58bca5115662fc42d58be9181230040b5845320fe2fb49aa841703d614ec29a81a914a62fdc5fd8073030929465f887a115662fa45bc92c518011e868cc907e889b182cab94191abfe2fc452687a1083611341e5819117c22f9c58c8409083214d45fc8b1716ee07a42a091b714a12c5e58c84092162068c5ff956720fe0c640f68a50832357fc526844d07962fc43d087b903222c5c5b94b718b4e4c9a58bcbf108362f8c5f48c0908321db458b8b7116f2114c1a74191832205cc83f8b7918022f8c5f490b116352dce2db861117e2106c5f18be91812106458b8b7116f253cc22981e90b2a0d3c294959702712dc658d840908362c5c5bc845303d24f0c5f64b179636102485881a31802559c83f831903da294a57fc3192acd1136aff8bf1149a0ef460387b9156611342d68601181211648cd444d8b56106c57f8bdf1806113422c8beb16ea06ac58b92a495ff2fc457f8be5089a11645eb8b712bae2c4a57fc5ab08361cfca5f8aff16f6112c5f7935316392bfe226845916e64d4c57f55ff97e229345ee50ff88de43fc93f4c05a31e1ffc400885110b221a41ce83d3059211ba5eecc050f7a301a526c7a1058e0f141df83c917e22acc52693bf0ece30142d28bdd08ba2de43ca95190e0254145fe4bdd877e2fa40b583c517c6114c5f692e716352f6e2b89158949b2acc5f8841b149a2f8c5f48c0916360514aff85a917b314ec5fb4a4d97e2580c29a8bdb162614a42a0853b17ba29345ec96098632581e06d9605894a548ab01cab317e22fa458d85410a52294c5fe831908360514204846f21ba219c4348b7910b220042299187228a2fb2a16c07322960c6406d942cac031d148835465a8ca11baaffc76302d6102494c92ef8fe61fd489b8851122e2004435952b230e4bbc23755fd80e6229258bc149028a2c5aafdc14924fe57e689c92b0abef068c96550f386321bbc2854e138b521294ac147a197aa1e841e183c9077a2fc46038be317d21ee4604928108b62fb49638b788f43106c87983c5077e2fc45598be317d205acafb8c090f7630142948bfd0f422de42278bed1c262c6a3d0c7bb180a14d45fd816b0f7630142a0853b14a62fdc3d0914aabef2fa45f18bf10836116c228876716f22fb491590cd03560ce4406885b07ae1e24a4f55f58ece16d4358832b0a6a1c0c91d87230d864da437350f39566301c5f887bd0f723014604928108ae116c5f68be916f205b4879880f226e150429d8a5322962fdaaf9c051098601dc9748698abe313dc26855ef824a13dc06555ed8b66449a089c0430225428e01b90a2abd7004c06255e9879a105a6a6c12f1a99044e0498112abcf19e49c1403f807e4992af2c58f0f0d578e3c3876b0eca0d42af0c63f0eb1577e13a80ca871b0e3495b414f8aaa00dc097872706c2053a960c1eb258157760f590f6a30b4614237540b87fe502a43fc65d091201c643f820e80df01c403755c9ab924abaaedd2250bde431a960c0e7258157660fc81f502e647f2962c4272589575e2fe814708421004489410780e6041aaead1e70b29574e210881324555746252850ca3131d9c8c455cf8ece55ac3c355cd889e4352ae5c40b062a11ba8cfc147233d572645195c7912e490aae2c767240d570e35287868ab717f42ad52dd828a46968d281b8a44f4b74913536b828e167c9b54185815e18042d6919d1006)) (q (ReplayFast.packedGroup 6 0x1cc4c2492d8a72059429889c112ba24b430c80110046006425c83c912822f7404481f900e605744e28985828e374a228c26108a21e5430a847b0c8a153401185f1262e2612500c76707a927be4ee87bb143126ae0a28a01135507162fc81a301b248e49a081c4930b0d441fc44718bf245c20b2c16508e227743de853b141525ce3dc8a0c929f079c0b9894e82cb059423893e90a76280a4b3c0d90821253e22d92d6926b079c96b447193ba05944fc93fd13ca25bc2a0847090f7039cac94471942211c425284770b4e259c26b85ff10f61ab430085ad27c204f48cd91210ffe200c44b91372486142437480d127ae24d449092b1125524d62ff81a90802247c4a9487b8352100449c919d100a224c4ff847f2b6d11c629a921308e227c429a887b0bfe06a42008477233a201444987b92b6e2f4c356813d123e4f844aa491f80e646e2238c011003e031c0d48401094a182c23b84710032247c4f78935142a135c2ff80af233a49643c687ff130a25cc44b8865287a07a428485470a92355c6aa86ed0dd602244a780d30caa01bc69e52138a6a06a420086d5127627bc49a84d70bfe484a49dc7b9143121ee3dc893a806f00dc1ae887a91a3135c25288c511a2225c43892430a120b6c23753fd82ca3c0a9fbc33303214f9e06e9272a7bb1ab495c93e4a7af1164aaf534f81a6035424094a2a22f1164863817d2ab9417e18380f4933b54144ce503f92a601cc4f24a0188ee04f40a3951d140135160c889e9a7ba4d3a4bfc10526f124fe91e926092530044011801f00324fda0c6ca0b0bf225ba0b2c9dd13d2254c0c681650c224f5c4dd418d93f227a4494818d02ca254c49f89678a6a27c249fc39503560f3481f89670f1224fc3b3949e92cf150429d84d70356182c406881112ce279444e896f24ba10042ff897f151d2fee2a08a8e92ff11dc3568601027a556486d892682cb0594505492982ca27a44fc8929141625bc82f81e9127e25fc4d2c541127125fe0d484010022007c4b989f10c0645724b9c0fd0c16138c26b85ff233a02bc06387ff1a8a21924a6c0af1c6524fe3c68a18925325342a085350a762f6449e89211292251c4a584010352467423f81b5900a224cadb418d93f205944bf89e9127e008c0088019003e18449eb89730ef20f3423b854d0a6a14ec2a0897b12f224a40da89570bfe02bc20081a9037e200c402884b112656dc23f897d0d5a4f9483f8601027a055c39b818d286a41044d24165a22e262488b93fd084206ac3dd816517f628620b2c16502ce05b49f383c113792fee9f3816708f215342de81770ece10841e68477293e27fc2ee93d912de04f42008bfaa7fb27a44a951178f7628644f4895320bf05cc9f349e993f2445c4f48a0b222e417c4b781670f764ff48d78801118e49fa9fec61714321d9c9fe85b113fd417e4b789f9222e27a450585a50bf2417c1e289a893d306045ec85b5296a150429a853b12b227a44f18b17136127a6aad816b13d1556e4da892b121226ca4f4c1a908020044011801f00322f9c54789e912c7467488e914a92b30044011801f003225644b2892712c625840b5859f229601cc23f87f920e252aa5eec4770022008c2d8860517ba449a499c5351265445e0c08989222e2f644b795d713fd445e88b80f9118a10840b48a0b0b4a53644f8896f0802575c2fc8bfb13fe549409e95bf13512f6623b801100461ab45ec93e4aa5b068c88f918caa3b16c43a7856aaa2b0c6423752858c2e06c494253e18c024f82a88c0ad1c5d538630885b527f952d63b5861702fa4ff2a53c5e70bc2165283ac6b90cae1b6483a937c98731b1c9bf46f781b230e237ac6f50c521bdaa33cbcf1a321ccc69353d38bf24f4a9cdd39b2a0234da9cdd39b19e150b609180caa13b1b8484e50a38c9e130c851437b8cde0dea9e3c4f7018d4c4626b88650ffe46726e3c1011b8d2cae049931126012c965928b2708fe2caa8d0c4a508fe135ca5591a10a114f0e44984e8921306a42d4847f015e051c484463fa55609bc31f8350a77f22749215327a64e48aa45fc55b233e196445f53a788b205f48b985ef2891410e0b59042a08f05cc0f39046a6ab1d3c85952d982e6411a969d0a926f943be2fe85a921de467a8f4c763087e47a2965d3271162173c93352978292463245ac5ff0346183426b940524ce529c2ba880d0f3e22d28b3c1a32b5e459a89fc5a9227d4a3e25295a0a4f710bc52552558856292a90ec4592841482e05791a4a3c722bc4519466a36f03642528169243a452a8ccc16d251d462e99792b6a19b1d8486694b4a30b06f488e94e0a21311a4a2250df8bfe02bc0d19297207d43360b69326a08b05aca164ead802e007407995889813075c07b4c078766300e47f952c9803068c4884bff801e532484f44d1a1664f94024853509a12ff60a5898e97f7068c25690d7038d0fc61f883f886fb1cb41be4bf990a241125fbc03d24152fbe83a820e97db17dca8e4beb8bf2068c91e918a97d34b4c44d4be7a15e46ba5f2c76d069d2f8e016951497c302bca224bdf8d261cdc9314bdd8ace2f663a7815a97af0064011817f27f92f5603984a501b6042c8c9850c96f746148a54b798a721b9a5bbc43d2ab507160e288c50ae644b25bac7671f0a49ec3d74b1d9f4e3aac16f8fc09637165458ad08903c9) (ReplayFast.packedGroup 6 0x64cadc91fa855f0abcaf745058aee14124d8c02d2a79252601c8948935f16ac958414f8cb2053a4d6c5a9243d21fe01c887e9357167c8cf49a58b5a4f224d1c7732b012676146937492330a2448c49658cba2592048c27d0121266e1b08d4c9333045499c455b8b3e156a4cbc5f92a91028605094568da3028436849958a5a059218bc319062e2fc24c4c16522ed0d1e3ca8346930b16ac952497d8c1650f2273c5fb09cd246635d891892f71dd487a49738c0251324b8c42f18dd0e2e1c5804702b5259601c848a92c3435c8ce446588ca08d44afc06711fd24fe2fc893e92bb102ca43495b807649323b7c7970edd25669b282c50321255601d8097024203124a9c46b212d252e329803525fe08324a4c65d25e2083a4a3c657206902461668091276512563028494928b0a3c0c849418c5e578249ec65726f924ee7ad8f7b05d63a7249cc301270d24d649a8f31059e3ca249ac2d505923cea498cf2d1e7a0b547a9470fa286164c89446418e1e567a31dc45b0e1e03bc91345ed8e1e05cc22d80ef2b3e07942c785ec831b100c19c8433035605b4a928a4d0b8a2f6a0b2c1650ef24fa40c6438981ba10ac0e4418d82ca06344b781a312c21904322863b0c6624c450589dd12a616ac0b4893513760e244ff85fd21ca051c8a4925513521fd44cf8801290606f4205899487131de423b8388926b068c23b8427258a4a94a2789fe9263282c4fc8165031a25bc4b085b70346153423c854113ba24ec49c928102ee14d406c9477134227c4497c31917c124ae2ce85450c1612948f1445182da135c06e84a50b4e55ba0c6c961031a282c4c4892b02ca1de423b845121ee07ac49783898b5a1ab49f28389123924be4fc85350a76254c49c896f13fe27c44f2903f094a11fc87744518a8205944c4892b08a2161c498893527c614ec00880190112007c0638945139e257c49790f1139924d60b2893b13121144499c593241924c62c981d513ba481c49d4451931206c400f80191262114c3ca914323fa07ac07a905908a20c04ab083f906de1062498c9dd12760592495c9890c2e05943bc817312c224ac49885b7236a1dda498c92b031a05944b989d4925726244b0818d08a6435450549218ec205ac4574391a24e0e442b3491d88ee0044011815b286e15aa1eac173126907c6aec92f8838b114c0d883d50b2645ca0c6c1650ef24fa20b2c18d1252277450883bf142207140c6816513f207c44d6853b136224744de876716fa546494094e10dd2265c0b395f712b5247629a89b30a7626c42a0892b085e036492e88a1102a256c2bdc1a3039107c60e289f912de4124408889d134a14ec29a89f124ba27920c6c18d141615ec508816513f2004401185b5296a07c40f48bd902ba248448e89310b6a52d40b289f90022007c00c85350a76031c4ac89332b6a23bc4e2895d01ea26640a380db1c2124ce23b89f717a626ac713493192aa56d44a0491d8b6a52d40f4892117b2247449e894b0a6a14ec2fe8949128e02bc23f859b207e221248ecbd90b6a52d44988535123924c62da94b5124200440118bd902ba11dc00f8931136a14d429d8147018e26cc96689b0926316d4a5a892102d61d8c5ec860b0022007c00c85350a76031c044893113d6440c4f1493182d61d8c30585450b3e45243f988af094a2792490cbd912562a3c4908927126605ac29d90e1126107c62bd81f1142125764ae80af138507c60b289cb0b6a52d44fc81f11376254c29a853b1bb605ac83f89f113ca259487089fe92cb180c300893d123b14ec4ac457b8a820716505818d942227e4320863b031a07142bd891d0bee25944b0853f2b6a279c2d0897b0e2225c44bcd0f7023e45aa4b8c5f72b6a14fc4f385a112f618ec00c89bd046a25f40f3912d12aa25e44b8497dab6a17dc29f89e70b4225ec4d18641003e55fc89688c5112e4fac06882e505d63a44794833304dd25ee823953512aa26f44b891c912f326acafc49658f3a27ba48ec16513862674ada89f68af726244fc8165142206340e2853f12ca182c4e595070af624744e689cf13be26bc25285a102da11043b194d9118a03e445785cf239524760c681c50a7e1eec4fb89e7137a17dc2d0912d118a03e482489708af7541c29f89790b4a05a42bd87bb13ee279ca6c84a5118a03e444b94e9123a25ec4d1457b82d216944e689cf13be1294a6c857b118a266c07c8897123a25ee068946292f325e41e0894492f3541c3dd83c112a9259629f816513f21ba44b2897d12f655fc4bc497d8a7e26144f085a102ca27e44be899d8f76273a4bec9f712fa1d9c3ca899c930b27e4374957f0a7e27924b2c9c32afe27020e2ca1102ca24e44b289850dd227e40e28988930b272ca8389ee92fb270c50089f692cb28444f795b512c305944e549578632142a0f8c173003e00640f8492d8b7213522bdc0dd0dde110c91c857a831b14e449c8a11079206320e2c1c512dd07c696c80f527d906364a98a110a6214e449681f10c3206340fc90f6831b27e45ee892d03e226ec2d28619031a44b44649137118a182c0088023003e00640b5895712ca25842a284a52b6a22bc3b1897092af1694958814713fd07c629c861913f206345ee85310b4a44b446280f90022008c0ae861903e20064044895702d2499c99f81a312c1255e4bc895712fa)))) (q (q (q (ReplayFast.packedGroup 6 0x5142097c21f0321046615a8190806f0b3c9ca402f806e35ec12280371af6091c01b8d7b005e35046ce81191a9604bc13a82b51b3e19340a68d9b0986545c272887d11e2239c3128696829b00dc6bd854b009614c424f412f9b3a046401b8d7b005e0dfc6a085890afe44f46cd84d50986053400f942b1b4604bc6b0414d9b36352c1068d930bca17646cf8501052a2fca097cd41006e35ec017837f227a366c261820d1b26152c2aa90a317ea21d411b88211996363418a8df28233350401b8d7b005e0dfc02182b304fe2844110838d227a08dc6b0864b1b46366c6c690a30cf20386a6e8696805f00dc6bd8119070a08346c98d97005e367c14980371af6046410a8190805f358401781191b2e00dc6bd85e90bce152c15b84a11b360dc41c38245048e36541fb8da31a8236743ea814f0aaa130c84c8cac805f046401b8d7b0436152c2a8814d02ba365c6a58d61036e046401b8d7b0a960dc41c38d951b46053c6cd849f09a6152c01b8d7b1b2e35842f48d4b036e04641b88d950bce0fdc1c38da3029e366c02584e3093e1c9c0978201005e05341068d9305220d541018d41020a02ec3f087dd108a0cf4ab283cf072a36640b080e11ad505861068d931a9635040828d5900a202343e08533124903862a6855103ae07bc070845c829b08346c98d971a960a4408c8355006e35ec0c081611ac200bc0db83711b2a05343f787e30fb225146a081052a66001403a4161806e35ec1c281198aa2153c2f385e902c204641fb41619b2e08346c9854f0aa20d4c6ca81611b32119c1e782130ea6350401b8d7b048e36743ea827f1949084e2a880371af6152ca608d4b1b2e153c2a883531b2a05846cc83cf1ac206dc1ac8b3282c305841ca835b075a36346a5820d1b2600dc6bd8247048a36746a081050052084a1adc7531a8200dc6bd92b31b3e0e5412383ad1b3a3634326827f00a619e49c291cc82c3153c2a883531b2a365c01b8d7b0a9613d46a5804313620d641ad8d6102c2368a4d8c4f51a961d4c01b8d7b048e350401b8d7b1b3a09fc62e87d58a9616242bf84d509ee012a3a9c037048a35ea27ac0371af613d41228d4089eb00dc6bd84f5046e363238bc54b0aa2530227ac029041a364c08280a509e905860b083c9250513d610680371af6152c27a87170096550489e47179b3a19e41068d9300a6366c26180770faa35ac4108a0c89eb00dc1238d7a8427014c01b8d7b0a96473441487db00ee12e4261849f1b35083601b82431af504661a883a707e900de01b87531ac100de27a824b09ea00dc6ac80350e2e36746c9820d102e208408c823d1b19046633c952e806f084c6d180350e2e367427a8037041604646b5819b13c6083440f88c3136200ec501920f040a12e448d8d8c93c7092c27a41198232043c4d8c2bb003e0afa109c03704ea00d438b8d9d0ca60da4109881f118626c46c687171b3a19e486249b1847a13d248dc65313c51d4e27a803d13f11c5e12784f4825304a409082be89eb13d46c987211b3a13d46c987170e32368238bcd410056194c106881f118619d438b44f59a820c4c3a984f513d51d4e18980370416246c15f89b10e261d4a48dcd41123627ae6ce87150ea736746a087531b41246e015820d103a1f6c5598d59103e230c329891a93c719e434b49b1806e09d41058d4b057e1c4c9bb8da089eb00dc105827f09ea0afa48dc6970cf219d46c689b31b411d4e015820d102e208438e823f1b191c7616a939e89eb152c25c84c31b3613d4a2f47178a9e152c34b8695218a130c3bc8da31b3619b43a9420d806e09d481a820d0cb6194c1aa8da317a6367213fc54b16f908462a58551070255c201bcbdb042200dc13f87370afe162c157878722f21c7435387171efe276450b8a06855f27ac4f1427f8422179c2c5891a8257130c4d84037842215fc2ec8623025609fc6cb819117b61c7c6cf829b1a96032c20c82af09c60dbc1c08d9b1b2a00dc6b0427f8322084438f827e97b72f6c38f8210803f0e0c00f4bdb9b46064413f90eb1b2d2f4e2a7854b221925160cd8d6a8423364c5ed82111b460e0c00f89451b3d08466c98191051a0a3c6a58d9f04220d541b48a111ac108465e9865b17b6084440b87fd08320dbc1c08d951ac257a44cd4bdb9b2e0a2c0c84a0daa5e089c5068d5897a7152c01c80311b3612846a54b7d8972130c9228d9a956701440818076942b0afc0c84a118082550a506c1d7058e11724fcc9f91ad5280e01d854d0aa2024ca4d49f98a9615440c9815c84ff0a6413f8d9e8b0315fc2c049f784f239da144c9f70512393c1438e6085130a741448fc093ef399c7e382851fe527c64f8828d052a09ec7b549f193e238fc13b8e5893e309f41478e3493d31d5c4f494e305220a4c74349e9a55a0c6c9ff40f184ea4ae41c789e8803f199ca8f40198032007c07849eb8ef24e6c4f087b719d50bce0eb811d05e614a40fa49e78b36454a4f2c13d255d0ec61d783b1294d278e4f08cec8a2f184c2c485170be127869cd89df8f761ee469a49d598d61ee463649cf99a211fc67449cd9566522a4a3c7b916dd0fb6107894720490fae1f683ea938b39e47c7829b2059270e9fc8e6293830f141df834e937b06c493549b5a91a035ca6f449989324944ad24489898612224d9c093022a1454031905e8aef) (ReplayFast.packedGroup 6 0x1dcc2f2823707691c3615d92bf032117961df87910f2a509c2f287bd1e0a051457c45e58f7a1792320c66b20d118ee1de82f48bcb330420f8c4487a3168468243cf857a49dc0c8438d85ea11642f7817d03ca17a43ca8385082a179438683d1071a11640be8640871b17bc3ca8415070a17a417a85e50e1a0f4422c817d071a0ef48b9438d85ea11643b983a90f2a17bc31d816502fa0794075838d29660efc1e78753127250823a9d057001a1e543c89427082a177418591130dca06440628753257e16b48c585648dcb086415d82bd0dca031a3a9c275018a4afc33589e905110f4622c85ef02fa07943c987952a8e308c62181eb07a2415c294954c87a31dcc1da823b0ea60f442358fc08ea711ac7f1470d8bca0bd422c85ef02fa07943b985e9093e1e541c284150f221e4c163841f2a8e32fc0f481eb15ae29cc0a283190e1a0ed411d8ef11f82057c17193f11fe91c36a138eeb05ba0ea477245e585ea11642f7817d03ca1dcca5985e9093e1e541c284150f221e4c2ee870b077a179482b942700463c140a2814b15ee2bd40f585ad1bd6159c2b2954d096a4bea2f2c795082a0e142f482f50e1617941de879308b217bc0be81e52a8e1dcc1da80630e1a07ac11d82371fda0c54294819126020aea386c4151fa232fc0fc8255022204740c8823705751c2e17a8459070d19063b983b5060e50822f2c2f508b205f43b985e9093e1e541c284150f22310c0f481eb158229740a28f05284e0ed411e8e0100e60e5e29d8c2e85eb17a424f8795070a10543c88789069e0bd420d87ab08b619041cb85e51846310c8a281e910ba2b0489b8855253215c482145e58bca32fc0f481eb15ae29cc0b58145063211bc434886b100244dc0dc914b015e32c42978cb4872f1e541c2849f0bd20bd420d87ab08b619043c8834f082a17e41cb81e70e16179456b907d13211c2e611934915810e5e24f85f90c321e541c285e905ea106c3d5845b0c82075c3c8834f082a1e240fc8397184629740d48339228a3ac442f819b100e45bc6fe43978f2a0e5c53985e58672179480543978f7a1e543c4831908de219c42c9145072d19063ca8c791836190456a81e903ce327c53683190bf206a4237886910de2004466919d11da323c2988c8a8c831e5463c81a9028a190464f81eb14da0c64237886910d6200489b919d0306323c29794108c831e549e98c7885eb1e543c8834f0bd2127c1c284150f260bd44c989b913761c3456a83cb0d4a19049e98c9e8c831d9c4dd89b903521e440f5956914da3e1439b891119321d2cad486410e16306c6f58c93083e036c0e98eb28e1b07a43ca8791069e264c64f87950f220d3c4c987bd0792328217ac7950bd20bd40f48cbf0f7a0e5e1e48cc085eb1e5424f838515ae05141cb87951392272c3c8834f0f2617bc1e587670d4a0bd409d815f0b62529c3d986418b621d9c2f785dd0c2a1a2458942f587961d9c3ca8c791392272c20a87930bba0bd461184251e0a057c2d893190e96529c899868901c90bd63c987910d4a1d9c2f781e50c8245cc91f85b50f66529c0e0911305ea1c34ac5821d04a10e5e24f879515ae051463c8791069e0e1420a83cb0ea6057c65e8f051dfa43a41cb87371dca08dc1b2475382f2164c2c385dd26321e544e489cb0f221d2c88387b28bd3127c3ca8385082a1e443c985ef0bba48942f489cb13921d4c0ef92f30b0e16440b98ad7028a3b1c1e5815f02b61a9483580491e9e37847a684d5098632c23a9c7930f2a1eac22d8c230d2f3d4c3a98e9705b60bac34b4753aa8e3cd417082cf0d2f3cb411d8f3c8bd31e543c885ef244a0d3c24f8385082a1e4c2f48f4706721a5c0ee81df0f56116c7a98c1b2a8e3cd412a82cf03220cc479e469782ce05cc9738ad48bd31e543c885ef244a0d3c1c284150bba3d1c19c8c9f1bb645741e544f585d60b8475895471f99127e3ca8385082a1e445a3849f069e2cfc20e8339200e1eac80584f51622116c5978f470bcb107419c900703ae3ac416d82e508de0f4c2a6c85910cd13d63ca8b47067210741c2878903560f5c269c98d10bd127e3ca8385082a1774a238b2f09ea2db42a6849f1bb60f040f7811f0a56134c5b1449f8f2a2d1c20f8385093e1eac7a583c103e5127e3c48795168e107c58881ab070a127c06881c9101a216c1ec83c103e63d4c1678410893f2c443ca8385168e107c24f87ab07822a740f993bd1d2e3d4c07c82db234d127e3ca8b47083e17bc7a5849f03ea14b45b1454d8f2a2d1ca238b2f070a107c22c84150f2617bc0be81e52a8e3f4412a8191244a13d45b6877312d625bc3c894210a9a441c1e086e103f2048c08e82c08a9b07a49f88a9d02be2d9c0a48f0489eb1e545a39447165e107c1c284150bde17743de8b6b0a7614a45ac8b6309a613d422c922503d2150454e8a3b26ce01cc70044f5962203dcaac8a9d0f4252fc5b344d38f2a2d1c20f85ef0f12127c22c87ab162206ac06e8ebb075a3a9c93982e1237d127e75980dd162205f40f2446785c20f621e7c2f528410e360be80e703c90e1e3b9929a870b0ff4a3a4371889e49021adc1d727410afe17c9544856b0b6c18f42ab8556064213fc2a70321086e35c939884270a8c0c8420d802641520dbc1012105058634583050469057684e82be829f234c378414d8bce)) (q (ReplayFast.packedGroup 6 0x100c8a7915d1766124c1e08195093f119c674814b0d2d124e654834f190e0ce421990068047015c3ca8ca9093e008c02b8cea870f129468141878bde179c2578b1a804706043d3845700ae1e442ee86150a7a16b401185e5070e18b4a5487550a22061c28f84930a0114462958ce2830f05143d38cd90bfe45a4401913719c6148c28894a702ce061c549913f1a091d562ee853d0b5a060401187910bca0e1ca54862d0f4e1ba422b80570f121854281875511ea21d466c85018b5a17ac2f385dd0a5e1404983815b002a04cc92f4875835217fc4be87ff22d11d5631685e70bba4c6489380150266123c92f43878bba4cb448e87a70f221d5489993190d1204cca5340238a7a06042ee87ab0b5a0e1c3a5802300ae1e444ec91068a7b015c43a853d11ca07ac6748cd1176605a429b90e119b123962ee818102be115c201814500ae1e546ed869690eb1e5422b818102be06a4201814500ae27644ee8ce914fe1a5c2fe89110e6e46e4ab480730d46334234bc757082a4ffc786449f80ae115c3ca93d31951115e62c80578f2a105402b8b3708ae299424f8c690d2e1e546278b8f0bf21ef463588750782511c56788fb182121d65c785f91892412407c88c50a7e44b42d08c5c8d2f1ef463587670f2a313c20089a713521e4c2f3861511de304420f88750f56116462488e50d2e079c567852d02d631945f38c670b62573c2ca874b226612c462e8539221e234463048e583aa1a5a43ac795189e23bc608841f1352269c0d484010bde177430a8f4b1f0a079c37e8acf023e0794826858702fa0d348c4873720962444633449f80ae115c2a08a6488af015c3ca8c4f166e06a42008875093e115c22d8c49171e412440680f9100223148ce8c6111ca14d463448e5a33a31842fc88ed0a62317224fc057166e03f43ca8c4f0802105424f8b8f08423d2c0fa85350a5231843998c64893f21d402b88ef18d6127c3de8c68893f14ec02b8795166e21d447785dd229e2b3c627879118ba01cc8d48c670bca127c1e5487580ae2cdc07e8795189e100420a87930bde304420f831910ea23947a58fed03f207d40b981e52a8e3f4412a88e786620642472c7ab00ae304459b8795189e100420a87930d2e015c43a8c690f7a31ac07e88c1879207e243ac05718220c6459b85290a76319462e80db094a548c29a8c6090bf0c4c8464465a196119242ec5b102bd1f7602a867905a64e0a3ecc53b096d1f5688280e48f7f1e840af441389ea104a385c11f03f117a620d94208bcb16b485c449fa84205f42f781e50ee64fc40af44778d1212da233c5b32171008e011801108ee056c9ec43878aca449cab484770cc65674a648b7485eb05cc0f481de80af0bd42f4805703e60e1c2da870a80af119ca2385e9093e0bd41c3876708ce1e541c284150f2218541a78f4725da051476394c902be16c45eb80570bca3d2c2b1c421084e31e202bc7930f221a947a785b10aa61d9c3bc82c70f3a1eac3c38f530ac61d2c33a8f4d0c92194411686951e5a2384472938310ee2304000805700a6122c3df85ff21a517a61e483868bcb0bd43ca8ba3070a10543c885e5069e264c5cd45e5a88e119a1c3c2f50f2a119c2f28387174610745cd877308364a6a1c3c41b0f2a1084213838718f1179623382f5093e1e541c284150f1217a43ea8cc10bca115c650910b209117963ca87d51982127c20a838505ea119c2f487911e961f642f2834f132632822f2c7910bba06542f28f05029634c23eccaf903e607bc0a287dd14991f5624f8795082a0e1417a84670bd2068c2ee87bd21ca1f043ea87d915ed1f5687287bd0f221e543c485dd0faa32fc69691570b6642e464f8457032a3d2a3ead0e50f2a1e243ea8cbd22ae511c64c47d58faa16dc3c885dd0fc51fbe3998c928fab17748ae45e9979a1ef45e585e9155a16dc3c887950bba511c5e68ba3069e2e6c19c836b1e8e1f8c5e345e98302511c1e5446785ea127c3ca83850bd211741de83bf08ce2e8c5e68aad03521ef42d58bcb22c21d4e3d08bc688cf1e5417a85e908ba0efc1de83ad0f56106c24f8385082a1e240d187531ea63cb42338ac105aa0bac208446783464b443e0880d188a330442d84668ea71e5417a85e908ba0ef40f9862103e61c2e2ee919a8bd30bd424f8795070a10543c887890bba1d4c38587d5077e27041e485e9200e068c9768f4b028a4a94a9281f303de16a42ff853d0a6e33d23eac79505ea17743c48791082a0e1424f87530e161f545d18cc1034643943e08f4b197a067456b47d58f2a0bd42ee87890f2210541c2849f0ea61c2c3ea834f13260f2c5cd8ca121ca3d2c64c819d833a1f8e0ca90b88fab0ef424f81a90f2a0bd42ee87890f2210541c287530e163d2c0f981ef0faa2f3457c8145254a1f762d4853d1a091f5617a83bd0f2a17743c48791082a0e1424f87530e163d2c0f987dd155a051478287d502bd1f763ca870b070a3d2c0f985dd21ca1f043eccaf50fab16b48cd4753970a308c0d184211e961d4c62290e522ae30f460d85e515821f060a289848ea7308c1df89c11326306a385c42b083e2e8a31dc2df05ca3ee22f4cba3069e2e6c22e89928bcb06740ca83c121710e362da919a85eb127c3ca8385082a1e4c2f785e905ea05f422c81e5071a186438595470c7607e4088811d0e1a) (ReplayFast.packedGroup 6 0x5ac0c487f51002467482f506999d241863dc8d32a0bf14d46885057a59e43e4083504f9b3e34b2672cd9f19c9411e06d95d0a087100465e503f82e656f27f5c1a9080206fa7edc45303e13f5e20581909f9b073c2f84fc783d6569a58ad5db08b205f43b9852f0c42431c90e85ef162a529a3e9c7d311153e6699a82bc9eff0024adc4f79894a03748cc4f6b8a521ccc68e4f5b8352523a79dc16d0ec24c9a798ccfd236e347271ec0d9094a496a280c501298d1e3ea94923a8a9b1534a0544a98b9a1e3c45e816f095222ba6cece3d1b3926a618d89a89877539461d4f2990b24512748cc9924562f1a6cecd9d15ea535c3818d9f1f0a23bc20d89bd178d397638581e49c9f1e346994d9d9c9e39746ce4e8388b214048634e5d9b3e535c1dd8e5c9ccf268cad64e5d95ea0f3430c815f0046319c8638403028a07cc72cc4151d8d393e6ce8d1119322bd461e8539151e10c42d285f919d2100418c846f10de23348964e43804648ea71fc5d10a1d36766ce8e3d8792367a71bc40918cd38d606e92389c4f1ba4a094dfd8a3a05926e9c169085649821f9c25106fe0fca6d1c40f04c255826cec6191b3a07cca6b8cbd2b6a367a6d0c2592ac136766ce94d7126632f26cecaf5197a36746cfcd310f7a33a26ced4d72b8a106c5e389bd16cd24ce49991429b371e544924d9988b20eec4b049258362185c229920d124a41626cbd1df245a227a6cacd951b2e3e2c14e8e3c9b2f0a6414d8e749b2b3a0c7cc829720510e463f883909b27002c22b909e9b1b02842f84a518c6a50ec47849658b6e07a40b9819e8b1301cc528451780ca16242f88517291101c603889649af727244b5840113b135ae2498c589ac30d441b245e9859a17a49534493966e100462740578926015c54c4d598f7631b26aacae31aae35546434d57a9ae33926aad0e916a9353635882ae90e72c6c4394d4b8bbe0fda145cd4b1a9a0a2c1468e7a9a9b4d7c7fb4d4b9f223df41488e429a8309dc7ed4d3d86d23faa652c1231e4131be1918df2989b014c33c92ea981b193c3bd87dc97fb3f6416d8ea897eb3f1473282851fe12fce13d82911fa92f8638e8fa097bb2ccc1854bdb9e423cd413b8f3c97a70644143d27717a60a1c13c82931ed50a1e7bc82871ec52f4e93b92c305325002144c28903212df62c195e496eb1a8432449e78bf6279a5a2c2071666415259ac5ab29612cce3828165279d2c7e305944093ef4aec4fb8e7b04f63f6a4fbc29104f23972144c289163e2ccc13d89f696672c7c7eb82911cb12c7e149829504fa394a58dc01b001a0332589c2d31f412ade00a800902c5078691f81e093e3303458f8147156d0a064f88280942f09acaa2809f03b90a061408a170536563250bce370506393a506c01b001a0312501c00b268d27e601e815a93d719bc93649e988fe48d24f1c261032126f60b485a5127d0fbe1f792db07e925863b380230f5d22564b0903a8fef051c3fb9148850327c47bc8fc70502399a403c0af100e2254900919c9377035c9e649b1815e17fca2a49a9a32a25724c9c99308120ff45a24993966a1004626498dab322e6420e8ba0928b068c9a149258b1649e248ec5b90ece1aba364c58b0d9244d2478d3e521f642ca472c4090296463c43ad061255d211e2d48887226e47d2417c45313791f56180805b0a2a046c3d347ab8caa00cc24347a7813603d23aac6bf05c20972351c787078a547a34bc5b10b29198e13e8103059a02442f4c82f063d17963a885648a7b1e443c9911301c914462d693188a1b0814103830a8a031e443c987d489eb4934004930089a71ffc2b995b2895f0024904449f835243649384471a15e11c2249c14b028a2b7a22bc00b23f1104e86583b4871b16c41c6401988f205944ca80190e0214721c6c4670e961e1a02bc149169d008e02b802316a90636a5484670e45008e22b80570f2a32a42018415071a008c3c887930f1248741a78c870672402c0c6841b08b6413c2098c28831b115c02b879500460e343c8818d02e617bc2ee81df1f0a127a1c6c18d0046115c02b8bb3071a1e5465487891f0a0f0420d8493190d0e361c6805708ae063467585dd22ba1e543c8849f832a32a4201849e871b015c1c68bb288cf198c3309126871b068c0c6845700ae1e443ca87890bba32a420184af190e0f0467685a322c233a4233813d108d0636011845700ae1e5426984f5031a17e46548bb308064d24a9285e9190d063627a845709a6008c02b8ceb176617740c6838d19d906363ca8ca9028a063464385ab0bd2293227ac4d30046115c02b87950a0210546548ceb08064874286879519521e443c985e70c2a0d3c643833920160f2c3b38f850b6a116c0ea8c2909ea11947d6450d8bde17746ed9225079514063ca85f90a0220048b48ca88a031fd44c8921d190d134e02b8ae2895f10cc249c4d32289061e3808d1c804712bc01187a70f561ba422b80570f221e542f785e70bba18546548ceb15c6100c0d485f909262ecc0b981e501a2140467685a322c233a42d98467030e165409e8ce3094606f4a34850c8a0327744ec87a70f221e4c2f385dd0c2a16f42ca86892112192435192150f0e33a439b8bfc8927115c02b879500462b8c20a87950f221eac6548403077a124a257c0230f56115c02b87910f2a177420a8ca915c6))) (q (q (ReplayFast.packedGroup 6 0x1ccc6464c198b325362609c5391a252f4e1d38d34942f285c79a4b95994210946224b8f8786255a5c4c4a523792a9e5538c77084a30824abc3a712ae2be2565c59f18d62f3420481a315874a5c88e918e92af255c1d390c91596255c5619447219214a41d3845902fa576c863921d03d617bc374853b03ca03445c491af0ffe225c69295d11a092e266108a71195e32dc18c8ac9aba2464ca6d4ac583d6576a4abc3a715f20e9c56283a715920e9c5618529250224cc0f589f10dd214d46228a931a4a255c68b4acb979a575c6604ac5979a4b14650411d8ee611640be87af0bde489408e81e495870e9c57c8ac51586511c1d38bcd24aa3b82561cac5074e2b0c95490b495872b0c64e4ac5874e2be4562845308b22b2a562cac5159b05f486395db0bde3972562cac515970e9c564cca1162e3302562c9330e161f62561d2c517912aee0fc95da8107020c1284aab8bfa452487389aa9553431c1e5411d823a07e2553c41f083a3062551c93303f204743ec4aa18b0a161c8774a6783f224ca510c7b10f26551a50fc40f2ac12876755912b1f8127c6229905892231ecc3d885932ab91f6690684530b2647f22ecc45303620fe21d3c3c9074d15c627984fb0be1156600a817124bd0ebe15e8bd285030a0450a43a78ab216d42948535078a258420d8911172e15c40e1919b0bb21f641d783a714ce1cdc2698ace8fb32e5c011923b0dd2258420d94f10e6e134c5668acb15861ccc564853f143915c648885711b322ab22b8c3c512222a8c5cb802324761bf438186e912c2154c0af85350a5216d43b3861529e22a8439b85410ae210543ec8553029627c4566895715951f666b18ec703aa075c2ca8e8d0fb200240098061018e376407f8e248ae317f450e8a1f0ae22882551c02324761ba429a85290ece483429d8aa3154e2aac86a8aa892230efc4884a678a5205942da87670c2a262400b9188922324441e2802324761c0c37485350a5216d4a7887370a82156c87488ad101246bc6398c1314ce255c6384911878a258420d8a4b004648ec37485290b6a1d9c90690c929e21cdc5c7855b232e43a448888a30af22e542e988970a0d2a86a50919a8d970e0c9e591108ab3154c2ac80fd03f20f140af802312c248ec20d87010e062a840e18a4b01ee2b3c0a58e890d962aea550c02324761c0c380855302be03f40fc8ac52192576c07b8aa11712051c72c4ac5804648ec38187010aa6057c07e81f90ece3b94562920d01ee2a865518aa102961b2c7444ee581fa154c0af81f91dca15cc0a3855302be03f40fc8e589dcb051c011923b0e061d9c9069057028e10641988ec306322e122f4d0f108ba14022acc553078a057c4b0841b0ab2070c0f98a4b172e17a48648acf029639622f4c1c300461d9ca4f81f30aa6057c772814b0bd23b1a772c9610836292c5674559878a25842a9815f0ab2432422c81f321fa39645c4c40108122e222acc3c521ea1564562cac51dca54fc20a855302be2b3c0a592ed1df93b96a7885970bfa2b3c0a58af715ae48c49ea4559878a15cc1e280230ece527c358923b0df21c0c4b081470b3e154c0af85fd082a43ac7638f070e6e07e40eb83351d1a3bc46068ee5046e08f4a89816106ca3b6c6ec801300565254af98273102e15648508eeaa1eb154c0af8767241a07cc87a90fd8296051c55150f58ece48342f49057971e3b1a2f4c767241a0f34011923b0e061c044b0861507be0f847608d5d083209d41988ec30bd23a2407b853920ad15c60a58570a1e311ec00c50ef8f5e17bc0ef50eba1d224440d48c78a0c3418457b50d982d642d286ac14b2b91134e0d184d2922b4d8c1e744d3a31e134c48a50c58562064285cc53b2af142be899923aa14710045d150998046431a84bc41f232920d6177883510d941062008cbe97f30e7416483d2909310046114573881235aa2b8c339208222ac42485730ae22fe2846c5df03b92b16200840915892f9e0a3859f02d64ac45f39137184621ac8be506994e62c5c5365061997e2c5c64f50578c0e1462827c40115ad2e3e2048b8e9ba710246344cfb82d2068c0a385fd215e06f265dc4d701ba496c2bc9204959341248588ac897bf46549ea4ac990222b349df8ac8972f1024567496388b60bd68a785df05e91f066988af5209e33a465d896320c214a461e8cfb21922e5c2d58bc71a3a32640d18dd302d226143e080dd0ec2203c07c813d18ce414c45b885510ce01b41d083a52b960cdc1118bdf032133ee67d8c3c972f10942158b96997734c465d8ce912c6413c83084530a5224cc82c81eb0dd214d45478d11187a0c642858d1c9e630c6405794549a57367c6954cbb95ea33a465d904f19f7410c2a08a8f197a0c6429481a9083e11bc434886d10021fa48ce8d110a5e347467e80db29b532ee4b18c3c97bf103c198821504a22f7c1c94cad926614d430f8d9a992f036c579c60b0b564b3c25287f3112e4c944904963a09e33a48348cad15e6511c64b816b250232ec20081a90a76150429a8cfb151e258c6884cada09e41a46748cad15ea14a45e3853b0a823cc45474cada88e4a0422d917b222a17bc2c9853b0a82079429a8a8f01a234442ff80af15ea32b47f58803226e32649678cfc995b31d482b8caca0d341a46984589828a162282fc16b085243f20c4c4010352) (ReplayFast.packedGroup 6 0x27241e289e50792255e2d894f10e96255a4f2c99511af16c4a78874b11ad27260038d11078a008c91d86e91a5a061cabf853f19f926e643788cd221d264e0038d2c92af008c91d85b129e21d1488389a7139225449a489b891af008c91d85b129e21d1450391068ebb117c3ae8f4a917f1024636455b97062eec8798bc0874702bc6fa4131aada4a547ad40078262001c2ad83a311ae22fc5498d17188a239629490f31a49235e29a855a874f1b8c0c840078ab614a41d18007191a14d42a083a70bfa151469d8a931982345c69281a90f1a31ca098c5410ab5001e2ad80070a6a1504ae6813108120e8c5e68a931a2e068c47287331a0a148c692400782620d54204814b117e156c1d18af915963f1c54985351a2e001c0578ca103724dbc8b587ff100634940688897226e477c2bc91488263156c09885350a82573445f83a318d62f345498d1711ae3f5ca418ca102da22d446ec5291a49235e1d1855b2b9a2f3429a8d170a822a4c86f83b9194104c645f83a318d60edc09848bf87460e9c69d48b98b364682452c429084631da098c3a315f204c465047eb93ca25923b4c60b248d1abe216842f1705167e0d181a9174104c658b81308ab70e9c4f083a387920e8a295c4011989134e3b4876521390e8e1d183a70b3e1abc3f5904f155a068c21787bb15ee16d429a8aeb0a561dac1dd84d28a572ab456b87bb15ee14d4575878d0346156c56a9049101a2c7c2958aee8fd70e9c1d1859f0fd61abe57e88a517a1167e1d183a70b3e2bf455681a3085e23f42da853515d622e43b583bb172e134e56784d311ca1cdc3578ae691732b5485883c5159d167e1d183a70b3e1fae93d83bf0fd521d629d8bb88fd721d429a83a30fd62e6a43ac3a310e9167e2cf81470bfa2f440d1925513264b148c687f5100206f47eb8c4718da520c65148a5abae331243ac7bb17951fae0038bbc8f17051c3c547c3885a22e225dc0af09751d763ae8c7b083e30723aec425083a3092385cb3308f623740b2467d853638ba255c329082d0e8e1e483a2890b346c3dd8d14800f2c5c003840902610e8e2558541074612142ad465983525152242c3bf0a760e9c32c81470a6a0f142b9867d000e121233eccb5162e323a32cc5350a7611d21d1c3a3095615042adc3c50a7614d45758b97144a2b9c56780af029612ee43a81b887470efc0a384ab0a8214d41d1873721d2156c456880914da323c05781b908120f1462443a3879a12ac29a83a70aa614ec23a83c502be0e8c204813118910e8e29a85410a76051c2da86b10f0e1d741d18c8f090b322ca0888a4874718342cf8147079a05ac214800702622aac67a88bf2b0612ec619844f1e1d04c6306859f0a8a43a40b590c30ec610a455587f30fea44dc45784730cb2214448b869b2a560e8c09883a088eb255c651405988022f7a003c59f028e18342fe854521d205ac861876308521fac55587f30fea1f2c45984730cb21214428891710020e84a9583a3037a461c39380590cfa069c0d287a5000e22f4375847489570e9c38584ab0f860efc5cc47c395fa34e466293d318d912ae1d3870b09560eec5cc44ab971e0eec651416f8f86235c0b784ab11612e3e1ca8b8f17331eec8304b8f998a2c5c57e470b874e2e3c5c6916b0e1643da5c7c553078a057c1d38b8f0ec610a43dd8dd315ee31a40a3816b218622fc3f987f5226e310c4288917100221ac227952b230e11bc78282230f4a0c4c7138418971f17f457e859f218644dc464912d1a712e366518a4b8f76327a47ec7bb15ed22fe2048147085a1d8c861816b25dd22e62148c14826319f409847fd885211ba3c5ca4b08d2068c2fe81bd100644dc89247418802102462546bda12e46ba19ed3b10fcd04c6393859f0c1a17f42a288bf0e821e2c47e87a50ffa1af419e813111712b0e0d8844f253929ae22a93089327068c2cf84091585255e68d8afd0fd63422497cafd258a2f423f5c16b21c1127e0d8844f22e50e9e24f8541125e0e9c5c787eb1326008c2a98957179a068c535918f0ee651243ff87af171a03e420d8b9892af2e3c01190c712ad2e66a0692ad09a52e361d38c4494d742c41d38ca092af1fac1d3892f171e264c20a849f12ae33045358aa719422f4c6224a6b83d2116c7a58cc114c71074650492f874e2e3c63547eb925e10246028957093e31c41d38529250214d486487eb216229aa3f5c409148a2e645e08b831776109418c80db08de1fac8c0492f980a255c24f8c71171e0e9c5c68a63034614a49408535219230d4607950b125e317a602c541093d2f4e19c8bd297f3129444b91de97a706a42048c04942f4f543ff885110b22fe224fcb8f00460e9c2fe8a171bb22f4ca248c1918d6052c2048bcd1dc2432424f8cc098332e3c01190c717a72e3c1d38c19142e37645c78023074e31ac8bd84091dc20c645e98b9521fd285e5c78023074e285ca248e59179a31ac77081a30812463c29687ff01f2358a72ccb8f2131285e5c783a7142e30665e68c6b2162328250bc957074e55ec6608b8f0bfa14e46358d351a2e052c9ea905b183109560c88255142d32de65b87331965202e26b880a9bb30e9c5494d6387123492689c1a32092435c4ae4cafa1be345a409d049084e204a648c59b292d32362008cc098e7182c9884c7183d246ea535cc9114d6)) (q (ReplayFast.packedGroup 6 0x61620d952481eb1eec5e840e98092001c0748d2d0bf23674a6b8e43178e1c0c07a40e98092001c1dd80e91a5a17e465e8e9101f20f1c46291c915e903a60748d2d0bf2535c6ce9507178e03d661e81870346202a074ca01069901be17d871080930124074800700de07a483f90b9151e03d482181e9197a34cc0d48e4f0c1a14d46ed85291a220f1c2f98d1d233a105426b88091ae6175a037c00701d2012407a806f031206141df85350a7614a413483b5078a1442134c52906762a5a0c2c6010a9616d430b85350a7614a413483530a6a06241da8185209e2b5c56a8aeb035246741e287ff159e21648d1418586a614a429d8535030a10042b98cb5196232e43a785ff015e01cc2d493e508fa22120c2c18906a60ed4294853b0a6a0f5c0d483c5082a264c8aa816b18ba318403985a903090f5e3068c79196a32c465c8763015e16a4252958324221d3c62743b58a7614d42958cc515fa328c68d8d09035205ac03985a9078a10540c243538a52062454b83bf067714ec1e288d68313180429d853517b216d43b38189071a008ca788bff0e8a4a1a134c76b02fa11541dd838d180623c41da874520ee0d4c00694b883131d3c268956880df001c074804901ea410c5478cbd035201bc61e8319083e14d4134406f997a2bd4821806f082a057c6338145031232648aa88ef1a6506266cc84551a66108c782406f997a06a44fe89fb20860d5429a88ef1a2214a46998e4f0bfe02bc8ce8d1d08461ffc40284d710b2225c4be8769112613a427683d70dd61bb42b685750a8e152432a862b23be1f1c069833b00de062207ac5230c02453c2918527078a119c29a853b0a5214443b5817d22d637ac0328d9301e9144646b879f0a22232c20484290ec618340b581450d3a0c643fe886b10f644dc377914b19ed1a7661b8e13185d14466308c6521e63042233c3bf0a6a0f1429d8bff0a52113c5ec84670e8a1d2c59988d70a223f5c0c880cb083202b473c87a31ce114463a5874516661804294853b1bb614d4227854b036216d430b832904c20c2c187806303a61a7428849939892323ca08840912af051490548d78c1a28945368a65151a2a143b18e1291972b0457590f315dd1e7e6478c1b21e6324a3bfd54d2099144628887228d3b14a429d877f0d3a12dc6f54511a10e44d43738c032825119e300853b0a6a16d485993e50a2223c45fb87f1209a119ca54832b29a21c8a291c527151e148cae68c3d0a6a14a468890f31a39148e29183bf1931148e2938af5151e14d468880af085205ac3cf8e3718ce05140dc87ff1006200444b913710d24a6489f818308de15bc67e810323be148c68e479f8a4e10a43b18af50a6a34443cf853b19f91e7e0b58a8f00e6452c3f987f910a21fa41d09351066e0c6c18c8191187a113ca3e4527ab6a149c0f495cd2aea034483f8a8f187e0c6429a85290a76344468f960519fd149eada8afd0f3e56d429a853b0a52346c1e28d090bfe31b42048145099301cc90585a900e627d44f98d0f094a060c8dc87f30fea1fe42e981a7034a225c400907123e206e426384c901aa02ac32895c08783346c6848d290bfe02bc03985a9110909a64d88d10809309a43dd804904d20f241e083bf14950f061ca83c50a4e2bda024c269000e03a43dd83c90f3a07e487b8b8d03f22a443b1842915ee281c505816b078a374c63481450092310c18c87fd10d621ec89b86ef2296348c2928d028093113c24f93f501d64bcc7a58ec923ce1064020838b009209d47188f231eae02bc0384059883a11bc02c88670b8a3ca2134c3c904d2232c46b83c1077e2e321e0c95704d2232c46b8afd198a4d241e049918d62549a4abc269119634e446bc0e911ae0f2455d83c5004648ec380816512ad235e1e288d70046561c0b248cb84d2001c699800701d22a3c4c988cb1b3a02bc2fc904311de32f40d4841d187a0c64a2a48cb9b3232623aed137229614c467c426984d21024ada83c1878a31b2134c0e904d256d41e095b503f243dc5c64269800e03a413488cb0eba0f242ff95b50b621e7c057899101a22bf40b591c921a64a8c46288c700da540c44b888f0d6214946cb8d28932317fc3cf81f92b6a07c49fa841b15fa311c8e483192355232eada875d0bf21e7c68d88cb07922bf2465c16b254614c4a81415582a2055491f479fab6a2a5a3aed5b51a711246248856a84d356d44f240e98a8203a4134875c87830f045c6475d8f760f2457b426981d209a43dd83c5077e149e3ce8b8d197e4554634426981d21eec00380e9078a374c1df875d0f3a282c5c6816b08521d8c0c0826918d2310c0a285391a2a232c2e8879f230e21ec3ff88030ffa214444b91372a564a64169856f0b52143c68185271a45232e29f8d0323d2505a43dc86710d2245c40091870f4909a6503853904d11d763ce834da9ae34b2074c54101d10cb61c18d7281d3272429c800713ca03a42958d39198a0d340f383c7082a0cb46ac434d95fa0f149e98d58865b0f045c6875d067221ec7a381ad069903a61e48d391a3616c42a5861715fa1694196876b02fa45ac2ca80d101d2128c69488cb23bd0cb669c8afd078a35645c68327932244dc464910e84d3039c227832d093e164c2d886b10f0e1d143a593cf064e0c3c134872293cb535c69749c98ece14e49068d99132a) (q (ReplayFast.packedGroup 6 0x68c1c4c4a501ba0e2426b920287a3005c622805907a20fde2a0851687a3005c68b8059002e23921a3c01728ce1abc1a381a3186a15ec4068811100222748ce8c3119e601fc6854347802e156a0c6ccb7174101fe377904680b3005c69a8017000e367c03f8059002e330202cc0172a020d1c0c6801700b217b422d816507a2283c98943d1868e063402c8157004645ea02cc01707a201fc553805907ee145c7708319035210042fc801708de515443780af119a119a28bc0171525016600b83d10bf2063409e81571dc231ac02c8ca087a3005c0c683d1068d119e68b88ed29fd0f462339500868f01fc00b8cc1068e063428b8157002e01fc1fb8347131a32345e68ca1152605b486f8d17127e433c1e84517802e01fc1fb81f52a02323420a80232a0215b4a4f8be51e8d0d1e00b807f191a0fdc0fa818d0b66152c1dc84150a7a1dcc0bb802328923b845e687ad1526146c1a343f78a66005c03f8cc1031a0f0c00b807f0aca063428b81e7191a16cc1fb841522463d1c2b6cc6b0672328228bc56d0a7a005c03f8c8d0a2e159422e818d19420f0c20a8a5318d515961de818c8a7b005ca804517831a14f428b85648a7b005c0c6853d02ea17e4650904901f22314476853f1a0915b600b807f198114f64a782ae8a67001c00b8d9e8a2f51241dac3b9004501fe00b807f035f4324157419da19234ea03fc07f002e277a03fc017055e067403f856d25020ed400b8bcd1dc2068ca858a9315fe32820cec07f033a005c9cd419d802e3f6c068853d2502067477089f115261c0418c861b1a49067694080171fb6175c2b6818d1a2e46ec3ca81b102e6185c2d9854b0c0a145c2ca876d033901fe0c685d7002e176c03f82af250205d40d78017034617e4770880b0a5a34920d7c0170bf2328468b8533209249f46824175802e2f3203fc5b30c2e05cc0d881e72af606bc1fb877702ea01fc50991648bb7063400b8d37193a55ec5e4904910224a0444e8c410a5a348460980dd27d614fc68045d7802e001c695456d878606360c68565802e27822a6c1a90a9a572a197c7630f1a214442c8917074a0f6419787a48a4718cc322870a831b005c57c853d0aca005c291818d219217e45e688fb1981159600b818d288e3b82291c18d08b22b320c6c18d0a46005c29e85650bb5148e29e818d0ada005c2b285230bae323457c89b908dd175e00b8319152515b60c680170a7a15b4255856515f2005c29c853f0a5a443c68b8d0511a234922b6c995058e1e542298aa3036224cc4f887d9241a4cac37c81170eda0fcc1e54565858e2e52291c1f9058e1e5422981b103e21c3c8a1852326561c040bd8f2f0f4e0b2479b44ab802e32320c6c017031a15942f9418d800e005c3e0856d079a10042eb81f914c63b8422d818d09563d2a2f9c53d002e176e5e689bd15f1063622d8703253645ec2868aa11e064fbc2ee818c8baf3b842bac45b0e06039c488456d9dc2071466045659942109c5e643f3ab2a0fcc3548b748a7b005c69a45279266047c3ec452388a62a8c79f45119fda0e0c1bf836f07023fec7b98fe51de6266c833956282a705640a9923e88f711e423d8dfc80b30ce420f8401142e0162233c3b921310fde0b981e720790f5e29e8708876b005c2048c6a865f088c12994d280931d9c19d874f0e8a0ed200cc32f27f5005e00380490032005a1dac76700464a1a00cc3c900310d4e01194fc803316d43d083d70032148c00c83f70b6a1e841eb87c3178e0d4c1e28e3686a70ed457a8145078a319a00cc5b52336177c2ee87a10a220d4c1df801886a70fec71b9043279634cc4ff874d0e8e441ca8340198f4234cc288875307ee16d48cd85df0bba176c3d083d70a6a34443b3852906a6006491d949f0dd21be437e86cb0a76068c2338ad315ca2af47bc8aec8a2316d43d094f11a650fde2da87a107ae0fdc2888523978e10bc1dd8e3718ce549457a43f78b6a466c2ee94fd0bbe1e8429a8d110a222f1c0d18c9b07ee326444a8bfa87ef0fec7eb90431932526413090490ec652dc1fb45118b6a466c2ee94fd0f4234ca224c76f089213a64bd83f18f320fc432444d18c025562233c1a3236254944088c5b277e318a1ebc5f30bfe188c8d98d10876b436c4898ad286a7106c21084272b8a31d200bc3bf002d0d1e06b8e96830f1eec54b4017802e012400383c507920d1c1da83d70bf21eec0c38ca3117e356457e84272a49061e4b083530836269c0c3895087af2a441eb8b8d136e0d4a1ebcdd3084e4124406880f01f2200489b886715ee31a42378145037204140c143538b6218543b38e4329e22f5c1a943b5868e2f2c2d887bb17a224a44c387671c8653c41a9c33b2c010d1e71b8bc7151e0d1c6ce90df19310d1e64a8af102da412486f880f0eba3442074c5a1127d005e02480e9078a0f2400b433b8b621d2c353878684d31b4ca8785db2202159207ac5b10f0d005e00b80f504d21eec13488bf15fa16946ac8145294a12b2134cd3915ee10bc6e98c692a4a52c44cb85a9031314c468140f5802e03d45e540218a7e340a00bc3bf0792062472186fd0e0226543b386150b62152ca7887450e96441c00b802102fe165429f84b6831326543b386150b62152c3a783bb0f0e45e41e386a70312005c010817f0a5a26220c4d133068e527a0c3c4092a49) (ReplayFast.packedGroup 6 0x14d4294853b026209843d0801d0a2e078c1bb860107220594308854b0bca5334a5c80f1065e003c20d81d50f5244cc22a8c030d020c4c128437795d6343467a8c9718650cbe3d0826101e207442d685350a761804a5c800f21661d242f280070a521de4076801d02ca0cba0f1cc1b191e324cb048c8a803b00743d041318f42145c00387790a5214d407682610a82059429d8937144a29b45448a7302a616ac0f185ff07ee297409e80f103a20ddc3c48131057606421bbc5ad0a6a14ec30090b30e9217942a087a10a52059449b81530ef203b4197c6110a964a1c2f8914d0b861b144b990b30c0216b41c8838305763512130c5410a7614a42d685350c02001c3bc802304c207a419783772502527c3b687e286ef001c1bb845f28ee26d4224857b0812204462e8c6518c222749f54449800e11243b090df209205b46868b7119e9117e5e18bb9177a58245c2444997361fbc6474377948e29b45448a8d150a51dc4da876102da12942d385d527d50cbe29d85290b5a14d430086110a9643240bb94430dfa12dc0048013213e552ca394261800e1de43d08517079503c629481650a7616b429a86010bca52e40078500803b180429d85ad0a6a1504294816502a61c0c22d8635003a003c103850d11e251ec84f871f065203c40c841e3883a109452b41b58f72001a0c6c1450bfe068c8c2417598f241245d140ed8a96184430080ed03621e542f884530142078c99185d882af44f49ee40ed83621e548b5851928c101660ce94ae800f001c00b80591a6101960b6913b20910166032805920fe03b400b8c8d02ea07a42cf852904c232840c681570d5a11f419790df233a06d45e0432f80b2005c233418d802e0194646805920fe05d40f681e90b3e14d429d8529031a09841bb80ed065e008c3b6949e86ef005c0768ca1195e1592197c01700b241fc0ba86010b5a1f8a130c01700b241fc0ba81ed152505d600b8065191a016483f86010b5a03b41bb80fd03de14d40ba8ca10892345c130845f03ae17fc0578d3b19822be40d48feb02d611543ff8313065d05d602c85290a7614d41bb801700ca32340768ca102ea12ac24a81a9002e03b40328aa700b218042d684db08aa467418c8803185a2afc89b8ab089b7342c6798ae9208a30c224ac01701da019455380590c0216b46598495184112ae02c852902ca14d483f80fd03de019430085ad002e116c38181530a1a271c4f68313083a115224ac31908a90aee19882ba87ef2c6489042bb8c0216b41c890b3297225cc1c1800b058a0aec36e827282a7116c381931302a624420bac0ed002e0f2a032c37700ca016483f80ed002e14d42948d1719420fdc0f4817502da34ec45a8d2487ef005c0768ca106ee016429a8d17015e14ec1fb846d1a0a2be4086816b21f2452a1fbc01701da328402c85351a2e14ec1bb83f70c1a23743b18d0515f212940b5914b0b521fcc3fa88af1002173c8ce43f7802e03b40328ca106ee016429a8d17015e17fc29486010a7616b457d8d271a0e05ac8a585a900e61fd444288010a79078e300854b0c2217c405083f903c60fd21bbc3f700b101961bb80fd002e0164076928100ca31146388bcd034637d405784678a6a345a22ac5ff015e156c23740658f2a41fc30081ef00ca24921bbc05920fe005c940837703da31c452d805920fe07b400b8535150e14a429d846686ef005c02c80ed250218041bb83799b361e821bbd07f0a6e01940f741e386ee0de48594065836218042a5879508a6136c3bf83cb0c2218042a581b10f2a17c426e84df08a6565494285ad03c6479c01291fd00ca37ac91983478ea251e2086c0730219098620e88a5198506761c0819c81db001c00b80ed1a61078e0ac849481db0d1c076419d870642ca076c0590b5a18040ce84ab258211548b580eb28f606c429d801703c614a40b2944702fa2a4c68b80af141e03b413089d503220c6c57c85891a09115602c8017033a12ac0f18455288e4b04224c0171a2e005c54980590b5a180429d907f0bfe02bc69d88dd19822be468281a90f1a108c7f585a900e61ffc442876908fa354c6a18567260e15da130c1650c0216b42a586110652098427493e526361124a54867128d513a6929816528725094270914081db45ac07680eb036211540be86010a9618441a095390e921d4427441e388aa14a40b2817d0c0207a40f192f30772502429d8a51247d12ae28d819d002e511c25581750a6610247eb948313a912ae02c85290a760674a23851b002e167c255818d0aca14ce02c8529002e14ca2b2cbbb1302260c5228bcf176e2f042ff919d0c1a1e3426b87ff100a25f4432889711261bb437585470a924fac9a795b68ab721a44378801100e14f690d81b8831b063453845339526345c3998d24833b001c00b819d1a61146e2a0805887a3203444c9228833b06741a3c53500b1067600b8c4507a2005c1a3819d19190d1e1a383d100b2005c28b851b1a31145e0be85168a3705f402c80170a7614a428d85170632005c69396071a0d146e2a0817d152a145e3b98459218e48742f793f103c90d1e1e88059002e0d1c68c8bbb0a5214ec3b981a30f42342c67980dd094a0ed492d434780b216b42a580170f4214ec2a0852908ce0c640578347219205dc2cf84a31bea26eca918bc088cf005c5228a831516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e444c806d0d36532c4b240598a820694084833f00b2289453283b720d106962a08109034a01641e18a64834b001c19f859d0a8a069430781a30f162bf486492810a5251dca4c8ad515de071c3b088151166129429d8ae6834b042419f8545000e06941a18529072e05d45568b9b1786430c30587f304c2129429f8bb8872f32b4523434382120cfc54b853b0a6e11d20d2c1a5219257745e8417583d624ca084c109072e0d0c940817508da070c29494470a6a14ec2244175838614a4a2383a3080205d465c881101b214d43f4918119690e8e2b185290346259c65c95d319250d0e084805918da14d468d834308da437c1db8ca28687042419f85351a3602bc0d185fd068614ac662842128a90d0e084833f0f162bf402c8c6d0772042419f805918da0e5c2fe8ca31a260d0c0c8439782120cfc1cb83a3063211b42948c370a6a1ccc61943a387e617f407e8529136a068c20881c910221fa41d1840109262122208c42129cd0fce2fe90c928ee068c0e180fd00b214a407b89b50392203440888010fd225740c883311d2607bc29a83c3230231821d1c1a301fa515420880af136a035c2908c32872f04240d18c470a6a0e8c68d43438386520c65183c3125d042619f834302120e5c29492811786428c5d181a90a6a2ef48ce8805112656dc23f8874872f258c22d928109b614a4381911522f60e5c0b287710eda0c4c18d850d03224274a018722872f258c07e94470a6a14ec1cb8ad5282246a21cbc1a9080217f458b841d28aa02bc5754109821214a429a853b08bd042602c810906260c6418d846d182226840c881e518460e5c1e18ac0872f06a42fe8147123e0e5a0f2c795241a27c43ec90c908a606c450f876d0df207043ea83f2821317f465681e502e607a48a785df0c06471c0ee841b01a204242378401109232d424985290a761f9465c8bf919610426434886d10021fa4084810b015e01b465a94bb12c9079665681e507f610047eb8d7b0ae6212482789cb095631e422c94211d061be4370821f099112ae86187f90fd2124a0f2ccad095613740be877308b2508486395db0bde14ec0f290890c42529a26ecc1b18f21af456a44ab8bfa2f9c5608ad7083e06a4a2a80af0955136e00e8ad7288e31e429a816b0a76512c55544938a5214d465c84931969132619893da895714d4575449381b646021a1cbd1068614ac236849315fa55d429a853b0a52034468d8d092c0a34a2249c33f028e14ec29a8d092bfa346a1a1c007067e17f42ce849315fa14d429d85291a36342469480af097611fc09e83431109124e19f84931946016400b83b713a9124e00381470b3a4ac43fa8801037202bc29a8d1a881304f41a1c06d12c90cfe00e8bfb003a0cfc0d185351a2214a40578d1d0e6603642369108867f007400b87c10a6a34445e38d3312c614a429d8c3d0992347202cc01d00b20d0c2a08a8f003a01641a184090a6a3dac6884059836a01620d3d08d229d016600b801d0926016425583550eae102419f81e9034e10547aa44ab86aa1504956433f8926150452341a798e202e62a08a9680b3001c00e80170f8216742fe814b0e7e1024455884f06aa057c24987571e1a0f2c20a8419072a0f3413a8ed30172138c0d281eb219201620d2d0c9152d02e69a194f9034a069c01880b90fc2206c42293750c4e0cfa249c0070f7214d4249800708120d5400e80170eae12ac20a84db02961cfc78681951ea9136e1aa84ab082a00746888bc7003a005c1aa8757081207a47aa8d330a52258c29d8d1d18761326b048cfc8957102400384ab29f202bc68d8c71177912ae00e8bc7003a31c469944938a6a001c2048355003a005c3e0859d0e7e53e49a980af1a36124c65a4495a4461ab2249d0c90795123e00b83ca891b2fdc4d244898b5a180498380c708ae25ca234c045278d119e0d1940488ab19ec3794385870a124a225c6510911104e23c852287e31e542ec43c18056476a1c7c4e50f55043e087895a86ef17f44d543478ca626721a1d0e5000d0d0602295f0865f1ef400340178ef2005a15dc6fd0df21c040b2864884c316ac490401d803a41fa0f1cdcf1722040c6e3418d8c0216b416282bd012e51ea02cc18d15f9007600387b9003a01640f48bd10346134454b853503c614a468d846908da34a405780d92889078e00e805903d22f442688a970a6a14a468d87331a5104c681c947a80b3001c3dc87a100b2007466281a90a562bf430085ad03d62a5c29a853b0a52346c68483c10bfe11f490c891e81db433c1c7848c80b3001c3dc87a101da007430085ad000e07ac54b80590ebe328c0b585350a7614a468d8d09078234a4967847d0c1655cc3fa85670b9e2004ad84059803a07ac54b8a1901da04c402c8751068e4f9423e848f0a520f02076c007003a078a02cc1b10c0216b4308854b068205f4225805901da1e5c1a141e38f722bf2098c1310f4106360038c6d117e2f440c68d1a826307ac29a801d0aa6001c3bc89d50f7214ec2048afd152e346c2948d09028a17fc26440f1a1962f72076c3f10eea104a00ec2610786098429d85290a6a001c3bc87a101da145c098801d03c60ddc2ff832f0b5603c409e83f7196232e4b048c2281e3098400387790a5214d43d080ed003a14ec07882bb1fad0cbe5778ae72c122b02078c0070b5a) (ReplayFast.packedGroup 6 0x5ac58b841d0f8206b46348021058e054c5e5904920a2204c2088a4d101a203c548813f0286200442a8539074a265c68a8053037e0c7c05487c88043005c00e8ee1000e1ef40328c9f083a1004196846f06322a440108007003a1ef464f8257010a019420081a9083a06b463480171dc20cb423782af06322a442968d2306fe498c10a826103022c5c3e0816b0ec2281c78185ab094a0e1c2e69159066e06942e083f6834b151c2e6813d04a6361c32d81a52ac5094e89784b90d42500c35494cf213a19243d685850ad609a423e8253098a0f64430888a870f182c3e6857d1102216c44e8857074a0b2416a82d31c7e0f621bfc60b02d61d842d58907121a214442c87fb074a47cc11182c900da0f641f985cd0d660e1c457432d84ae098400b801d010a001c3de8065193e06b46348181162e1f0420e816b0ec2281c78182af0b56219c4358851110e44dc1d083a523e64ac419b822300da04f489783f328061aa435982bb1a061eb49678585152215ac296847d290a348a12bc261003a021400387bd0662019464f81ad18d2107420082750ef6095c7fb832d07023bea12bc017003a3b8400387bd00ca327c0d68c69010a10740d4840106322a442968d230042182c0b587610b56129412b91f30fe6214442c88af074a17349864257894a182c349827500da0fcc11183a510a6215c42d87d1110217342e583d90a0e095c9b8432d82d61d842d5846f1fee36b46d7886710d60dfc45791371efa19dc8f984bf1295098600b801d1dc2001c3de8065193e06b46348085083a05ac3b081a9080216ac39b832d0efa241c486890f10a221643fd8871074a47cc2378223059201b418c83d907e62a442e485cd0d6614b41308d03094a348a196c007003a1ef45038065193e06b463480850302005c58b87c10e920abc3a882bb1dc20cc420e81a908021a4c39186e3132e34541968f3115210cb600b801d055e001c3de8a0700ca327c0d68c69010a060458b87c10e921d4415d8f031dc20cc43498723213a1dc43d687890dc634544cb83cd0a0211740b58761035210042d5852d0a7e348c681860b09ae1294a17832d03ae0e0c6d28dbd05b6356a0d6c41d010a05ac00385ab251105e60bc81ad22e50fce10a833104a10196003801d002e01943de8397855e4a0465f4065800e007400b81dd0f7a3c0c7708cbf07e6103c042801d193e05ac0038761084a0cc410a81e51796068c8248065130a203c19b813d116e44dc42a839323e60e9439b806d04460e5c12843f3810a0604247439d884a0e820d2c7cf0e85021619780070f720694042801d07390f4e10c81908747105c0c889a32609021604283c30349021604281dd00460fcca2483a32502007400383d3193d0fce1f983a3000e007400b8c17193e1d840b690491026203c7708a9110aa0e9416a852d1a4600842d3933a872f1a4c359877d0b4e340a042c01d072e410400e83a3010a0e5c0d28cbf08220ee464f4411803a001c86f8d150a42348c29895911a05021604283f3877a0692042c397003a02140038c9f17960f4e65f92c718d10e8e00e808517950e5e1cb801d002e4a041574397803a06941cb839d8786374a1cbc01d010a0e5c64f801d002e3b845e5831910250e5e00e90c91a71021600387b901090b7e6fb80ff1d5502161978085034a062416f894f003a2a4216fc1a5010a0e5c0c482df07720e741d1831b015a102c00e8c9f1a5a32fc20e85fd0cb10e8e00e85ed02ca281c0a9439d88b609d45b942df834a02141cb8189063602b42058275003a001c00b845b129e185c20c80230e060cac3da8e610b0a0b7a1b8c1b106e10e5e1978085034a06440ee85ed02ca116c00e8a0706521c0c28086e10d521c8a042c32f0109095635f80530cf60b840e3c227297a1bc2042c085034a07740e3817303ce55ec00e82750816005c20b8ee104aa32fa19fc27504ee09ec790926f1c5d071e04281c7072e06941dc833e872f071c04281dd04ea36841a1c36f04b20fc20e3c1dd010a008c13a81c7218e0cfa16fc2df0eae51747fb433f803a2a44177c40b003a005c7708c9f197e10740d4854d0b8a26a216fc0cb0c0a4d120e3c0230362114c20c825907e902161978085038e0ee40d241c7810a42640c4c01d1a7102160d28189038e0f0c00e8c9f05be079c0424139a87e2fa49214085800e00743a0841518d20ce41b58f471a5a021409c42df803a32fa09cc5b30271071e0c481a5003a327c1e1801d0e82001c00b8ee118d232fc5488425067206a418c846f10ce21a44288859112e20048a3839d228a0f4c8ce857905be0b842e88d150a1e14846914189834a062400e957b038d06260c8801d193e00740ee84530f2a3f6c3d8920d01a21ba4380877f067e4fcc50f8c4304a62a4469184250632142c1778d15106e1f44ae88188867f20bc1f883fb04a6310c5488425063220d423741dd803a071e00b89e0834b007400387bd15ed04262fe85ff1a2102e68f6849b12c9007600387b9003901661168bdc803b150408481a5000e007405c860f067e16742a28529288e2a345368761209205b440788b1094a01620d2c5410212297400e81a30a5214d45468a890712016629d8a84803b0164084833f0bfa001c2ce801d0a82291c294853502e607a4546914f151214ec2ef84d7150a52440ee80d123e2)) (q (ReplayFast.packedGroup 6 0xb6c75342b5a1360c720fdd38f2152083a0a4cfb308163ec204ac3f709c6256427b81491ee23fcc7fa8fef0cae02547f884c3074502560a4895907ee13cc27d8ff509c63dc47f986b9056a025475584f71fde11cc32b802b03f60afc7d3867b271e3b64411835510ee22ec24587250e76154c8868ff6857f05244ac8475079e25641fb84f309f605246d48da709c63dc47f98ff50d720ad413a83a90d0a025415f84f71fde025c50691ff1de20cbc40e887d10863fdc330849b07350ea617b83eb27810e6e3d885351a990cbea61956306aa0d747fb8fe307524db215fc4791bf9025613a8ff30d72369c6d483cf12b2025c08a82bf1f4e12ac83693c10be20fac04a81b1280d0ad632b937b127905261fb895909f613cc27b84e302920ad40c8832f08020e6c7c58f89070e3a821cdc28f08aa40a41c39024856b256427d84f309ee138c13a80c3056a40ac7c79027098625220a4c3f712b213ec27984f709c610840c88401065e05247c68f890d72195411f8f5f0e3a208c46a86d6829306444ac84f709c600ac1478455204a0144081865d047e3edc38e8ed9104620a41aa88770fb6122c03a8553030205240af8f08865f06442008d89079e256404b8115073636047c682bf0d723d7c255832f0a0613d21cdc191080236241e78959012e00ac1478db71b7236d4812865d057e3edc38e832f1046140c43b8487097a130427a871d104e218c16a80d10322256404b82fd09563fe435b84d90dd611ac13891f1079a226c223844502da0e6c45842bf857e4dfc24781b1120110861fb895909f613cc27b84e3079e025c13a80c3056a40b47c78657127a205c40f8819104223cc41d86250db61adc210823f1f7110866df8dc100a6089c24982c720420fac13942b584ea0f3c4ac80970842360c6c08f8d1f121ae432a86db11d623cc41088410e3a0ad44a98f5f1d4212fc7c3442184ea0f3c4ac809700560fb440b881f10322084479883b0e3a0ad44a98421218236dc6dd8fb7203e12fe24782f907d6094e0ec8252870f130c1c343f787ee1c8a247c2f928fd0fde1fb895888230d04208848e880340b41478f8e87ef0fdc200848f08bd12ae33d82c705fa4e7c4128ff88937081c3cc9536891f123c0c8828f09350cbe0c883cf095640b438e82d5065e20ac35b88d304de1bd417e87a31ff112ae1478f8f0d720cba200c05306820f3c13a84111ee23fd401583ed102e20849c793891d560ba47f684011e79104613a84bf0956131475d8f8f05a61044015908f07d9131638e88231042206441c893d056a3a8225fd02d1f1a1c7401590a907d912ae13a84ab1f123e3c32a86b90e3a208c46a86d8895709d41e7802b07da205c40c882110761c74249902108023d4a249c46b05a20c72224c4491ebd0fde1fb849309373294065449387ee117c0c8828f091f032c0918f5088eb048c79e445fa85a3cf222aceab051e3ae2224cfa7051e3eda210ceb51d763ae432e93aa8823040c18f440b841e423c4a9440185fa045404b81d721550fde13a823f1ebe3edc83a8fb885e309d40818ff320ea3fd2150c2f10d9a0a82070c0e117c50a86150928a87eb0b2411343b78d161b3428a89390382432438843a397c653749c8439d90f22f8a0cdc19b03f10e5e32986791236237c47088211032089c0009034871f00dc0019034870f00b43288ab325d24e421bfc11526650cbe38e94bd08a90ad608182b4817700cc14a84e5071e41ec05d40b58cd24882046c08d01fe02d2196c45b0e06244218ac05b00764c04292920e85df2c8c51780db1699069e0b981a6857b1b3caa340d7857a4eb406b80dd14f10af65218bab01b62e02134c261146a0374514426181ae03645944257947a02c45b04253857a4f6c2e1890083bb1934af341c5800e17fc66c409f968a1b3404f93de836b001c52180af175106967a8867d1e4102560628097012a0fd20c4c73319b904c671c835f1cd902b600380ad016629da08ec54b026102a606b86f6810b29fc25d8cd080cb1ccc67140218e66338200ed53b1c5d005e6f08bf71d8d001e0108fd7065e0084003801d010a06040e181f30322005c0548c9f03ba01948649447082e399c62140a9800e0074010819103464124409880d0636200454894ad0a723452003c32f003a2f2c0428181003a005c054800714d617bc86382ae800f008405481910816001c3de80850302007400b81dd034a116c3de8397082e327c2ba841d03f23d2a054c189004202140038181003a005c0c8840b015206d40c887bd055e3b84032811d062a0e8a0dac7bd079a0192054c1b50042064420580070f7a02142d58181003a005c77082ef197e327c18a8a91035202a420f876102d62c5c29685c90b8a1734ae587c11a460fdca2a8867027a02cc4578d15094a433c68141b5804206442058007010a060400e8017079a1ef41578ee1193e2a8c2298315084a14420c4c32f031106b63b0816b073906960e28bca8313001c3dc80850302007400b8d391796050e0118aa88153107c2a64021865e0084054944703b902a601083b7015104fe0be84590ee64ed2054c085015206d401080070b56007400b818900463b848638c69083e52c45e540a98042007400b8065a38a0aba010c0070f7a01940d4840104ea02142d58181003a005c1578f03193e28145048a070ec2) (ReplayFast.packedGroup 6 0x14ec2a080991fe608641d884b70fe245347f784851cc20a24272848f16b62c9c51980db1d55121629d85350fe23fbc37e852902ca44cc38185411b4e36a40219361018e1454049903920fe1874592849b16390ec637e8703079e256405d80972192031c004803b046a0942136c099011a143429d8535004e1504294826d07621fc47f78ff11fe612cc73084e516ae130c24244b380864d8406380930ef23fcc3268237098909b65aa81d9928e2db20c6ca7f15261ee454b408d804e063428880991fe6111428580270df22cbc2838ff10c9a1de41e483c50a1e008c4b095b5046e09147d38df70cf21a5447081d90fbe3984144802904da24e413a808d1d5507666d38da9008612f458e84b30126076428cc571018d144604c84450a16009c05d95b50792143e0f98f3c8a0f1ac428545038cf21a52274d5031a0513167558fa7163a0154af342df85be398225bc6650cde3fc47fb877b16d912ce25e811516390ece1ae8ef087630f3c4ac806f012e4b94128430992b20bbe09082508433080c10383ce81770f3c366891481330264013854101760636381844481770264184852d0a72150429f86b1004e111459786f9013e1fc41e28961046e02ec1448115059902ee122802307921ac407e84bd031a07cc6f08f4f1ea238bc7a684c30175063625e824504061bf43b386f90c2a56d49a5827312720864009801b025a0aec25b955303aa153c39a87850b29027e3b38615079e256448a80a102460484ae2879504a20ecc6ba83eb180616c4303409986121ac4013818d013e1c1438186ff0df605942228535046e091404c82890602146a04cc5b50c22080c02180cb018e566c13a821901260264262861f074605ea04fc18d004e0bbc29a8529046e091404f86f9165e0ec414484930a35027e1848027031a0bbc1e28237079214ec29a87f10a5216d43088b2f07620a2436680a10e2218b431c86870d1213a48bc951f0b2a4f7483f852902ca184410181ef0c3e027c997826523cd0ec602184bd018e024c16642ef831a0c243588027088a1d9c1e4870103f20f144b08237048a2cbc1d8828905de123c9a582c109650ec611b80230e02059430a8203008612f4166924d0126456caa68219018e56d40ec9553299e547c2b8418d86121ac401383cf12b2063438182fb088a094429a853b079256ea0c6c3cf12b2025c01386cd06121ac448a935b05de14d42da83bf0a52063406384e90e22002401d95c502c20942177c4450ece0f2438095b5091e07bc74b822f05de0c6451d43098a16143c013851116aa11ac184828905fe0bec1808e711d66407c7d8824702020a5428143098a82010c01386ff0e061c1410185070636064410a8219054a2ccc11b82450a7614d40638013012612dc18483a30a9e184431085150e5e0ec4abb83ca8a23142c2a085190512009c28887010df2143c24982450a370b0451d45198a161504013850f097a010c597850b046e0b340498535018d1456308861f0a6a4ca2288c50b16aa144418c85410a0d144659687b91661143e2858959079e025c01386cd0a1a14d42a08529018e002401d82510d160bec037823521922452286c715004d142e5aa8b6d0f7a2daa283ca39147a1ee45174503a1064072274c6390d0e0f1433f44dfa19224e2259c27502f73d3c79690831d2d01f636683010f4e137c388817b00fa185c34384b30095111e223847f1aad137626e902289bf0c048ad44dd9d6a420c7d944db92b2150c99882450582061e53f81871521132606b8e96898b44d432487870a9e568a260c6172ba912fe4f78a0a897b0a949ad4095812a3e2a1cdc39b14fd12ae4d188d889371c040b286fd0df2185415d914d2266153c603449382ca080c6d592e1091f03dc9068938859b0b3475482c91d4d0b361668b1289173a84758835d1d190e8e1d18e96890f3d7c7508f8b181a3e42037c6cd0d1601ba242c2451bed11e62428cd8845f2c041308a28838f19ec0e340e58f2a1e4c89980e5045e08b422e4077805201da23ace7905aa3922239c69124e9115604d848e834f07a40d34447aa063332222cb5508432dac3dd8b6e857f0afc7dc82d31d7510066e58e0709ca380a160c4011b9604046e8428985820a22205d5ab1b95100608181051c310fde6f8827d1c0d009e01382470e450fb60eb81f6875337c47048ded05920c7441e88390f8a20b46fc43a3820637821cdca930f7a2a42048cdf11c0e02446e8428f97fa0b3c1668eba84a73f5470290290cc63ada04ac28f2051009e04a80271bee094c13a895912aa0f3a129c959012a009c6fb803b1fe63fd435c8f71079e025c09080c70cae138c27b86db17de3fba120c9531f61009e04a8027049e3822013c959012a0f3c0138275048225546f3424184ea25641e7828f12aa381a01cc65d0072121ca6e891a804f256401384fb09e613dc2718095079e025c0c880c30736360c6c08f8d1bce3e2435c86550db623ac47988211082254c7c383eb04a63a849c78f5f04821c8a129c2fd04a648da1cdc027012a138c4ac84f70736093e12787228737381c7018bef2181009e04a83cf12b2025c0138e09007604840634027812a2564013812302423782013c095079e256404b839b04ea031c013803b008a379c70383ed0d72195c9cc439b8322506401d832f9bce0a3c70342bf85aa))) (q (q (ReplayFast.packedGroup 6 0xc042498543021e01f42678400817b256473080bd079207e479e40bd9bee00a47f88ff30c9a009c00380bd097231340578cd8817b009c00393570fe2043c057861a8123001c0c88dab015a38647308e751b960b041698c6e811b00e40028045848e2562008c053038d001601c8027000e001407e853f002209d40618045054a1fc4046837f02420b3430d825303ba420c6e8408d848e01160028039061200140088039018202f413a81210e2a011203cc29b1bcd01160228411022501167b885ef1bed00460028011008601140908539022a4d840d2404580220014022853926c101160088043000a011429c80cc808b1ac401c8093059a3b84048830c8023001401c8309000a00e41e78995012e086435885391636004403c8191008a104422f40118bbe4d6a002c0390022005c0628275054a09140218027000e001404680931332031c271824b044e0b1c16882c90bf9089e029831d107a20ec3e288d51be6089c312902884973fcc7e08ff11fde193435d839c811b010c00282cd03ba3fcc7558fc11fe2023432688e90d76422a0eec5f304a502367f9808d0cf23fc2062c011002e010c062924d012e09140d2c039059a064439181a500a602443bc83c503ba0884129864b2bcd06961fb8df6802f00e43918027000e0f3c128809700da4b943ea819b0a6213dc27d8521034a0abc1e483bf078a2fdc9ec834d1e9a35542aa8016834b009c003870301761f642644011848e0042048c2af0e063b82002cdf71c0e37c4164831d107a20e441d87c5105a235404893b301260014063822709c61892008c01101c31c5401c824e802300e41e786b10d52086400880e1060224e478182af0a021c0422980f681c3004401c86b10d5208640708f03055e3b84280835b126103861e786b10d52086417e8f0307ae0aba008c715007200440d280e1013207d435886a9043211ec12582af1dc2140415f893b08360bc430e424b8d620cb4157421b9fc60ecc7b841a58072004413a81139c0e379c32b871506823824701821b041d0386358839a80230f3c04b86b10d52086406580c500220e6c15785010a42038417e84f481c302640fa8da1065a4f0204cc3a31e7901161978df6807300e47db833103220114121848e808b0cc41958335049a00e47da8d911b1e032c04c86d1054241bc9e08045007614c427d85151f6637b41f584c305da13a204cc331032200e47db8243013100e619a832b066200e40708113034a36ac1798514834b090c75c8e7706620644195824b1c0e03fc17487190909044e19880e10072044c1218dab0322271412581a4822700e41268243022509b617595e682270cc40c8832b1b2a1c642ad80550b3a271424286b9038e579c3ce85c481c300e412182c280730cc40c8832b049a032c27180e127821b44150809720de4a44022803b09f6148427a85150072044c70340398b9212cc1d8826d00723ada136c2e705d640846e083ea82270a0c7028dd105d6193402a859e81c30cc40c8824d04da044c070426d8e320cc40c8832b049a090c13645c58ef24eba179c5c505e63d422a6c02b277624f2174ca59000e28a214dc20f1c050a0e14182a11c11069614d805305d206942a6429b9bce0a6c6e5462180ba418a166c2cd163902567c5809526f917f61668f350bfa3f420eecff31f4e37dc7f8805303b9187679e8eab06b63fb230dcff31bee3fc47f786038c9a130c0168c4c8bfb4cc460445f3a10a37ca2f2cfa71f6e11242f28f5e8823256429c84108bdf3fcc32b8ff50a7204540668eab04ea4b4c9c742e98d721e8c17481c68bcb00ac8e945df8e060aba03bc05300ed176e2ee92168bb3015c56345d7800e321a087ccdb19aa1edc66b40e18196138c087924d05060114070400f801e031a2b1c6470c86267a176cfb90ac63ec41768ea68a57014caf3452380c61e9a28ac50d0a663b821d8cd8f1b0236c46d98039898600e2136c5150a4614ac1d880550b3a167a070c5230a5609b42ce8679098603822e5cd050f7a340a2e4d0271f660bac75a45c5a05a3edc174901e8b8742dc750426d84da40922e0ce191d4e3adc2b28ea08ae715cc796459f9dc21de4af3459d8c9a194c7c645238a4640a2141cde71c0e0a0c6f845899cf239241708e528afb3e3c75082ed1f0d15de73c8e390ada372a2b9ce2f0aca3c822b8c57120560ba480e45718ae20ba47c785651cf115c67c385651ce115b633a85108acb19e4329869525fa4dd22b1d05914410af6a8382bd2475156e75c8e1905363a822a6cf87203e14f614d8e70890b1214259829b205a0bac75c41a585e60692299d5070f1d14ae04c8fb68a473e2c1418fd48a3726d45c245159d723a841418ea88a23194c9e283c08a1b30a462187bb188d13162a5869685bb14342628fb905ba3f62286cfd120420b847d845078a4a5552262c2e905c63e8225ec51d125a150a25bc47f069912d625a854289673e3c1758ea0891f392414d8f5e890b39e41758e1885870b0c6a243b187623ee47d082e51d4d0ec61d8863b05c23aea1d8cfd905d63aa2136cf8905063f4a04ccf5f05063e82046c04326c2032c0638fc104ea024c35d900d1d55009e04680991fe6009c2868ff10a8214ec29a826d090a0ec43f884b3048a3fbc7308df709ca130c5ab4485804e09b438186f9011a143429481650a6a) (ReplayFast.packedGroup 6 0x11d41cb40958d22133425a408d812e4542008cd811b4e0a346a7400f801e091400883c51c86025413a8005001e00440db807d078a4acc1e483bf0192069406280fd023e1114003808d1e79069618582dd0a190326166830d0a190256002800f002201f41e292b307920efc0c88e43012a1434186830b018a047c073850f067e3cd2062c3ed017b111400ec01d0225023605e8325075220f43e2808d1f723f6481582c91be5027e7128e730aaa39ea046d37917c1004603e8005001e19ac10182af0f3a069406289950192046c29c8011042a1b748a6808c8023071c04f81910dce025413d86b71f423f640088df0838f39e47248e5304aa372a064c0c5022a069204fc09f1f4d03160d282af000a003c335820301923c0c1cd85010e3603140c8850b06b65442062c66b04061b8c36e914d018a1eb428991330962150a070c0e11bed032602182b7012613f406441a580fa06920dbc71b0009025604a858904f6071a05ece61017a3922007c07d0e1a003c0db86b105dd07460908640838f3e8416a8fd8836f003c03e870d022a0696166830d1dc103168a68472813f3f047fa82551bed003e062807d0e1a001400786b124760f2412884fd0076069404f8507241d027e2f58767029a185400282cd08f6027c0db85b922c506de044854300c214720d2c03b061a23bc02f8093025750cc907400f80fa0014007812b0dc63b841cd8317012904ae007807d0e1a001477082cd266e04aa007c07d0e1a001427e807d018a1c341869337000a3c0c0d286e10dba024c128800f00ef453403b41a58126032401d812b8e360942062c0c500fa1c3428682af059a1ac412883c90629031603e870d061a024c00282af0d62094427e92e481770f14721409f8ece161c2c893690d22158c89940959f4e3f041708ff480fb1c7c00240098222002203ac2cf063a20f441c881b105a0e3a01cc003006d00ae10d82db091500a629982f71f09007600e8f3c804f0a3c50e400980c6075ca144005800a08dc03e80290e0600140e384ab04ea00e406283b7001214e429f80fd0df21c043458027000e256405d812302421f648648235009e027c4ac802b2442553c325812b034a0c9441e881b26fa025403a8f90834b3fcc7b8850f03021532095ce051c1601d63bd8cec805701bc192883d10361f5c03c812b030201d4016802b1f1104ae1e583551ea2530c790406f9ee237dc7f780e12771002603e80290e061c0401c80050d16009c0038009076e04ac88b87d9041a08d2004c07d00521c040b28703007200143458027000e08141e782890472010c4d9812b222e08d400980091efe1b9410a853109e613ec8998501093616040e8809907360f2408940298072001403e80290a5a01bc0d24029836e00e403e8027000a071c1db82af047a00a20e3c039034a00120dbc03900fa001417d81a5846e0f3a095c1f5099103867f784c31fe1031638a807d800a00e411f8722808b137c0e0403984760012004c0092bd5005e3ea8722800b01143bc80051f6e00e47d38027000e005c14489591c920a540708fb500fa4ea41928ea7020a37b479687d506b609047dc407d8c9a031200bc07d002e03863588044818b20f441d88e311aa1a6434a84b902561892022c039008a03141228958818b011406280178242091400b40c581c201160028fb700723e9c01380071bda01141288fb500fa39240828295064a20f483c95171f660e6c29c853f0fe101f601c804504a2010c0028fb71f6a19346f68fa700fa3e8413e86bb0cc63a9c04981151332031c7d984e3073901f69b0853900f9011601c80c5008904ae27184e50fe23eca062c0051bda00e47d38027000e091c7af85e50892040c7538f2d06b61c541a081491f71030616082de811b008c3d6407d812e0a949484077a8061eb2029c0af29f100a61e483bf078a07e404c8112800b00e401380050512256403e853f00521de435887230a721fc412280fd000e186c06080c5023e36ac13a8325107a238c83c87d700a601dc981808d204619e43268694811b545c7a740539c0a380c33c86510d2900a601c800512b2091403e853f01fa00e4002895904160a240138007011a1c8c29c852d0d9a1fc430d80c1018a36ac180893904ea0854192883d0f8a41e43eb812b00a600a403a818107960e5486482290ce61c42095c0071c0e100470188db19ae213c62940c58182001c06284dd064a00cc41e883b0fae1f7c0958077098640a4a988eb6825738140db8dd0818b102c14a80b320523ae481282d30255030673a8e771b96180c73940bd88ea0c8c6e5871d1cf101f601c800512b2091403e4091800e29ec5118a8f028e263a03ec039000a0a2404687230d9a2564013800700fa14c4290809107920efc1e281f902263cf41d1830109262b8c27480731bc1024629082890e461b344ac80bd0736024416040bd8a420a2439186cd12b237dc730839b01fe3aac048c30109260aba03ec08d0072001414487230d9a25640138091042a02f406083c9077e031429285b902260b04180849300f9044e0038a7b14c2288c1938a68821f41f494c40c5a6ae136a060c039000a023405e895905121c8c36680c1018a14941cd82c1020a0c04249807d1c5e16ec0fc40c580724d5c15740c1804e0a24391809104ea1b344ac80071b9638140db8dd12662)) (q (ReplayFast.packedGroup 6 0x9d423c803f005a517a01fc4e90ef2031425b802d898a074c05e402b800a003c00e80110d6208dc1df81c100c608d4346868f0c6e18b43bc80fd0a7214fc08a811f0a5a1b9c386827501060e7c04d850d08f203ec015945f098a076c22280071e9e3cf42bb8325107a206c1a38f8f05b23e1a015c4e901fa031423f802d088a20f4003832501c10046007823d001e0074181830705f20814002802b047e08dc1578f030f660f5c2c2858f0cd2199c37084d503224d74008803f0b961dec6674033855e3c0c280402b8056003c116801d06060c1c17c8005047e08dc1e4870d09fa032c7c2800509fa11e425f801d01261de40078063040a09d4269909d00260d3425080c508fe13a42dc852525ee1e1c079873703f2077c22281a1000e02449b58ae28057003c00e82f9046e00a608a870c803b003c11e801c804f18b4015401d801e08ec028800500aa4a7c00e80271dc201440028055253e0074013847b0052003c10280330c2a1d9c91d8f852a3205342f586c30f221a9427e83bf14ba117404c81d508ca160c2dc80b5097900ce028800500aa4a7c00e803280ab00a4060839b003a02ec014807880a301f40078055055e0cb411e8029073607d404c401180a24d74261801080f303040c34055801e08f402a406f896e13a202ac1b7001e08b400e806f000a081401484fd00f20154460809880f311eca7e90af0bd619a404684bc80df00a400e80c100de3e140c3406f818200140078205045a007423d82f70e1a19ac85780558052061a028c1211bed00ce013850c805718dc3734029801e08ec00780050a7214fc0158029024602d401986c7253e42ec37392810cce0abc23c84e91e9a0f141e484b70b6244c42b5403f9fee35047c84033832208dc5ed40298056064400e800f0a7e14e411b80fd000a4afc36380290cd21b9a014c005001e08dc0c892bf0d8e08fc9ac823d007e014401986e70cce0a2c3bd80c911c21f7c43b8029055e0154045806f089637dc1468de680df00cc03780070b9611fc05b406fab1e3362014c19100520772028ce611c32372c1c38e78807f066c739402b803a003c11f853f0a7208f411b80fd000a09d401582ad016a009c037803e8057001436e86e1003a003c29f8539046e2654102870d00a2127487d945f0016003401582af0a024534a8c82f704e500ae00782370e1a001436e823f040a0f141e483bf09a6004c84e8351045a09cca83850d088a001c5718c59005605147854051801e08f409680050dba1b8413a801d047e14fc11b899501fa081402882af0c2a14048a6814d0f5a44cc072868f03ce07542ca850b0b7e001c2a98079005a20f41928ff51cc23fc47b88df709864dda028c01d078a390c00e800f047a2654096853f0a7203f423c80510293001c21040c5a04e3e24811856d1c05014600284e9001e081426982370e1a09d411e823f00f20314223847f0026014484e93970d1e185c0ea84c480a301e40168051107a15f419280e110fd04866f882771bcd00467c480111fdd032632886990d2a130c33a8e08818b1b8c3708205045a0bdc84e933d055e11e42698013088d01e67398f89204602547f7406f907a20e440d882d00de083c8138eb5216e3f4a037cf8f0b863d92028c02d107a00fe18f8eab1bee0144037402d903641e403c803f07823e24016844a812b00c48f0408d8b06163c9b44081846e003a03bc3c903e500fe7c5820f204500763898004801f0014389800e802716c43a28786802309dc7e9400f801e001400982a70cd601f400886c701060154373800b012e506c29c83c5007e0e6a009c011001e0014009809b01061b8402a4013800a003c008807d0d8e081c23d807704a2004c29c853f0242049c04080fd24ca007413a80c4803b0644373801d26b1004e03e8005001e081c363801108f601dc12880130dc21b8c8a687ad012a44ca009c2070d8e11ec03b819100aa025c9ac8013003b199c00e877b0515004e03b82510dce453429887ad00260f0c01140778cbe01da041c0831e060af417e8f8481071b1c103914d267a5464839405583164a04277403f848a030200ed3590c96199c14581a5003a3e9c7fa8eab00aa09b200ec28d090d0046002800f0d8e004433582a716f201f4007800500220a9c33586c70dce0abc27e83c9048a0abc1e283bf088a07e400e4011836e0014007803f0dbe1b8c0c8807d0a7214c429084fd09e213e46a4801104a205943638207055e44d41e48013031613bc1f58311270206c48a0849f0b221a42009c013252500fe0db800500fa09440468275010603f429f8127023600fc062c17b1f4e3dc47fa8eab03f63fba041c005011a1b8400782ad04ea01f40db825100da1b1c10382af0ef20efc1e48479097e134c04a86490a9e03240fb80c503a2071c08085c101360fb4041852501de00fc28685711f7205247af408384a2150cac580830b7213020e3c1c70bee2a42062ce611c9238e473a8475018a194c28684b90fba150c07785c081931de406441d19f4e3dc42b28ff0811b01f40db8251000a003c36381910dce199c04681d102364d6414581a503bb11e4059844483373fbc1468f88811b003c03e81b704a2066c04641c794fe28945c6816b21a62a42046c08d032238bc0568444834b39847248c0d1c3103262b98f4e818b39847248e391cea) (q (ReplayFast.packedGroup 6 0x6320aec091000e04e629a8cd88123150409c8091001e1054864815d032628e4515896107ba289c5168a2f084e16d4491892723121cdc0248a8f11f20f2450d41938272064c29a800f012210540ae802307f614a4940819b033a09a40b681a5087a492407c88672a2a2d4c0d08b4c834b2cb459481a18ece507a0cec00f0a52024420a92810326057401183fb16062c3c5848b0124760c6421280db0dd25194971419b96962c1c5ad8b27063243720c9c00f012210540c3d0c9167d0576ada8b6c8273024420a8a3b001e432429a83fb0a524a045af8139162209840ae8b3b169a2c8c3b0816d087a14ec5a485a7094a175492e415d964203148ee886708de0c645974139801e43243bc8091126607a41e540e1887a175204dc47f0b36129409c40918a820244294809b02ba14ec0c38b4716c62cbc5ac8b5503560e2204dc00f0a52059404881c30e06038404d956b0e423ab2070c0910a76003ca23852901c22d520aec00f0f2a057404d871524750576048800f0a524a0413490c90a760574070cb6d16c628ec5ac80e1167d05765a98a2f16762d240798b4c8123057458885410786003c499809082bb064c0f58b108217036c8f987f30ff2214444b87e900524b8c16a810a827f003c2948165027e431c90e9117288e081434580630a461e449808215066205720c9c193162207a4048c00f030e0fec5aa896f12d614a429d819b0122054c5b3419b953a2d5451d85290a7603140488b59065a01cc06888b88327103c00783430179063604d90e307060dbc897418997f22232045d5c700c9021645485d3278501e60038c550e662e2a00ec189151d003e00783c9031a150400e853507f614ec0c980850a6a064c20c8275000e0fec294807914fe001c57180af00e6001c96e8c5880f3022c003807915b2314466480af028a06e49088803100a1cdc425889306da21fcadb408b800e315c56f8a8f199601cc4ab4085811602120c9c00719b106361e2800e810b001c042401d8a820072008c59b0021007600e800f03170f2454e41238b521f4ca55401d9476003c00e83c5082900765aa8b6f030e0074588853b0a522d649478b62803b061c007818b08322cdc00e860116ce262c29d8b58803b2cdc0d8896b12de060429a861107f614ec2948b5916c6262c2d4807309ae12945b3854b091a122409187450e9600740c6819303360c644c88b2e8337417c2378b3f10ce45ac44b91d0832725ac20d846b085a1e8c5978ac906522ccca36418d8a96129426b80730a52060429a861107f61b5415886dd0e2606340c9847d0d5a04f422b818309c21fcc89b85f1112e21ac1f1850908de04046e64193894a135c039884710d6226c448846f0a120404275418d88d61e8c6fd418b87f6103c1dd853b03222cfc5ac831b02d610a45bd41878a6a2d7a045c553000e051c2ec4089911a227a007c00f0a820632007c53507f6022c007808d16a6335c044907f03d22ec4399852919c102266778b5319ae339c0c38bb10e66068c670919d112a200c64288a70a4a02241dc93fe830f2d4c0d380d10a7614a46678ce108fe4fac82e95b6801f02340078cf082f7064ca664065815e1ffc44681b928de56da029cd1118a625145d4400f811a022c29a83fb001e41fc0f48b5519b22ecc2948064801f023429a83fb00a614ec046808b0a6a0fec5aa8cd9001e2ecc0d1889500c30ee4643400f8a6a069c007852901a201b4030405396aa3364674805318b1053629280c482474f94859847d027a2224a55409399ae2d4c5708147097614ec667408b811a2b8c046853507f6022c5aa8cd918b202bc04992dc824314a4062408b811a14d466c83fb011604560ce800881172d54057808b012701cc29d809281e712942d3860f02da1d8496591f681c3169c06c90cc81971f045b240c996da001c67640c596c6001c67140bd9766001c58840b78f822d9a04dc3832ad100b64ba802c8127334468487b91a0902460038b4716b22a7451d8b63165e01cc20f831901b62732046c00703b1022666b8ccf13ce339a030cce919a2338c45c8cd880bb16b4835808900ba01846f5408b95c62d540a391a481072eb40038b0a8103290c0038a2680fb2e9c0038b0480f329d40038a3080eb10ec21c8b8080df3c9c7a483691e3d015629b8a7e805b00b49ce8c8880a32ecc2208c86805b25c40164045a5e60782015c16b005500b621a8b928057051c9a6914880531d848e0401d87ce3632008c5fb1569003e1c0896480131f045a7400580fa00ac008800f003a018c1028005010200a4016870d28524c041578f030e021494290921d016a08d43168637267a1b9c00482750a16001c7908f351e7a3d4c7a6865d00e900fe00680411ac100a6040802b003a003c0028029005b30e437082af008a020a015c00f047a1ac43bc8011001e00740318005046e0f141e483bf038208d431686370c7219cc347868d005600b494f942909fa4c0430b86e70a4a09d405a80c500a200fc26281db1f0a143427491e51bdd00fe3588779018a0f143ac9491007e541c4e080551bc247940378ff10a223dc2037c3192542302a02ac05523ca334202ace051bce37dc6f88e090ca201d2028c61707da074c7c284c5007f01bc23c402d801e00740e08063046a1a34347862d000a1c34041852308aa30e41cf85210a4a) (ReplayFast.packedGroup 6 0x2314869885100da1acc015802880c3045400385f90bae06d40b5806103721d3c48e81b7254629fa030c1b5022a051c0308737131d01860da8147000e17e448e81b714fe01cc8d688ec809b069408a8995066615d403283c50a7214b40da8619000e33640de87c1009a14fc09f404d932a002400383cd08a620bcab0920d0fb224cc13280a7068a164c0718111022e1404030916d043e125c026413f8c32001c88788c5112e21447708009000a066c6bd81b70bae140420d80c9005204fc671406582fa43243b9819b00c906f630c85390aea0ccc4ca8009000a154c3038d9b033635ec74190d90bad06e60038ce8836f001c66841a5801204546d081a4822b186408a41b5800e2b8a0d2c00717e2002430c8005033b001c2028ca883370024317821f0dc24f6a0aec58b02b9064e00483ca80271d94009418d80120e4a0c2c009083105ee0048414816b13fc05a416f801228420a9c41302a505962a8855882bb15fc35141438b1a1b220a0c0ef02ca48fa09fd3eb05d655fa08eccf1000e2dba004c009001e04561e282ae81db003c15740e19906001c59e40df801e111203ac42300e9032e5d78007161900261e2808b001102de77c8ffd0aaa400a055c5992749029e104820707e226fa030c90b004a037c0fc90d080130f14676877901160024041402b84460fca004c7bd16aa002405380bd0056018461485a317d500ae0048779185200ac0c8840f1952029c05e8b550bf223ec57140a787861de45aa802b0322103c65481a90bf2003c1fd8ae3014e29fc0fc95db190e05ac951847119a202dc0768cd9233a416caab40a78ef200ac0c8852d066603140538c872bb6047c88b40a78ef22b8c5aa802b0322103c65481a90bf20fec0b58471016e02ac09e80a68157447c4d740a7a21e1de40158191042a05ac0048c29081e32a4218876113b227742d188c5119221444439137074a0e848f98223066e01b412886930d521acca018383299e33443d684a50b0a514a004c00f001202460488cea80131ef42d18779001200ac0c880bd081e2d546548093288e321a049c16d086624fa004c00f0012001c5b587bd00130024041c00f19d500263bc802b17e2368c22d83fb0c12168c5aa8ca90bf206a400485ed07aa031453f912d118a231c46488010d3606f40df919d027a029466c809319d20ee464380830aae11f48bd86e30bb5020e5aa81410a8a155439c873d16aa02ac0538887112e06a44eb89db058e0fec3b080cb0ba212a4253850901fe131c04140cb90b2219426c816f106209741ed83d90732531445840938b660e0c2b440098ef200ac5f88da319522d540d489d913ba003c1fd8ae3274e321c0b5847102a60022048c00716d500ae015808b800e014a041c53119a100ae0158b55001e33ac5d98275082e168c94090c9185201e65f58c8680cb1164a598e8280a7003c285402b84ea0d0c20b40218b5e124200ec5dd1c79003e048800f0126008c0158529000e14d430883fb17e2020c2db85410196014c0ae80790116007483f86010a7605ec08e806507920082045c0790a8214a4003808b004225841a9841b01ae068c8c790d70af5022e00383c91761014e04980830196003c2a085b70122001c0158bf1004614a429a861107f6014c08a8079003a41fc300853b02f6047403284150a52001c864928101ae022c53c8a7514d229642d384a527d605b43b080e08117068c0038733233a31fc61394150ffd019629d80230a52001c5d581b5010201f4032808b112e1ba49f594430f5a035c5c9876d25020ca41a78b9f067237240818e5e822b008c294800719a629dc5d480d9034614ec6638e3d01e61dcc63e40538126020c0658541012214d41fd855300a601e40a59183115a20244a281b50371014e00380528197003c63884148107024c0488007001e0fec0ae85ff022a04fc3d0814301962b7c0418c57030a25820a1c091027e04540ae8093001e14a400383fb028616d44b083530836105486494f10e6e0634552807915ba2b4455c81a302da0374abe81cc831b300405e4143800e2ec467d8ae0827f003c0498023218e0f2c00780932b6a105208ac091000e003c04980230ef204540048aa90f4104563bc815d0122024c00783fb028604540d1934300f1045600780910126001c3bc8143154a1de4007841521924252049c091000e024c4ec818c812703241fd8091012604540d285410122001c0158bf1081e14a429a8cd3194e29dc29d8cc70772169c79d8c7c822b070c00387a10f8233ec57140938786024400381150122001c571815d017a1504048800700562fc4207813f0122001c65481a9190e066c53f402b805642b203cc529000e01e42a08a60805709d420b802b0122057400783fb0126064c63881a503390086003802114f9064e048800712860634570409380560244003800f0a6a06040c98093019627440c640938302003c0158091000e14d41fd809319f60672049c17501250676048800712ee06345d84093ab6a024c53e402b84ea00ac20b401d803a020a015c02b033a057200ec007003906760078091000e0fec0ce81a58a52001c06287330343150453f419d817a31c4571402b84ea00ac20b419b82d61fda015c1810ef205740488007001e14d41fd8193001202cc86480070056321a0c9c60106f10636007852902ca))))) (q (q (q (ReplayFast.packedGroup 6 0x431400481fb001e05ec160803d023e0c3201ec0090e260aac862802101e205cc02f8197007a115c0954173801207ec38981e704ca05ec160871b023243140078251023f0abc1e4822d02be004c11740f183ce14fc87d80fd01e205ec1e68021058e0aac139800f023605e40f9811f02e505e618f883d1072206c416820f1e72233c719417384e643140ca812c82371c4c15590c5023608f418640f183f61c4c0f3826502f60b0401082c7023209cc00780f102e603f40938e2b0e260aac08c8f2526f23c6a0b9c1f51c5611e40a4844502ab02bc53f40f18e26079c155811904e6003c0aa853f21f603c20aac1f51bba3c9478d897f1c5503c60bd83cd0e361c4c155811904e6003c07e853f01de03c4416883902920c82078c8cf04b61afc72040ef9bc63da47b384c309d103ae3d682ae81cf16c42de815e8147028c7ca83611f01028e1b4835d201d027677f8edd06be3c42022c1b102f500860bd8021089e0aac86280450e260c3a022c00f01ce03bc2a1402183e216bc2a5817b0362113c30b82ab218a00240fd8045207e05cc0aa80eb0bba0fe404e83490696008204ec1e701e208ba010c1fb04764db4010404583ce09942d7854b02f606c42278617055609cc00481fb001e45cc53581790b22164c04e82250bba0fe49b682330042028c02242338b5e056c2af803d272508960d8861703f6089434f86ff262907c60bd81b1089e185c0fd800f0c0e09940f3809d044a18e4119409d8a4a113c270809d0a7e07c2119c1e7055643140fd8059045d03ae29281e704ca06c422786170556431400481fb207e05cc2dd80eb09c2089431c86ff17ba08cc86585e729e60fe2162cb4d01162c22160c21f24950afe0458b50857b003c5df808b19bd0aee744835d1d290ae66b28d5d06ba35ba15bcd671abe0d746b842a59ec23b541b08f5c81bf37546f2408b81160f340bd408b801e037c15287bd01be022c63c83bf1981037e0458007001e111400381868117022c00380de8117022c0048023000e48ec37482b702f62804ac38b2f018a38d45bb42b7800e003c5b5423384c207ec1558233045d08a60248228856743240bd42b180120ac462c411589ae139c36a81148563001c0048b36854b001c5a1419d833a0a92156c14905531114153c02919d50a965aa83ff168d09d615792d51dc1096612c956083a309d4853419183a206420dec27503790a8e96f819081c7038c0c8402784ea009a015c27500550a8613a94f682af09d40ab41e583ca064200cc0190321093e1278190853f2b0c0c8429b84ea21ca14ac27516350a4e13a89ea825304a40c8422f845e0642148c27522790a3e13a926c84b309d412c428d84ea54a2113c22703210a1e13a86d0850b09d495b428384ea4aaa13ec2751b5509ee13a906c84ef0adc0c84217842e0642110c275044109ce15c819084e30acc0c8426f854a0642136c2a9032109ae156819084c7098c0c84269853e064205fc0bf0321099e13a826a84cb1b740c842618652064212fc2750dcd033613a80cc84bb09d4138425584ea09ba0f3c6e10321061613a81848187030c0c841c7838e397c13c8e50838f0a441428fbe816f079c05b8291052639fc74385551c5106fe4fb81bf173a027c13d8eeb0aaa3f4a05bc0b7053a270a0dfc1bf038e270a0f3cb9d013e0a5478490250aaa40ba0e8c1e703a101160f3804481cb079c072425383ce42ba0f2c1e703c900660f380188093079c024415583ce0552127c1e709a5092e0f394ce8483079c89a414383ce050a11dc1e706e108e60f38500845f079c84e422983ce4622113c1e72a4d08960f391408447079c825421f83ce453210dc1e70f3108660f3890a842b079c324402583ce0092106c40716a9074e03a8c2b1769028e0f385950982074c051420b8cce5432103c5610c0d05068ec8140840b079cae181fb93b2001c4b541eb8046561a0f3c9dd000e25ba0f0c46d0009077e7b78f7d06c23b5a0bece9302fa3cfa0eec1dd16fe30942178c1e83bb07742158caa83bb4e345d241d982d64a32053c0a70e02146a053c1d9148e036c05341d98e0226d20eaccd5000e2d720e8c20704cd07360e68e15053a3a8a0e6c299052e386a0e3c2791c42155472a41bf85220a1477485551f8506f69b290bf050d06e630295ec836b08bc13080db161104fe0dc81b5147e10fc09f41b994de292421e8a5e836b110409f41a5811e0892079c0d901e5066e398837282fb0b9c795413f94aa110c52041118b5605a48f581452231029e3808bc280b749fc83289e6805304fc30c8007005203f40d281b10336029c2298fdb0f2a4324940920d13e24cac3b6870105761dfc0888351105e0fc43d3825900b60a7c15186a904a100a60be80290c3206940cd957b0735069609f80071951066e30c82af02fb0f24014413f8c320f340888060822b57245278b8882230f0c01440e39f320b12032c9351e6500a601480e30c3201940fc802921ee0182087c6bb1c1a097a071c5f9000e2b8c83e85a5000e316494c8c8680cb001c0148c5915c601942d285f9000e043c643406592f200a430c8061800e05ec0028d6b009b100c654402b8c7e0fba014c1a5009a18640fc81152bb624cc0308007001200142fc839b0bae35ec06481b50b4605ac65492a3036e43643e081531dc210c42988cd929b2) (ReplayFast.packedGroup 6 0x4c8401e80770002017c004806303f6079c0109321047208ca031c00100be002499083bf06f9017e0fd81e7004208e400780e503f6079c0108239001e0abc127800f007a07cc00481fb03ce008411c871b055e045c04a403d801e08ec01081e703f6003c11c8444807340147e582e11f5500be7d282d51fc10086000801f87ba05ea000c01f000200841558119005e00e430b86150bc2178c9cb83f927163612017c03d003e00040aa82ab023209cc0fd854f005e084469f8d47045e041434593791b1500e600f800902aa017c0f3803903f6003c1578239225e0eb41178063079500e602f800f00ce00e4157406783ce0024927806701d5017e01e801f000205541d3802105560464004800f00d2240c03a8783047a0f241df805f026a1a2caa8811f01dd04d60fd822f046a004c8e1411f8a1a13a41678f9b1f2e130c6f4405f803e079c13282ab03f600e40ee805e80d300240fd824f003e055411f8068822f03d40af4063831e0664865403d8e2600f201cc01f0d1605540f38265004207ec10f824b04a600e201ec1e704ca07ec01e821f2a3205ea01ed0c5023200840aa8001003e0aac7b18f7b1afe35f4004800f0a1a0abc17282e307920efc74e8f7300c6118c0ed823510ba432a00fc14f003e0ef400f869300020554155811904e64314007825102f6047c01e81f9022e45aa08fc3cd072a3c6c78e8f191c5619e416481a4803f1a4c0aa8119218a002400f80e78796065c128401f80120554349801f01ce047a00fc01f02aa079c1d38021001207ec00781350c2a08e4153845d07c60f84ac38207009217c4501930a826b000415883fb02aa04f439b836d109a1fec08c90c5001e09441e4806d0292060c571411f83f6093cac2404581ee078a000c17b00020114349815503ce099400481fb001e05e4157824f00d303d411840398c2a00243ab855d24a6007c09a8193046a063c47f40018012019c0aa83a71206011432981e704e64314007800100d2207c461811f057500060008155074e240c0228653055609cc004817303b219cc929868b0ef21a5446f88e1105a20649ba90351caa00e474041d983f608bc0ec874502aa00241184253801207ec117874504630f240af41d9801207ec117872b00ce003c156417380020024033815503ce07ec00781d90ef2493c3ab85530aba21fc07584b902e50766107881f11860004004806702aa011432981e703f6003c34a86990ce612e4117872b023e1d5c2ae80eb02e7126c15740eb801e03aa08fc3c9023d000600481550232011434990c504a2065c00083cb001e06bc0bd400182aa04640228693218a09440cb827305560e9c48180010ca6047a000c65311be23844108819041e4dd481a80691c963954000867907e9047e3bc800903f61a54339822f0e8a057a034c20f26ea398a022c14f0e360aac13990c505620114034835f1fbe4004742871320624de4082823d1c1d01a6022871b055609cc86290171cde3fa47e7865b0062023c81a8817105a00dc389901480cf07ec127811e808b007c0a7871b02aa0084155800903f60764022806900ce08c411787290b2a01d63c2855d0ead01160a781e700420aac004804503ba04d411a807524a61a2ca83413583f60eb411c407583f617a2022c2ab0042053c38d81d902aa01d40228173272d01d600f81e700420024927878507920efc9878173257901161558075008a0fe40bd4075855600840a7871b03b2055400f800f007a3d6403a83f9026a0abc3c283c9077e05fc98741d98c2e18542f085e3272e0fe49c58dc4829f0aac13990c50e36053c7328e4d05820b340ec414f80420aac862800f04a63ea47e28713011e3ffc170867b0d7e1d5428688330f3a053a129c2ab05b2094c16081d982aa079c010800903f6003c770850d07920efc11c845d07c60764024815e84a7079c01082ab03f6003c7d18713011e3eec16786bf006e3b84286883304a61e7446986730de10b6615582d91f461c4c7dd82cf05990b6615582c1059b00840078ee1054e1432160c2c905aa1c4c7ee42a7ab6a05ea11dc007054d055611d815503a7074c0bd423b82aa0aac007817b07e20aba0aac00f04760554004931f0e52079c15dd24f055b50c4157423b801e01dc389817b2a0e08ce38d83c90129089604580bc812b0e9c08c8273218a0ac40078445029211e45718aaf028a3af47618ecd012a387a0f8c0a70e21077e15d8e8e83bb0fc40bd415582f607ec0f3826502aa03b40bcc21f049654620aac1550b7a05ec0fd824f22f205e20ecc24b247505560bd815503a756d40b9417983ce08bc10d873482e7003c156415582320ac400781f300dd01d60ee81d300ea107c0458b868147077c0518eef06be3bea051c35d1a790276051809c80df01bc7628ed28257018c987411f8e524c7a08dd1c922720762078c61328e100861d38020807b003c9db4021807a1c4c0f3826500420aac13990c503f60ac4007817b058211e40a4844501e207cc5718aaf028a3b0470f8ec326f23b4201ec71303ce099401081fb007a05ec160811f032e003c0fd871303ce09940bd82c108f211140a48021023e09cc86281f302360554716411f8e361c4c08c90c5001e0abc3bc80f103e63d0c6ef8f1d0ada3d12078c00f01cb0f24157405f843e03943d6403d8e361c4c0f382650556)) (q (ReplayFast.packedGroup 6 0xb3c1648fbc81bf037c6ea8dff06d2375a0b6c19107ca44ba040c081011629fa088c00f000e022c0888b0e82732d940038ce682231ef45e540f9801e001c045850b2b6a2c42031cceb16aa047405e80631852110c4de4063823a02f40b48b550346018c195841b0882321c88788c501f2499c8f580c501a21c148c8406396aa4b44406880100c626f4675406396aa068c09c8b55015e06ec03140558a52010c0118c5916aa003c062805519d21d5c9ff814b02222b8c0af90951e1a43240264111808603245aa9183114603e434d8111017a068c2a08a7f23ba0f44933841b0dd2546c0b68c86822316dc8c188a3112e003c6388ca908060dac6e18c8702ee20fc58a84a30dd2446c66c4055808603243008055229e010c064818d1952316405e92c70222321a0c6c0550a52063406241118242152c2d6805502ee128c3b980bd09a229fc5aa81a30046503a02ac1930ef231645aa8ae3028a16ac1e59099017a54b402a81c50a3e031202ac5ab028a54b408881c501b201520c9c77918b22d5400780eb080632a429480c5031a2b8c8648c87264620bc05e8b35083610f41518c28831b2d5463880bd09a229fc0bc8cd90a5e33440799508810b02bc2ff8c91255e11fc042418b8b5201cc19e810c831351642f841798bfe02bc8b394d5027a223424a40ad815a05e20bfc0eb021d05e651780b1169501460288cf082e703ac0024129825205cc14e82991c7505ce29e8f86811f023c5404125824a577a077c00714fd02ee30f81e280ef33441fe8cb080eb03bc36686c1075d010e03a80070086068203ac077008701d40bc80070ece14ec2da853502e6126407e8529017656d45009507008603dca49846d0e323aba05dc07502f20f141c2407582f2001c3b3853b0b6a14d40b984990a52003c5ac80c516be2d9ca4985fb00ea02ec7f7417d8e32390a0bcc5350a521d9c0bc817d06a6008c05e8b5519c6336461481a3197505f60bc853b02e614a41e380bd19d22d54671805f15c6051c4d641798a7605cc29a95b52af22b8c6548ce916aa017c4848cd881771c6405d41738a6a1d9c300838d11e207ec024408f811e29fc00387bb146d023e0478a7e82c31b34391415595be001c54d414f83fa07fc1008f9e8287071c736413b8276391209ac1351cb5045e72b81171ce904ee72382791c9104d673482791cf1048e09180ad16bd04ce0c68365021d04a67c98e7d052e407a01ec03d136a291a091c0ad016228ea08fc6110a96180406740a981522f1406d8b8682330a1c1f580ce822f09e473240cf850e0a340678266822707342ad410f81f6316202cc0590435040e050930b075d03fe29a95de8033135c21580dd0032072c9d1857929d903ee0038b3680bb180402e40f18b6208a2021c0fd036900fe021803e81df4d8c1d740598c7a0162075c40d041903561d5819a81a708243968214811b239c0f2403f86aa00fa03ac47f00ea04140818189113d008629d879d011a14d400380eb16b214a4300808f0c1a00844b4896d16c6129407780bd229e2a742d48073077e2cfc214876302d6048c8a5848109061fcc3fc8851112e22bc83883a524864fac2a3854922fe19e437580d501a622f2077c4a5000e10bca2d816d077e2cfa075c00716b214d4010879d011a001c5b383c5000e2cdc04780071316062a04ac8a91126228c44b847f0bf6227c07f93ea811f001c03bc541147501d645c8101002101a6130822b00b22f7411783d3075d019e2ee8d4a80c741fc67440598c7218b4195805880bf06dc5ac403d81fa146c4da93cc8043001c5af401981f22314408889d29b215bc8ef4017801e0abc158903b101a200400b8007028a0f245714017800e003c1fd84ad19d500561df8015042e19bc138821307921e0c0108001001207ec158817b079a005c024815f044a015c7608ecd1d9e387c326808f1232043c76584e32121005e00480150cde547c000802111ce0f243c18723002e085c109800f0e6e0ac42318445029214340338ae30b62051401e8ec300323b0201ec5b10cde00240fd838b2a4215840a1803c8033002416482cb1d9235e4797838b095e04cc98740178e6e00240fd835316661d1403340158792239c3c180210e6e000400483bf0f0a1e043918019002a006c006803d002e0d4c37d86ff02f6278c031825102c2017c47b833b00cf0ac40078149069a015c4c78cea80bf05ec0d9873703f60ac400782b707f204ec22281490bba059c5718223232e0d3200bc8e700021c8c158800923aa0944031801720aa0f941ef81df12c2017a031ca1502524ad4972405f8562003c22281490a1a2b8c0be82d3028a3afa01ec551001a006c00a800f001207ec09b815f2a4204cc3a280490e9603c40bd8b3301f63a6c8ea803d0d1216546bb8d691ada0b44286403d843606441fc401991ce1e0c00087230f021e141df83c9004200240fd936d007a0944345801902be12bc3a2874b044e08d200cc78311ce00841e483bf0f0a1e04000872300124db401e825105620adc15c895f05620efc004936d001e0f2401088e70f06000439187850f0200f412881c103be0ae415b81fb07f605fc0b0930f0032258417d8445029228540898ae3014a051496e81031d8500f6158800913f20adc15c862102fe165426680f108ed0086007807680030024007800100be) (ReplayFast.packedGroup 6 0x2400b81eb07920d4c027841b004648ec3748767007e01045d5853f0a7201f4abf8ba8808317e415883fb0346549455c8add01ba48e40e4403f801e00240118b5116062c8c1628a9901ba16942e3403981da05ec01c8527003500e600f8039030a003c076817b219209d407c850b0e461c04041800d04e200fc29f8539013a336201fc01f001e07d40228a7e8073091c006402f88a605ea00fc243001b003400b80ed001b061447381850002007c0198009001e0a04006816f05660f2c0c78199032a142c0bd800712664a04770802f0aa60544064803f008200e403a88f519b214e406b80f71d3201c47474041830a007c0198001050200340bd928100120acc1e58199032e063c0b786150a621acc29f82511efe4c3a01fd2810c2a00cc290852d0e023dfc9878064807303240078ee10a16001c020800900ea336429c80bf08d200fa017c01f030a003c0198001050200340bd92811dc2002401181370a16001c15983cb0332063c0b7861503f61d5c55b93ff261e039c354824b005e00e2037c0070a15003604f800f001a07d40bd801b8066002490689f107e2114c9408086801b028c0048023013e00cc0c280010502029400f86150562003c1fd82b302f6142c06494f902ee152c2d9807b00de006c00681b3038101be940893305620024053818d00dd029e019818500020a0404f9429003e003c77082b10012494c1ba823503be029c03240a38012007c051409f8012007c04f80a385660f2a04fc033030a000414080c3003e003c285817b01f233642969281219255ec770853f013b032403ac075012f168c6438beb176501d600780cb01c20af46668761087a114200fc18502f60024011923b0066000400f8a1500ea1d9c1e486150562003c86495b507ba07cc00a806f225e057c257816f0b6203d495e82050d6a16543838476803f061400f82a70029007e3b3801f079200240af824d01e9007e9fb807507920ac400781f9003e01ba043d3f30e021dfa041c32b25a901360038082807f056c0dc8162806700240c2817b007e0f7c02787570a96278c109826d04d2003c157803301f2432490390590c62198433685850b261ba438083cb009a021c98e812c81032b8c47e8afc807f0f7c027803f030a084a01fc00f035e00fa019c1fb001e00ca035cb3304824c5410a404f8012258400b403f830a0f941ef800f04d209b44f1803f009e0abc35086a902d9013e00483cb03020004158800f055e3b8430a92070b0a164c2c5804d013a064c05182d705a204bc11e930f0256037c02781a5034204142a6404d8c2a00241e58195032e039c499812b010100fe004801712c20f7c0bd402b971a321a00bc00f0292005c00782a8802f003c1df819d002e1112013c04d16a9002e29a8027024a009c195806b0a6a16d4021800f0c22025c2a083bf013e152c300871f0ace42cc29d82c30a521d6c08f81c70232002c094802b036200fa04fc10f012e150407580430792043c29a800f013e001c0108257153e2ce4712409f815a015c71240978a8208c401383bf0d620cac0358043001e18442a586010e3e004c1618529206e033c08c8129007e453c0d88457050500fe00780f7027e044c06b80210151009e035810f0a6a16d400780270aa600fc04b895903a21b1ca7a825f05164da404f854101aa03ac0918130813f01ac007809712b214d401f86c704be043c01381d10aa653d433480eb013e150409140978a6a02c201fc0270aa601ac29a800f0e1a0ebc25081d129ea025a013c06b0a6a07ec00780b703a2009c01f8669042a1b1c386853b016900fe29a806b001e00fc38680b18a82577a04bc0970a6a4f9414d85b5001e04cc38d95e2812f14d414a403f8a6a02dc0e8806b021e16d4021800f0d8e097c333936927ca1dac68880bb007e0a2c04b80d5016202cc5a7802116d102c671c83691c49025e29a8d11021e003c2a08a8f016204c201fc00f007e025c29a80cc816f01ac2a0800f01fe2562035c54101fe16d40ab82430d620f240c491790086045c33585290c5e1c8c3888541043a1e1c2c98b7d046e09140fd800f051209f417f806b0432057c05b40bb880e33a205bc29102ae003c05b8a8f0176466a08bc5b50d62055c12183c903121e1c11b8291021e14d43bc81fb001e0a84110828f048200342a086b72bc6058436389f7022e06fc0a7864f151e3444058819b0276050c18d872713a6072c3608134839719ec8f7909282c30584144418982ae14d4007861112820deca7d82850cde547c149825f0e56002c144872304aa097429482ff22be06240d8919a838f006c14380cf04f606cc2f841c18a3228520cec149176504be152812f06d20d747d7412f9dce0d7c7714075ab8a05ec03a412d99c63364675957f19a101d60ce812d0ece3e1494d95c5025e239c03a412f840608e40978960837700a45aa419da2ea1e447c295c502f604b4021817b000a35ec37e822e825b010c00295c50339045e08b8bf317e9020609681e3010106de00782bf019506d670f8ecf12323b2a01dc03b04a106967088e1d06c2385a0d0ce8b1d3e0d847524017800e321c00b8cf08337397c73583611c45064e0c9819b20320d7478b419b86d20d7c78041939f3a3b7c1b08f8283230ff48764137801204dc0c6c3dd27e61eba0bbc17b001e03e4672402f805e))) (q (q (ReplayFast.packedGroup 6 0x424c85e803301160c14026400380021ac41958025001a14a400585b50a6a1844004801903f61de400280150062006c127826503ce1e1c0ae80230f36000c0af8457005a158483f80cd0a7617c45fb81cf0175000e001803880370cac05880790e4602fc17d803a8007000c389809c8007194c001909300e223841358819003601d2018c7bf03de0192002c02500090006358832b004a0034294800b0b6a14d4004801903f600f405880a9000201f412789e301421e1c3cd85410106184400a8037020200c403d861f1f9900f600685350032043c0168087008200f402b4041810e003429a800700422a7c59c803d8a7625ca01bc1ef00f500b629a84570a8240ca012c17f0d620094004832b058e043c0fd877904ca079c00783c9079a278c054802d008e00f4418882d103620e4840803706ae0d8c1078048807b02a401e835706c601040249081107a238c02590a51e2a3c4c0018eec8097404480986532125012677a90a51fcd010632e820f103e2064461883b2102010434a86290cea096c7e440419dee42947f4403d806e00f423682b50081011e35880b50942132c009806a808301047cd8f6d0ca2096c3148694808335447b48651212500f67b38d511f2d00de0548f771ec63dec35f867504b620c447186990d2a12e432880b51ee900b6389802580120cac03c817f13c6003a001c6532126237c470882d103200dc00191da801301041958009004a00f405b80a5005a00640878149088a0d340a58ceb00521664482819c807b278c067402d8d6207ec020800900590096020800903f60094358802d87a6004c1134025848a14d42da86110082002419581fb0a7600b438b815f14062adc0238541018e009405b817113c614a402d859500921a0c0b2402d8a6a012c2da861100820024195801903f61de4358821707a60efc39185290a82089c37f86fb002a153c3b283c90f0e08dc069872b005a008c0a0800f01760264acd861f290100b6163919b007a003c016405b808200240fd826313c609bc12086a700930cac39185410602005400780ba808301241228040809301242da800904fe0e9c195860120fe14ec99794b90e260f243df8237061a075c185404180b600241d3804b009216d413f827703ce07ec127832b058e00643bc86b1042e0f241df878702be08dc1bd8067005a15040a080bb002900b60168461014e028c04f80410ca214aa033c02300ce466a02dc0490b6a002413f81e703f6093c00786b10792008c3c387a123360dec03340598a820052028c02102390126004827f03ce0e9c1e486b10032043c0fd800d0292111423c8081001e05140118ceb03e62ecc0318169011e14fc66889e901d20d3420d8051002601a201ec9e300cd008e22789e300b2032a00cc0190ece53bc021800d021e07ec024802312c20d4c0f5817d0086003cada805b0792057c06a80ad00ee03dc01e8e9506b23a2203bc0d5021e14e4025853f00ee001c06194931e8101de07080ab19d5016e1f4837b041601e2011c0432192033a00cc01901c6001c0218b6a8033038c2dc85b10086043c00c95870a421e5402d4019803256d406f40198046006202dc00d07fa016c65e40198032038c2d8800716cd0066a7e80e30b7a010c0878019001a101c29c81f701ee00f406188e71d25006691d86e929fa038c2dc85bd0b2e043c02180192192003402dc07707fa016c65a4019801a03940738cf5185e33dc00c8bb881cf17d402d811b15d503966498c8f2afe322a071c5bd0b62165c021810f01be4324070cae319d633a4afd8c8681bf010c067400184ca000206bcceb15c626f45d940d5a7a2003a02dc05b06ce27a2067c00f001900060008160819b00040814069800201a2033c00100cd032e000829e818700040f040c1800206f205fc00101c502ee00080c08133000404c40b780020a22059c001105d02c60008958815b000496440a980021c32053c0012039028e0008fb0813f000480d409d80023c2a045c0012015021e0008eda810700046c0407d800238e203dc0011e4101e600083ae80eb0004712407180023baa032c0011d8d014e0009008809f0004778404d8002401a022c0011fc501060008e00807f00047b8403980023c1a019c0011f5900c60008ea0805f16dc0cf4015802a03bc517402799a629dc5d48cc7236e2b6a00fc31917a9006e01891da800b000400240178002096200ac007147500162a08004801f35ac1c28026801b000400240098002002c0b9810e800300240c28000801300bc004800d02f6006c0938932801b03b40e98009801201340db4009803e00340178249001e00241e48111002a014c0bd8275019202f486485a300f1005600780e50013003c00482af001e0024088801f001a00bc124872300da1c042858275019202f40628ae30b46068c06e90528013003c0c281f3003e0024006802f04921c8c158801706a607ac37e86f9006614e4298817b01ee2fdc0f880f9002a53ac02b8e88806706140278017001e07cc004800d005e09c401981fb05624dcc0bd83cd07ba03e4078805702be06d4760402f805e022c05e81d3007100be01c8017009e00bc01c8009002e07ac1a98767079200fc0268185001a09c401c83c9002e1d9c004835303d6013c20d802324761ba401f800f03e6007c020804501ee078c52140458072) (ReplayFast.packedGroup 5 0x7d2015c5a1006214341578445029200a45d98beb077e00aa018c2af078a000200dd0c9006204845aa8ca9003601845d987790772511c770843701ad00c60188ac5003500c65aa8ca90352511c5d9803119b214d467585a30bf248f40194031976615045aa85ff19d6168c018403399524f9c6144031a9b223144638c29112e0374a4e91df245e1412017c53f002500b606080be804f2d5466c800515c5009606481d50f7a336200fc53b0025007629d805e8033004c5d98013003a1e842a080150a6a0064021805f034604840bc8cd701e631f43b983b51c79007629480190026017c00e854103de2ecc06280150a6a0424021801f027203cc1de8c80803f005429a801f19b100762a08013176614a40628015003214d4084804300be0074673801f19ad007602f84a5003200540d185350212004c07991b7003a49a42339167003e01b40b3813d005e055200ec0150a5214d402f802718fa45743b9801c803f02bca6a847f01110066009805f0a6a2d2c2948b4d09ae1294581804316a61504517942301e6228459d88152192511c5a092711645004e00c80250a5214d4009804300be33b466c80c50b4e182c252801f19d2273c04d86e9243a321c3b0802d15c607a40d389630a8202e4595894d14fd00b62a2816b23ae0dda00fc529018a010c676805503f618042a0851702a6453c53f8c871852325c571401996aa004e012805f000e004c59f8ac5003e28ea009c0070026017c012802d153a14a4062853516be25ac00c841d0ec205ac0188541147601cc558844d02161fcc2e785cd165e21640c8815301f500c602f84a50c162d7c2d38b672926151449588af0ef6495a016c529018a14d45af81e9034e150483f80d114762d9c45c806d012a1faa00fc459000e14a4a23921d05ea031459786e9003e2a72012c01b000e004c3bc850a804700a42854019804a008c00c8013000e017c5b581751476061c0038c71153a02cc19b8ab10fe621440d69281165d009600c87bd0025008e00c8007168d006600c8a7f195205d400d401980be32a400c8c71003706ec675401981fa299c00c90c90a521f640688ae3190e2bcc0624019ab6a0322009c00716da002e1e28018801305a497a9266800b051c04240038a7e017a000c0090d6200940068535001600042a0801a8003002419580250792000401f800d001616d4358810f03f6093c3c38003002614ec117822d04a2150402e400382be082c027835d00890006012800d077e002c2da85350d62002408781fb0ef20004001835d006a150400d824f03ce1e1c002953f0416008c3d04005858e014c32991db103e2064461883b0a06)) (q (ReplayFast.packedGroup 4 0x10c294853b0192031402f80f300b100360078b548017002c5aa90c9002d002e5aa800b288e005a005c00b017a2d1c0d58b55165e000c2948535018a2d7c29d838900bd002e0058b5500060084aed811c8017002c00a801f0019002e5aa800b023a008c07e802103e9008e011800c8017003400580bd004707a4001400b801a002c00fc1ed0005002e0e181f5003e2d1c5aa85290a6a03140058b5e803f061c006801b16d607b40f48043002a02f40648529018a03cc00e401b8c32000a00bc11d001f0084001400d80062d54028801f03de15040f9400b8a82005406c86ab102222749f5801c801344dc423921b0305000e005800300de33aa001c0290016000c00492811dc2432400d8015001a33b464385a317da00942908ce301e614c402f400d80060024940801b176627c40598453241a005c380877f011a4fca004c0910016008c0148ca900522ecc00d8015001606ac0068ae302d2142c04885f9254600240a6805e801b00341e1800e8053002c037401b8016142c0038ceb0016000c01492811dc2006c017850b000e025c06440298006006c017800b0a16001c06480910bae168c05e80931951006e005850b000e032400d80028017002c001c14919d611140148003002a00c40a482af00c60f2404040038056000a018c4450052) (q (ReplayFast.packedGroup 3 0x2402c40058016001c00d8ceb0a82005400280098016001c00d8ceb0a6a336429480c5017a53540bc888d2b6e14ec4e740058016001c00d8ceb002a00143008ce9003a002c003801b19d614d466c8529018a02bc008802708120212002c00b000e006c675800d0a6a336429480c5002a02bc0e280c9023a453c29d8ae300be16ac0398005110a33a423e86ad027a00240c5917f0626220c44588970f9601fc92193eb135e30a437480d1239e321a004c5ad00e6135c349800911361f9c448924309da0434374885e801b000c00580070a760062005c00b017a003408e80130a76000a005cb55002e002c59f801b16d6) (ReplayFast.packedGroup 2 0x600740058007000a000c00680090a82047429480c5001e30a41958001002633a429a8cd9002a02bc08a80110812009a009c5350b6a18049aa874f0a7605644788391295200b2007c0070a6a33642a08015015e036ca0e88991142223c3f695b70a76017c4e78601229e041c57140098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31040 : (runProg 6 (evenMask 217) (s31040,get4 s31040 0) p31040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [17, 51] [40] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z7680,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4692,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1522,(R (R Z5497 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u109 Z2356 109),Z6848,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3651,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1101,(R Z4867 u96 96),Z1101,Z1101⟩,⟨Z1743,(R Z5666 u96 96),Z1743,Z1743⟩,⟨(R u113 Z2603 113),Z7019,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3848,Z356,Z356⟩,⟨Z1190,(R Z5059 u78 78),Z1190,Z1190⟩,⟨Z1994,Z5808,Z1994,Z1994⟩,⟨(R u120 Z2821 120),Z7244,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z565,Z4241,Z565,Z565⟩,⟨(R u92 Z1345 92),(R Z5225 u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2227 107),Z6314,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u92 Z3082 92),Z7436,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7773,(R u65 Z31 65)⟩,⟨Z934,Z4740,Z934,Z934⟩,⟨Z1575,Z5539,Z1575,Z1575⟩,⟨(R u104 Z2479 104),Z6904,(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,Z4923,Z1124,Z1124⟩,⟨Z1782,(R (R Z5705 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u120 (R u84 Z2661 84) 120),Z7073,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u104 Z392 104),Z3976,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1225 u56 56),(R Z5103 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5844,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 (R u104 Z2885 104) 120),(R Z7298 u16 16),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨Z618,(R (R Z4416 u62 62) u126 126),Z618,Z618⟩,⟨(R Z1383 u28 28),Z5265,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2247 43),Z6438,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3216 64),Z7492,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3551,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1025 84),Z4772,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1591,Z5578,Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z6943,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3741,Z285,Z285⟩,⟨Z1145,(R (R Z4977 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1852,(R (R Z5750 u62 62) u126 126),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z7175 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z4080,Z466,Z466⟩,⟨Z1281,(R (R Z5138 u78 78) u96 96),Z1281,Z1281⟩,⟨(R u120 (R u104 Z2095 104) 120),Z5978,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R Z2968 u62 62),(R Z7336 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z697 u16 16),Z4520,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1449 92),Z5295,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2298 45),Z6592,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,Z7569,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,(R Z4828 u96 96),Z1070,Z1070⟩,⟨(R Z1621 u96 96),(R (R Z5630 u62 62) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2550 113),Z6973,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,Z3794,Z329,Z329⟩,⟨Z1161,(R Z5018 u96 96),Z1161,Z1161⟩,⟨Z1939,(R Z5771 u96 96),Z1939,Z1939⟩,⟨(R u120 Z2773 120),Z7200,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z509,(R Z4156 u78 78),Z509,Z509⟩,⟨Z1317,(R Z5171 u78 78),Z1317,Z1317⟩,⟨Z2200,Z6182,Z2200,Z2200⟩,⟨(R u43 Z3009 43),Z7409,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨Z1495,Z5440,Z1495,Z1495⟩,⟨(R u109 Z2320 109),(R Z6770 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7700,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4703 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1531,(R (R Z5508 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6853,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z189,Z3656,Z189,Z189⟩,⟨Z1105,(R (R Z4881 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1755,(R Z5671 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R Z7037 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3860,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1195,(R Z5066 u78 78),Z1195,Z1195⟩,⟨(R Z2018 u40 40),(R (R Z5816 u62 62) u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2828,Z7261,Z2828,Z2828⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4248 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1349 92),Z5236,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2232 107),Z6336,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z7454,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7787,(R u1 Z36 1)⟩,⟨(R Z960 u20 20),(R Z4754 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1579,(R (R (R Z5549 u62 62) u96 96) u126 126),Z1579,Z1579⟩,⟨(R u49 Z2495 49),Z6913,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,Z3712,Z256,Z256⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨(R u43 Z1802 43),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7098,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u104 Z398 104),Z3984,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u120 Z1231 120),(R Z5108 u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u104 Z2083 104) 120),(R (R Z5852 u62 62) u126 126),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u113 Z2921 113),(R Z7307 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4464 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1388 92),(R Z5269 u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2251 43),Z6460,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3250,Z7507,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1031 84),Z4783,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1609,(R (R Z5596 u62 62) u126 126),Z1609,Z1609⟩,⟨(R u113 Z2521 113),Z6950,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3760,Z296,Z296⟩,⟨Z1149,Z4982,Z1149,Z1149⟩,⟨(R Z1862 u40 40),(R Z5754 u96 96),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2718 113),(R Z7180 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,⟨Z1293,(R (R Z5148 u78 78) u96 96),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6044,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2982,(R Z7351 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4546 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u84 Z1459 84) 92),Z5304,(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u45 Z2304 45),Z6720,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3325,Z7575,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,(R Z4839 u96 96),Z1083,Z1083⟩,⟨(R u64 Z1629 64),(R (R Z5645 u62 62) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2554 113),Z6979,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨Z1166,Z5033,Z1166,Z1166⟩,⟨(R Z1965 u40 40),(R (R (R Z5777 u62 62) u96 96) u126 126),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2787,Z7215,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,(R Z5182 u78 78),Z1327,Z1327⟩,⟨Z2204,(R Z6240 u16 16),Z2204,Z2204⟩,⟨(R u107 Z3033 107),Z7418,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z810,Z4626,Z810,Z810⟩,⟨Z1503,(R (R Z5452 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6790,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7638,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7713,(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R (R Z4724 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5519 u62 62) u126 126),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6884,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3674,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1109,(R (R Z4896 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1772,Z5690,Z1772,Z1772⟩,⟨Z2626,(R Z7054 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z381,Z3866,Z381,Z381⟩,⟨Z1199,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1199,Z1199⟩,⟨(R u104 Z2028 104),(R (R Z5826 u62 62) u126 126),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2839,Z7270,Z2839,Z2839⟩⟩,⟨⟨(R u92 Z597 92),Z4326,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z6368,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),Z7459,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7846,(R u1 Z41 1)⟩,⟨(R u84 Z972 84),(R Z4759 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1583,Z5563,Z1583,Z1583⟩,⟨(R u113 Z2508 113),(R Z6924 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3718,Z263,Z263⟩,⟨Z1136,Z4955,Z1136,Z1136⟩,⟨(R u107 Z1818 107),(R (R Z5723 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u84 Z2672 84) 120),Z7119,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R u1 Z423 1),Z4016,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5114 u78 78),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R Z5860 u62 62) u126 126),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u113 Z2934 113),(R Z7317 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4480,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1393 92),(R Z5274 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2271 107),Z6574,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3261 u128 128),Z7531,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1038 84),Z4810,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1613,(R Z5608 u96 96),Z1613,Z1613⟩,⟨(R u49 Z2525 49),Z6960,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨Z1153,(R Z4992 u96 96),Z1153,Z1153⟩,⟨(R u104 Z1875 104),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2726 113),(R Z7185 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,(R (R Z4114 u62 62) u126 126),Z489,Z489⟩,⟨Z1304,(R (R Z5152 u78 78) u96 96),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6068,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2992,(R Z7366 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z753,(R Z4566 u96 96),Z753,Z753⟩,⟨Z1477,(R (R Z5312 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6739,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,Z7597,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z152,Z3619,Z152,Z152⟩,⟨Z1093,Z4856,Z1093,Z1093⟩,⟨Z1678,Z5655,Z1678,Z1678⟩,⟨(R u113 Z2558 113),Z7001,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,Z3816,Z347,Z347⟩,⟨Z1178,Z5042,Z1178,Z1178⟩,⟨(R u104 Z1972 104),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R Z2809 u56 56),Z7229,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4188 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1335 92),Z5209,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2213 43),(R Z6252 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),Z7425,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z4644 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1514,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1514,Z1514⟩,⟨(R u109 Z2328 109),Z6809,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,Z7655,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7728,(R u65 Z27 65)⟩,⟨(R u84 Z922 84),(R (R Z4732 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z5529,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2435,Z6892,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1113,(R (R Z4911 u78 78) u96 96),Z1113,Z1113⟩,⟨Z1778,(R (R Z5696 u62 62) u126 126),Z1778,Z1778⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7061 u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z385,Z3881,Z385,Z385⟩,⟨Z1209,(R Z5099 u78 78),Z1209,Z1209⟩,⟨Z2038,Z5836,Z2038,Z2038⟩,⟨(R u120 (R u104 Z2876 104) 120),(R Z7293 u16 16),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R u92 Z607 92),Z4380,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1372,Z5255,Z1372,Z1372⟩,⟨(R u43 Z2243 43),Z6418,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3151 109),Z7479,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1018 84),(R Z4765 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1587,Z5571,Z1587,Z1587⟩,⟨(R u113 Z2512 113),Z6937,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3724,Z270,Z270⟩,⟨Z1141,(R Z4969 u96 96),Z1141,Z1141⟩,⟨Z1837,(R (R Z5736 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7141,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4044 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R Z5126 u78 78),Z1255,Z1255⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R Z5868 u62 62) u126 126),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2949,(R Z7325 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4506 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1442 92),(R (R Z5283 u62 62) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2276 107),Z6587,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3271 64),Z7536,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R Z4816 u96 96),Z1063,Z1063⟩,⟨Z1617,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z6967,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3771,Z309,Z309⟩,⟨Z1157,(R Z5012 u96 96),Z1157,Z1157⟩,⟨(R u45 Z1904 45),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7191,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z505,(R Z4142 u78 78),Z505,Z505⟩,⟨Z1313,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨(R Z2997 u126 126),(R Z7372 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z764,(R (R (R Z4582 u62 62) u96 96) u126 126),Z764,Z764⟩,⟨Z1490,Z5434,Z1490,Z1490⟩,⟨(R u109 Z2314 109),Z6755,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,Z7602,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3635,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1097,(R Z4861 u96 96),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),Z7006,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z351,Z3825,Z351,Z351⟩,⟨Z1186,(R (R Z5054 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u104 Z1983 104),Z5802,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u120 Z2815 120),Z7234,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1340,(R (R Z5220 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u43 Z2223 43),(R Z6264 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,Z7430,Z3052,Z3052⟩⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R Z4668 u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1518,Z5485,Z1518,Z1518⟩,⟨(R u45 Z2333 45),Z6821,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3436,Z7663,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,Z7683,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1525,Z5498,Z1525,Z1525⟩,⟨(R u109 Z2357 109),Z6849,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3652,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1102,Z4873,Z1102,Z1102⟩,⟨Z1744,(R Z5667 u96 96),Z1744,Z1744⟩,⟨(R u113 Z2604 113),Z7027,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3849,Z359,Z359⟩,⟨Z1191,(R (R Z5063 u78 78) u96 96),Z1191,Z1191⟩,⟨Z1996,(R (R Z5809 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u120 Z2822 120),Z7246,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4243,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),Z5232,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2228 107),Z6316,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u92 Z3093 92),Z7440,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7777,(R u65 Z32 65)⟩,⟨Z936,(R Z4741 u96 96),Z936,Z936⟩,⟨Z1576,(R (R Z5540 u62 62) u126 126),Z1576,Z1576⟩,⟨(R Z2484 u128 128),Z6905,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z244,Z3707,Z244,Z244⟩,⟨Z1126,Z4924,Z1126,Z1126⟩,⟨Z1784,(R (R Z5707 u62 62) u126 126),Z1784,Z1784⟩,⟨Z2662,Z7078,Z2662,Z2662⟩⟩,⟨⟨(R u104 Z394 104),(R Z3978 u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5105 u78 78) u96 96),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u104 Z2080 104),(R (R Z5845 u62 62) u126 126),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7299 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4420,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1384 u28 28),(R (R Z5266 u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2248 43),Z6442,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3220 64),Z7496,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z4774 u96 96),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1592,(R (R Z5579 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u113 Z2517 113),Z6944,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1146,Z4979,Z1146,Z1146⟩,⟨Z1853,Z5751,Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R Z7176 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z470,(R Z4082 u96 96),Z470,Z470⟩,⟨Z1284,(R Z5143 u78 78),Z1284,Z1284⟩,⟨(R u104 Z2097 104),Z5997,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R Z2971 u62 62),(R Z7338 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z5296 u62 62) u126 126),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u45 Z2299 45),Z6594,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,Z7571,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3610,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1072,Z4835,Z1072,Z1072⟩,⟨(R Z1623 u96 96),Z5632,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2551 113),Z6975,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3795,Z331,Z331⟩,⟨Z1163,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1163,Z1163⟩,⟨Z1943,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z7204,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4160 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1324,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1324,Z1324⟩,⟨Z2201,Z6198,Z2201,Z2201⟩,⟨(R u43 Z3018 43),Z7411,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z775,Z4600,Z775,Z775⟩,⟨Z1496,(R (R Z5441 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u109 Z2321 109),Z6780,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3376,Z7634,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7702,(R u65 Z20 65)⟩,⟨Z883,(R (R Z4704 u62 62) u126 126),Z883,Z883⟩,⟨Z1533,Z5512,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6854,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,Z3660,Z194,Z194⟩,⟨Z1106,Z4886,Z1106,Z1106⟩,⟨Z1756,(R (R Z5678 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7038,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3861,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1196,(R Z5067 u78 78),Z1196,Z1196⟩,⟨(R Z2020 u40 40),Z5820,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2830,Z7262,Z2830,Z2830⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4318,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1350,(R Z5237 u96 96),Z1350,Z1350⟩,⟨(R u107 Z2233 107),Z6338,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3119 45),Z7456,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7788,(R u1 Z38 1)⟩,⟨(R u84 Z967 84),(R Z4755 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1580,(R Z5550 u96 96),Z1580,Z1580⟩,⟨(R u49 Z2505 49),(R Z6917 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,Z3713,Z258,Z258⟩,⟨Z1130,Z4930,Z1130,Z1130⟩,⟨(R u43 Z1804 43),(R Z5716 u96 96),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2668,Z7109,Z2668,Z2668⟩⟩,⟨⟨(R u104 Z399 104),Z4004,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5109 u78 78),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u104 Z2084 104),Z5854,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u113 Z2924 113),(R Z7308 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4468,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1390 92),(R Z5270 u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2252 43),Z6480,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3252,Z7510,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4799,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1610,Z5603,Z1610,Z1610⟩,⟨Z2522,Z6952,Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),Z3761,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1150,Z4983,Z1150,Z1150⟩,⟨(R u104 Z1864 104),(R Z5755 u96 96),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2719 113),(R Z7181 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z4100,Z478,Z478⟩,⟨Z1299,(R (R Z5149 u78 78) u96 96),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6050,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2986,(R Z7362 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4548 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1462 92) u96 96),(R (R Z5305 u62 62) u126 126),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u45 Z2306 45),Z6722,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3326,Z7576,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨Z1089,Z4846,Z1089,Z1089⟩,⟨(R u64 Z1634 64),(R (R Z5650 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2555 113),Z6980,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3810,Z340,Z340⟩,⟨Z1167,(R (R Z5034 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1966 u40 40),(R (R (R Z5781 u62 62) u96 96) u126 126),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2801,Z7218,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1330 u28 28),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2205,(R Z6242 u16 16),Z2205,Z2205⟩,⟨(R u107 Z3035 107),Z7419,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z812,Z4628,Z812,Z812⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨(R u109 Z2325 109),Z6791,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,Z7641,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7715,(R u65 Z24 65)⟩,⟨Z908,Z4726,Z908,Z908⟩,⟨(R (R Z1567 u96 96) u126 126),Z5521,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1110,(R (R Z4901 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1774,(R (R Z5691 u62 62) u126 126),Z1774,Z1774⟩,⟨Z2628,(R Z7056 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨Z1201,(R Z5089 u78 78),Z1201,Z1201⟩,⟨(R u104 Z2029 104),Z5829,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7273,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z602,Z4328,Z602,Z602⟩,⟨Z1358,(R Z5248 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2240 107),Z6402,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),Z7464,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R Z4760 u78 78),Z980,Z980⟩,⟨Z1584,(R (R Z5564 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R Z6925 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3719,Z267,Z267⟩,⟨Z1138,(R (R Z4964 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u107 Z1819 107),Z5729,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7137,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1243 120),(R Z5116 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u104 Z2088 104),(R (R Z5862 u62 62) u126 126),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u113 Z2937 113),(R Z7320 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4484,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1403,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2272 107),Z6582,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3262 u128 128),Z7532,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4811 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1614,(R Z5609 u96 96),Z1614,Z1614⟩,⟨(R u49 Z2526 49),Z6962,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z304,Z3765,Z304,Z304⟩,⟨Z1154,Z4996,Z1154,Z1154⟩,⟨(R u104 Z1876 104),(R Z5761 u96 96),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2731,(R Z7186 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z495,(R (R Z4116 u62 62) u126 126),Z495,Z495⟩,⟨Z1305,(R (R Z5154 u78 78) u96 96),Z1305,Z1305⟩,⟨Z2155,Z6069,Z2155,Z2155⟩,⟨(R Z2993 u126 126),(R Z7367 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z755,(R Z4567 u96 96),Z755,Z755⟩,⟨Z1487,Z5424,Z1487,Z1487⟩,⟨(R u45 Z2310 45),(R Z6748 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z7598,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z1094,(R (R Z4857 u62 62) u126 126),Z1094,Z1094⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5656,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,Z7002,Z2575,Z2575⟩⟩,⟨⟨Z348,Z3817,Z348,Z348⟩,⟨Z1182,Z5044,Z1182,Z1182⟩,⟨(R u104 Z1973 104),Z5793,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R Z2810 u56 56),Z7230,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4206,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1336 92),Z5211,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2214 43),(R Z6257 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),Z7426,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4645,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1515,Z5473,Z1515,Z1515⟩,⟨Z2329,Z6810,Z2329,Z2329⟩,⟨Z3432,Z7656,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z7769,(R u65 Z28 65)⟩,⟨(R u84 Z923 84),(R Z4733 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1572,(R (R Z5530 u62 62) u126 126),Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),Z6897,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z4915 u78 78),Z1114,Z1114⟩,⟨Z1779,Z5697,Z1779,Z1779⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7065 u16 16),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u104 Z386 104),Z3884,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1215,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨Z2041,(R (R Z5837 u62 62) u126 126),Z2041,Z2041⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7294 u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4384 u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1378,(R (R Z5256 u62 62) u126 126),Z1378,Z1378⟩,⟨(R u43 Z2244 43),Z6422,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3153 u126 126),Z7480,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1588,Z5574,Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z6938,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z273,Z3733,Z273,Z273⟩,⟨Z1142,Z4972,Z1142,Z1142⟩,⟨Z1840,Z5740,Z1840,Z1840⟩,⟨(R u49 Z2688 49),Z7142,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,⟨Z1278,(R (R Z5128 u78 78) u96 96),Z1278,Z1278⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (R Z5872 u62 62) u126 126),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨Z2956,(R Z7329 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4508 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1443 92),Z5289,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2277 107),Z6588,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3274 64),Z7558,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,Z4823,Z1064,Z1064⟩,⟨Z1618,Z5619,Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z6968,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,Z3773,Z310,Z310⟩,⟨Z1158,(R Z5013 u96 96),Z1158,Z1158⟩,⟨(R u109 Z1918 109),(R Z5767 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2757 u56 56),Z7193,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4144 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1314,(R Z5165 u78 78),Z1314,Z1314⟩,⟨Z2178,Z6133,Z2178,Z2178⟩,⟨(R Z2998 u126 126),Z7399,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z767,(R (R (R Z4583 u62 62) u96 96) u126 126),Z767,Z767⟩,⟨Z1491,Z5435,Z1491,Z1491⟩,⟨(R u109 Z2315 109),Z6762,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z7603,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3637,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1098,(R Z4863 u96 96),Z1098,Z1098⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5662,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z7007,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z352,Z3830,Z352,Z352⟩,⟨Z1187,Z5055,Z1187,Z1187⟩,⟨(R u104 Z1984 104),Z5804,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u120 Z2817 120),Z7236,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u43 Z2224 43),Z6298,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3063 64),Z7431,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4685 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R (R Z5486 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2334 45),Z6826,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,Z7665,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,Z7685,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4701 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1527,(R (R Z5501 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3653,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1103,(R (R Z4874 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1749,(R Z5669 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z7029,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,Z3854,Z365,Z365⟩,⟨Z1192,(R Z5064 u78 78),Z1192,Z1192⟩,⟨Z2008,(R (R Z5814 u62 62) u126 126),Z2008,Z2008⟩,⟨(R u120 Z2823 120),Z7257,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4244,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1347 92),(R (R Z5233 u62 62) u126 126),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2229 107),Z6320,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u92 Z3094 92),Z7442,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7778,(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R (R Z4749 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1577,Z5541,Z1577,Z1577⟩,⟨(R u49 Z2490 49),Z6908,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1127,(R Z4927 u96 96),Z1127,Z1127⟩,⟨(R u43 Z1789 43),(R Z5708 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2663 84),Z7080,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u104 Z395 104),(R Z3979 u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5106 u78 78),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z5850 u62 62) u126 126),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨Z2893,(R Z7304 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z625 45),Z4460,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1385 u28 28),Z5267,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2249 43),Z6457,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3237,Z7499,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4781,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1594,(R (R Z5584 u62 62) u126 126),Z1594,Z1594⟩,⟨(R u113 Z2518 113),Z6946,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3758,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1147,Z4980,Z1147,Z1147⟩,⟨(R Z1858 u40 40),(R (R Z5752 u62 62) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2713 113),(R Z7177 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,(R Z4084 u96 96),Z471,Z471⟩,⟨Z1286,(R Z5145 u78 78),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6037 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2975,(R Z7340 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),Z4532,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u84 Z1454 84) 92),Z5297,(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u45 Z2300 45),Z6612,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3322,Z7573,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R (R Z4836 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1624,(R (R Z5636 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2552 113),Z6977,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3797,Z332,Z332⟩,⟨Z1164,Z5023,Z1164,Z1164⟩,⟨Z1962,(R Z5774 u96 96),Z1962,Z1962⟩,⟨Z2779,Z7206,Z2779,Z2779⟩⟩,⟨⟨(R Z511 u78 78),(R Z4166 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1325,(R Z5180 u78 78),Z1325,Z1325⟩,⟨Z2202,(R Z6234 u16 16),Z2202,Z2202⟩,⟨(R u107 Z3028 107),Z7414,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z776,(R (R Z4616 u62 62) u126 126),Z776,Z776⟩,⟨Z1497,Z5442,Z1497,Z1497⟩,⟨(R u109 Z2322 109),Z6782,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,Z7635,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7703,(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4708,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1536,Z5515,Z1536,Z1536⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6860,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R (R Z4887 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1768,Z5684,Z1768,Z1768⟩,⟨(R u113 Z2616 113),Z7044,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3863,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1197,(R Z5068 u78 78),Z1197,Z1197⟩,⟨(R Z2021 u40 40),(R (R Z5821 u62 62) u126 126),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2831,Z7263,Z2831,Z2831⟩⟩,⟨⟨Z592,Z4320,Z592,Z592⟩,⟨Z1351,Z5244,Z1351,Z1351⟩,⟨(R u107 Z2236 107),Z6350,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3121 45),Z7457,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7791,(R u1 Z39 1)⟩,⟨(R u84 Z969 84),(R Z4756 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1581,Z5556,Z1581,Z1581⟩,⟨(R u113 Z2506 113),(R Z6920 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3715,Z261,Z261⟩,⟨Z1131,(R (R Z4935 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1807,Z5719,Z1807,Z1807⟩,⟨(R u84 Z2669 84),Z7110,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z400,Z4008,Z400,Z400⟩,⟨(R u120 Z1237 120),(R Z5112 u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R Z5855 u62 62) u126 126),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u113 Z2928 113),(R Z7311 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4472,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1391 92),(R Z5271 u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2269 107),Z6485,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3258 u128 128),Z7513,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨(R u92 (R u84 Z1033 84) 92),Z4800,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1611,Z5605,Z1611,Z1611⟩,⟨(R u49 Z2523 49),Z6954,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3762,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1151,Z4984,Z1151,Z1151⟩,⟨(R u104 Z1870 104),(R Z5756 u96 96),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2720 113),(R Z7183 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,⟨Z1301,(R (R Z5150 u78 78) u96 96),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6056,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2987,(R Z7363 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z750,(R Z4556 u96 96),Z750,Z750⟩,⟨Z1466,(R (R Z5310 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2307 45),Z6723,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3327,Z7579,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1090,(R (R Z4847 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u64 Z1640 64),(R (R Z5652 u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2556 113),Z6983,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3811,Z343,Z343⟩,⟨Z1168,Z5036,Z1168,Z1168⟩,⟨(R Z1967 u40 40),(R (R (R Z5786 u62 62) u96 96) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2804,Z7220,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1333 u28 28),(R (R (R Z5190 u62 62) u78 78) u126 126),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2210 43),(R Z6248 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3037 107),Z7420,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z821,Z4638,Z821,Z821⟩,⟨Z1507,(R (R Z5462 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z7652,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7724,(R u65 Z25 65)⟩,⟨(R u84 Z920 84),Z4728,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5522 u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6886,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3677,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,Z4902,Z1111,Z1111⟩,⟨Z1775,Z5693,Z1775,Z1775⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7057 u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u104 Z383 104),Z3875,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1203,(R Z5091 u78 78),Z1203,Z1203⟩,⟨(R u104 Z2032 104),(R (R Z5830 u62 62) u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7275,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4364 u62 62) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1360,Z5251,Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z6406,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3147 109),Z7466,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z4761 u78 78),Z988,Z988⟩,⟨Z1585,Z5569,Z1585,Z1585⟩,⟨(R u113 Z2510 113),Z6933,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3721,Z268,Z268⟩,⟨Z1139,Z4965,Z1139,Z1139⟩,⟨(R u107 Z1827 107),(R (R Z5730 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2674 84),Z7138,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z5124 u78 78),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (R Z5866 u62 62) u126 126),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2942,(R Z7323 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z665 u78 78),Z4492,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1412,(R Z5276 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2274 107),Z6585,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3263,Z7534,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1044,Z4814,Z1044,Z1044⟩,⟨Z1615,(R Z5610 u96 96),Z1615,Z1615⟩,⟨(R u49 Z2528 49),Z6964,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z307,Z3767,Z307,Z307⟩,⟨Z1155,(R (R Z5000 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1887,(R Z5763 u96 96),Z1887,Z1887⟩,⟨Z2734,Z7188,Z2734,Z2734⟩⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,⟨Z1307,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z1307,Z1307⟩,⟨Z2175,Z6073,Z2175,Z2175⟩,⟨(R Z2994 u126 126),(R Z7368 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z756,(R Z4572 u96 96),Z756,Z756⟩,⟨Z1488,(R (R Z5429 u62 62) u126 126),Z1488,Z1488⟩,⟨(R u45 Z2311 45),Z6749,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,Z7600,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3632,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,(R Z4859 u96 96),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5657,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2576 49),Z7004,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z349,Z3821,Z349,Z349⟩,⟨Z1184,(R (R Z5045 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u104 Z1981 104),(R (R Z5794 u62 62) u126 126),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R Z2811 u56 56),Z7231,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4208,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1337 92),Z5216,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2216 43),(R Z6258 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3045 107),Z7427,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4647,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1516,Z5475,Z1516,Z1516⟩,⟨(R u45 Z2330 45),Z6815,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,Z7657,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z7771,(R u65 Z29 65)⟩,⟨(R u84 Z925 84),Z4738,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1573,Z5531,Z1573,Z1573⟩,⟨(R u104 Z2472 104),Z6899,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1115,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z1780,Z5699,Z1780,Z1780⟩,⟨(R u120 Z2659 120),Z7070,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z387,Z3890,Z387,Z387⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5101 u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2048,(R (R Z5841 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u120 Z2879 120),(R Z7295 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u92 Z610 92),Z4392,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1381 u28 28),Z5257,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2245 43),Z6430,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3211,Z7484,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4767 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1589,(R (R Z5575 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u113 Z2514 113),Z6941,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3735,Z276,Z276⟩,⟨Z1143,Z4973,Z1143,Z1143⟩,⟨Z1841,(R (R Z5741 u62 62) u126 126),Z1841,Z1841⟩,⟨(R u49 Z2693 49),(R Z7173 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),Z459,Z459⟩,⟨Z1279,(R Z5133 u78 78),Z1279,Z1279⟩,⟨(R u104 Z2093 104),Z5953,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2960,(R Z7334 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z694 u16 16),Z4512,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z5290 u62 62) u126 126),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u107 Z2278 107),Z6589,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3283 64),Z7564,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R (R Z4824 u62 62) u126 126),Z1065,Z1065⟩,⟨(R Z1619 u96 96),(R (R Z5623 u62 62) u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2532 49),Z6969,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3774,Z320,Z320⟩,⟨Z1159,(R Z5014 u96 96),Z1159,Z1159⟩,⟨(R u109 Z1924 109),(R Z5768 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2764 120),Z7194,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4148 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1315,(R Z5167 u78 78),Z1315,Z1315⟩,⟨Z2197,(R Z6170 u16 16),Z2197,Z2197⟩,⟨Z2999,Z7400,Z2999,Z2999⟩⟩,⟨⟨Z772,(R (R (R Z4584 u62 62) u96 96) u126 126),Z772,Z772⟩,⟨Z1493,Z5436,Z1493,Z1493⟩,⟨(R u109 Z2316 109),(R Z6764 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z7624,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3639,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1099,(R Z4865 u96 96),Z1099,Z1099⟩,⟨Z1731,(R Z5664 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2591 49),Z7012,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨Z1188,(R (R Z5056 u62 62) u126 126),Z1188,Z1188⟩,⟨(R u104 Z1985 104),(R (R Z5805 u62 62) u126 126),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 Z2818 120),Z7239,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4232,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1343,Z5223,Z1343,Z1343⟩,⟨(R u43 Z2225 43),Z6302,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3076 u28 28),Z7432,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4687 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1520,(R (R Z5492 u62 62) u126 126),Z1520,Z1520⟩,⟨(R u45 Z2336 45),Z6830,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3439,Z7669,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7697,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4702 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1530,(R (R Z5506 u62 62) u126 126),Z1530,Z1530⟩,⟨(R (R Z2381 u78 78) u126 126),Z6852,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3654,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1104,Z4880,Z1104,Z1104⟩,⟨Z1754,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2612 113),Z7032,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3858,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,(R Z5065 u78 78),Z1193,Z1193⟩,⟨(R Z2017 u40 40),Z5815,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2827,Z7260,Z2827,Z2827⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4246 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1348 92),Z5234,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2230 107),Z6329,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3099 u128 128),Z7453,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z7779,Z35⟩,⟨(R Z959 u20 20),(R Z4751 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1578,(R Z5544 u96 96),Z1578,Z1578⟩,⟨(R u49 Z2492 49),Z6910,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z249,Z3710,Z249,Z249⟩,⟨Z1128,Z4928,Z1128,Z1128⟩,⟨(R u43 Z1801 43),(R Z5709 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u120 Z2665 120),Z7086,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u104 Z397 104),(R Z3980 u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u84 Z1228 84),(R Z5107 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 Z2082 104),Z5851,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u49 Z2902 49),(R Z7305 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4462 u62 62) u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1387 92),(R Z5268 u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2250 43),Z6458,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3248,Z7503,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z4782 u62 62) u126 126),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1596,(R (R Z5586 u62 62) u126 126),Z1596,Z1596⟩,⟨(R u113 Z2519 113),Z6947,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3759,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,(R Z4981 u96 96),Z1148,Z1148⟩,⟨(R Z1859 u40 40),(R Z5753 u96 96),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7179 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨Z1287,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6042,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2976,(R Z7344 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),Z4542,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1455 92),(R (R Z5301 u62 62) u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2301 45),(R Z6715 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3324,Z7574,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1077,Z4838,Z1077,Z1077⟩,⟨Z1627,(R (R Z5641 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2553 113),Z6978,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨Z1165,(R (R Z5027 u62 62) u126 126),Z1165,Z1165⟩,⟨(R Z1964 u40 40),(R Z5776 u96 96),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2785 u126 126),Z7213,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,(R Z4168 u78 78),Z512,Z512⟩,⟨Z1326,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1326,Z1326⟩,⟨Z2203,(R Z6236 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3031 107),Z7416,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z808,Z4620,Z808,Z808⟩,⟨Z1501,Z5451,Z1501,Z1501⟩,⟨(R u109 Z2323 109),Z6784,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,Z7636,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z7710,(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R (R Z4722 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1550,Z5518,Z1550,Z1550⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6876,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R (R Z4892 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1771,(R (R Z5685 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R Z7053 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨Z1198,(R Z5070 u78 78),Z1198,Z1198⟩,⟨Z2022,Z5822,Z2022,Z2022⟩,⟨Z2833,Z7267,Z2833,Z2833⟩⟩,⟨⟨(R u92 Z594 92),Z4322,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1352,(R (R Z5245 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2238 107),Z6366,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3125 45),Z7458,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7792,(R u1 Z40 1)⟩,⟨(R u84 Z971 84),(R (R Z4758 u78 78) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1582,(R (R Z5557 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z6923 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3716,Z262,Z262⟩,⟨Z1135,Z4953,Z1135,Z1135⟩,⟨(R u107 Z1815 107),Z5722,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2671 120),Z7111,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4012 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1239 84),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2086 104),Z5856,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u113 Z2930 113),(R Z7312 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4476 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1392 92),(R Z5272 u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2270 107),Z6487,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3260 u128 128),Z7520,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4806,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1612,(R (R Z5606 u62 62) u126 126),Z1612,Z1612⟩,⟨(R u49 Z2524 49),Z6959,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3763,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1152,(R (R Z4989 u62 62) u126 126),Z1152,Z1152⟩,⟨(R u104 Z1874 104),(R Z5758 u96 96),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2725 113),(R Z7184 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,⟨Z1302,(R (R Z5151 u78 78) u96 96),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6066,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2988,(R Z7365 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z752,(R Z4560 u96 96),Z752,Z752⟩,⟨Z1467,Z5311,Z1467,Z1467⟩,⟨(R u45 Z2308 45),(R Z6732 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,Z7583,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z146,Z146⟩,⟨Z1091,Z4848,Z1091,Z1091⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5653 u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2557 113),Z6987,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3813,Z346,Z346⟩,⟨Z1172,(R (R Z5040 u62 62) u126 126),Z1172,Z1172⟩,⟨(R Z1969 u40 40),(R Z5787 u96 96),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2807,Z7227,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1334 92),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2212 43),(R Z6250 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z7423,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z4640,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1513,Z5463,Z1513,Z1513⟩,⟨(R u109 Z2327 109),Z6806,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,Z7653,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7725,(R u65 Z26 65)⟩,⟨(R u84 Z921 84),(R (R Z4730 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5527,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6890,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z4903 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1777,Z5695,Z1777,Z1777⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7059 u16 16),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨Z1204,(R Z5096 u78 78),Z1204,Z1204⟩,⟨Z2035,(R (R Z5835 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u120 Z2873 120),Z7288,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u92 Z605 92),Z4376,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1371,Z5252,Z1371,Z1371⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨(R u109 Z3150 109),Z7471,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4763 u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1586,(R (R Z5570 u62 62) u126 126),Z1586,Z1586⟩,⟨(R u113 Z2511 113),Z6934,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3722,Z269,Z269⟩,⟨Z1140,Z4966,Z1140,Z1140⟩,⟨Z1833,Z5735,Z1833,Z1833⟩,⟨Z2681,Z7140,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4042 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨(R u104 Z2090 104),Z5867,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2946,(R Z7324 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z688,Z4494,Z688,Z688⟩,⟨(R u92 (R u84 Z1441 84) 92),Z5282,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u107 Z2275 107),Z6586,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3270 64),Z7535,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1056,Z4815,Z1056,Z1056⟩,⟨Z1616,(R Z5611 u96 96),Z1616,Z1616⟩,⟨(R u49 Z2529 49),Z6966,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3769,Z308,Z308⟩,⟨Z1156,(R (R Z5010 u62 62) u126 126),Z1156,Z1156⟩,⟨(R u45 Z1892 45),(R Z5765 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2755 u56 56) u62 62),Z7190,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z501,(R Z4124 u78 78),Z501,Z501⟩,⟨Z1312,(R Z5157 u78 78),Z1312,Z1312⟩,⟨Z2176,Z6085,Z2176,Z2176⟩,⟨(R Z2995 u126 126),(R Z7370 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z758,(R (R (R Z4581 u62 62) u96 96) u126 126),Z758,Z758⟩,⟨Z1489,Z5432,Z1489,Z1489⟩,⟨(R u45 Z2312 45),Z6753,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1096,(R Z4860 u96 96),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5660,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),Z7005,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z350,Z3823,Z350,Z350⟩,⟨Z1185,(R (R Z5049 u62 62) u126 126),Z1185,Z1185⟩,⟨(R u104 Z1982 104),(R (R Z5800 u62 62) u126 126),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R Z2812 u56 56),Z7233,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4214 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1339,Z5219,Z1339,Z1339⟩,⟨(R u43 Z2219 43),(R Z6262 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3047,Z7429,Z3047,Z3047⟩⟩,⟨⟨(R Z828 u96 96),Z4648,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1517,(R (R Z5479 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2331 45),Z6820,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7658,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,Z7772,(R u65 Z30 65)⟩,⟨Z927,Z4739,Z927,Z927⟩,⟨Z1574,(R Z5532 u96 96),Z1574,Z1574⟩,⟨(R u104 Z2476 104),(R Z6901 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1123,(R Z4920 u78 78),Z1123,Z1123⟩,⟨Z1781,(R (R Z5700 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u120 Z2660 120),Z7071,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u104 Z388 104),Z3962,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5102 u78 78),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u104 Z2077 104),Z5842,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u120 (R u104 Z2882 104) 120),(R Z7296 u16 16),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨Z613,(R (R Z4414 u62 62) u126 126),Z613,Z613⟩,⟨(R Z1382 u28 28),(R Z5258 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2246 43),Z6434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3213 64),Z7490,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z4770,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1590,Z5576,Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z6942,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3737,Z283,Z283⟩,⟨Z1144,Z4976,Z1144,Z1144⟩,⟨Z1847,(R (R Z5745 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2694 49),(R Z7174 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,⟨Z1280,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1280,Z1280⟩,⟨(R u120 (R u104 Z2094 104) 120),Z5970,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2962,(R Z7335 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z695 u16 16),(R Z4514 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u84 Z1448 84) 92),Z5293,(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨Z2294,Z6590,Z2294,Z2294⟩,⟨(R u64 (R (R Z3285 u56 56) u62 62) 64),Z7567,(R u64 (R (R Z3285 u56 56) u62 62) 64),(R u64 (R (R Z3285 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1067,Z4825,Z1067,Z1067⟩,⟨(R Z1620 u96 96),Z5629,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2549 113),Z6971,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3793,Z328,Z328⟩,⟨Z1160,(R Z5015 u96 96),Z1160,Z1160⟩,⟨(R u109 Z1925 109),(R Z5769 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2772 120),Z7198,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4152 u78 78) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1316,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1316,Z1316⟩,⟨Z2199,(R Z6172 u16 16),Z2199,Z2199⟩,⟨(R u43 Z3005 43),Z7402,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z773,(R Z4588 u96 96),Z773,Z773⟩,⟨Z1494,Z5437,Z1494,Z1494⟩,⟨(R u109 Z2317 109),(R Z6767 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z7625,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z178,Z3641,Z178,Z178⟩,⟨Z1100,(R (R (R Z4866 u62 62) u96 96) u126 126),Z1100,Z1100⟩,⟨Z1742,(R Z5665 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2602 113),Z7018,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨Z1189,(R Z5058 u78 78),Z1189,Z1189⟩,⟨Z1988,Z5806,Z1988,Z1988⟩,⟨(R u120 Z2820 120),Z7240,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z559,Z4236,Z559,Z559⟩,⟨(R u92 Z1344 92),Z5224,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2226 107),Z6304,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3080,Z7435,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4688 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5496,Z1521,Z1521⟩,⟨(R u45 Z2338 45),Z6837,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z7679,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31040 ok31040)
