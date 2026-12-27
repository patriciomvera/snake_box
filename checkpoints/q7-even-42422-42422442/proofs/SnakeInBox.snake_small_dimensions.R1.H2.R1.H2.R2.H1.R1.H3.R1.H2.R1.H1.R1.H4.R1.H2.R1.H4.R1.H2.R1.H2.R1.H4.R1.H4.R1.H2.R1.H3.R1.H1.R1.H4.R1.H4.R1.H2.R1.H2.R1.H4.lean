import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s41944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 8560226089090658467876) (lf 57349)) (node (lf 11879637129) (lf 1144021520219095098) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 9150666034429723279432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 7231862344203410636812) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 3309881) (lf 1153035865225297962) (lf 13490004103)) (node (lf 16040419495) (lf 7379409281792660979736) (lf 16040419495) (lf 16040419495)) (node (lf 100344827885064449117683724) (lf 129756533358700) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 855771899660582926) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3342697) (lf 1062953972912341052) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7600896314765679738910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679955) (lf 17180647484) (lf 679955) (lf 679955)) (node (lf 141303419347121) (lf 1153018271562596372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627467) (lf 1143997876691820568) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 9150666024534118629430) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 765686707470549000) (lf 680011) (lf 680011)) (node (lf 141303956283577) (lf 130852622024764) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1335435) (lf 3358995) (lf 1153018272770555942) (lf 1335435)) (node (lf 1044936280432230564) (lf 1080971125838446656) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15503794375) (lf 9150666037728258162766) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 8560054939110678544396) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3293509) (lf 936845484885508144) (lf 13624500363)) (node (lf 925745) (lf 7084387477402337886232) (lf 925745) (lf 925745)) (node (lf 1062962225558880396) (lf 116009617293350) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897103) (lf 8707628892800135020558) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408773) (lf 3408249) (lf 1071984262045827132) (lf 14295408773)) (node (lf 66524279136281) (lf 9150485867354883948574) (lf 66524279136281) (lf 66524279136281)) (node (lf 972894631594852500) (lf 1099005866588143720) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662515) (lf 936838893184614436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 927831144039825438) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 7600977394952135344186) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 7674674271766769500168) (lf 761933) (lf 761933)) (node (lf 16846315707) (lf 1062977066146562152) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 8707908129171172032550) (lf 11074084997)) (node (lf 4093992997) (lf 1117002669690388552) (lf 4093992997) (lf 4093992997)) (node (lf 99135754491495030974873608) (lf 950349690724188172) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136904835915977) (lf 801717703512834060) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593097067773902854) (lf 3359055) (lf 8707908134668730171440) (lf 9961593097067773902854)) (node (lf 16308953267) (lf 7600959361861928157208) (lf 16308953267) (lf 16308953267)) (node (lf 131405532717199) (lf 140751649718314) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 1098956382189092878) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282224791) (lf 3383707) (lf 1153051259730493502) (lf 12282224791)) (node (lf 1515673) (lf 9372062969021915398174) (lf 1515673) (lf 1515673)) (node (lf 1777863) (lf 6051171642093026263048) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498644) (lf 936842191719497770) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12953329817) (lf 900819991971561526) (lf 12953329817) (lf 12953329817)) (node (lf 35738356260913) (lf 7600959383852160712768) (lf 35738356260913) (lf 35738356260913)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183)) (node (lf 141304358985975) (lf 7674611236765148987428) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 855777391849996330) (lf 10134560903)) (node (lf 11068316686594471133196) (lf 1117005970372755534) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 13893214411) (lf 1062965520066510862) (lf 13893214411) (lf 13893214411)) (node (lf 7449960523) (lf 8560226075896518934540) (lf 7449960523) (lf 7449960523))) (node (node (lf 5435924489) (lf 3490135) (lf 936849882932019256) (lf 5435924489)) (node (lf 101167016476820) (lf 9371900836136794882072) (lf 101167016476820) (lf 101167016476820)) (node (lf 7583965261) (lf 950367285863284792) (lf 7583965261) (lf 7583965261)) (node (lf 111225344864161882050265136) (lf 765699907515662356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7969822186296669536392) (lf 900809545872900120) (lf 1153055658985029712) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 7527172402059630149686) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 1044923083607834632) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 140749300826160) (lf 17114783975) (lf 17114783975))) (node (node (lf 1324114368157466630) (lf 900822190994817082) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 869299194036617376) (lf 9371900858127027437632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990819) (lf 1152999579327774732) (lf 1990819) (lf 1990819)) (node (lf 141304358904001) (lf 7674674287159932289060) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 8707908128071660404772) (lf 155655)) (node (lf 15637733513) (lf 900827140743299136) (lf 15637733513) (lf 15637733513)) (node (lf 117111478853765) (lf 8855365009061525962828) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8781388846397831544844) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 3277119) (lf 1153051258388316202) (lf 900803497552822404)) (node (lf 12819161231) (lf 8855148807692109463576) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323595) (lf 950352990869733412) (lf 130306155323595) (lf 130306155323595)) (node (lf 893029) (lf 1071944681774759950) (lf 893029) (lf 893029))) (node (node (lf 10182981044251920580612) (lf 3285391) (lf 936856480001851452) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 9371783745845017919518) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 1071972722542493758) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 1044916484390223892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805747853) (lf 819744752982736926) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705591) (lf 7527136375461634375738) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 8707628889501600137224) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 1044939577892864062) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3293461) (lf 855775192826740774) (lf 1089541)) (node (lf 1044936280432214152) (lf 1144021520621748288) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1646665) (lf 9372026969911710318676) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1153014972490792972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3375433) (lf 1098975073886765104) (lf 5167489035)) (node (lf 16174817457) (lf 7822257240352062128152) (lf 16174817457) (lf 16174817457)) (node (lf 61028331806791) (lf 1098994318696153126) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735787) (lf 8560081961807954444302) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 3506553) (lf 1099008059235991612) (lf 2080579607)) (node (lf 11511308769138242404376) (lf 8855355976573503766558) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 729159) (lf 140753864646772) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 140748495519780) (lf 2007157) (lf 2007157))) (node (node (lf 855771900802187414) (lf 1080953531370700830) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 105015911309471) (lf 9371864826031473524794) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248755921) (lf 1044909887320457224) (lf 17248755921) (lf 17248755921)) (node (lf 7852630077) (lf 1099008062188847212) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 792726996932493354) (lf 13221601413)) (node (lf 7315365931) (lf 927853686511222860) (lf 7315365931) (lf 7315365931)) (node (lf 128107132035269) (lf 950357387305697292) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 882782497342455820) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480967) (lf 3490127) (lf 9003074054247129382960) (lf 10671480967)) (node (lf 133603213631667) (lf 9371846792941266337816) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656526) (lf 950363986791481392) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9372026984762366017742) (lf 1153029266276384782) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31337759301653) (lf 3506559) (lf 1153035866970128452) (lf 31337759301653)) (node (lf 1531963) (lf 7600896327959819272246) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635)) (node (lf 8121147495) (lf 1098971778305130538) (lf 8121147495) (lf 8121147495))) (node (node (lf 417827) (lf 954870335600754742) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9371846814931498893376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1153035862943596552) (lf 1925349) (lf 1925349)) (node (lf 141304358887615) (lf 1153014974101405732) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 1062942977796046890) (lf 11208351879)) (node (lf 11879669927) (lf 1117009268907638868) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 950363984912433172) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225023082331226124) (lf 3490139) (lf 140749836877880) (lf 1225023082331226124)) (node (lf 134152365310100) (lf 6863008537417445982238) (lf 134152365310100) (lf 134152365310100)) (node (lf 14027448525) (lf 140751649833016) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 6272631656766815633428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595987) (lf 927825091356811288) (lf 1153052362060709992) (lf 2080595987)) (node (lf 1126004372998078618) (lf 9150485880549023481910) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 6272631650169745866760) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 1062947379332612146) (lf 2039929) (lf 2039929))) (node (node (lf 1368199) (lf 918841538850160698) (lf 1368199) (lf 1368199)) (node (lf 1153027619828400288) (lf 7600977402648716738632) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7852597349) (lf 738678309214519308) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 936838887815741476) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1153051257985663012) (lf 1204357)) (node (lf 12416491657) (lf 927847087293972544) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 9150539935839179931724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1153012773467504652) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3440961) (lf 1153019372953288752) (lf 9597722763)) (node (lf 1071961176731369638) (lf 7084369463003828371480) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130305886871693) (lf 90166329311268) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 7674584203072756809742) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220755) (lf 3441009) (lf 1098986069003108412) (lf 1220755)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1044951125986181200) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 1153051256911921172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10335977612) (lf 878304192522305566) (lf 10335977612) (lf 10335977612)) (node (lf 11732696719620923932726) (lf 9150449853951027707962) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056403) (lf 7674638242969750470664) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 936856485370658884) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 1062940778772791334) (lf 4630585349)) (node (lf 12550758539) (lf 927851479636181059) (lf 12550758539) (lf 12550758539)) (node (lf 57729259986953) (lf 950356287525617672) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 7010555458514021908492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758472331) (lf 3490121) (lf 8560172052492199690288) (lf 13758472331)) (node (lf 63225878470707) (lf 7379562404179991855128) (lf 63225878470707) (lf 63225878470707)) (node (lf 100948774286038799349235726) (lf 116009885728810) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 8707691943194918322190) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691241495) (lf 3375485) (lf 140753863868476) (lf 3691241495)) (node (lf 1515703) (lf 8855364983772758523934) (lf 1515703) (lf 1515703)) (node (lf 974931) (lf 6272523563778688778248) (lf 974931) (lf 974931)) (node (lf 8121131093) (lf 936839992696242214) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805829785) (lf 1144001175226703902) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 17181638864) (lf 140746615652360) (lf 17181638864) (lf 17181638864)) (node (lf 1711434935858593852) (lf 747687702123823140) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 8707655929791062081578) (lf 7231862348606289805445)) (node (lf 7315267621) (lf 1080976073842098252) (lf 7315267621) (lf 7315267621)) (node (lf 7969930299079227113608) (lf 950367282910494732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 1071933684510588940) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394254614662) (lf 3391829) (lf 882803388063383602) (lf 927828394254614662)) (node (lf 16443187379) (lf 9150503878454858579992) (lf 16443187379) (lf 16443187379)) (node (lf 44535523156041) (lf 1062965522348212272) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 9002947934765865107470) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560988180) (lf 878301993096364056) (lf 1153055658179723332) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 9371783759039157452854) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 666607515668217864) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 96767761154096) (lf 8523800631) (lf 8523800631))) (node (node (lf 1466531) (lf 1080971125167358006) (lf 1466531) (lf 1466531)) (node (lf 106115691389089) (lf 9150503900445091135552) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351)) (node (lf 1153061709118619886) (lf 7674638258362913259556) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1677795335) (lf 3277107) (lf 8560145027595900534826) (lf 1677795335)) (node (lf 12819243175) (lf 1117024662070427760) (lf 12819243175) (lf 12819243175)) (node (lf 59928551710789) (lf 116009483894820) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1153052355886694412) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3162467) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 31339772796967) (lf 7600878300367170224158) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 127557509644348) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 8707610881700160389140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302683) (lf 954852741401444376) (lf 1302683) (lf 1302683)) (node (lf 4362575931) (lf 9150503894947532996662) (lf 4362575931) (lf 4362575931)) (node (lf 16711885001) (lf 7674584199774221926408) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 936849888300892216) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282290311) (lf 954865386523361338) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 9371864833728054919240) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 936836692819181580) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1098968476816998436) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 6567833615037838524454) (lf 1204359)) (node (lf 15637881009) (lf 954870336271843392) (lf 15637881009) (lf 15637881009)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 765688906493804556) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3547567) (lf 8707691961886615994416) (lf 10403045515)) (node (lf 1071961176328683662) (lf 7822239225953552613400) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130305886822541) (lf 140751649669156) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 8707610878401625505806) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14295441557) (lf 3539313) (lf 1071971067906097212) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 7527172388865490616350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 1098994321514725456) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679219) (lf 828752502127525924) (lf 7852679219) (lf 7852679219))) (node (node (lf 34636696838159) (lf 900809546275553310) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200686117051) (lf 7822320309438543102010) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 1153018270757289992) (lf 2056347) (lf 2056347)) (node (lf 8523833403) (lf 1062963872007028816) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 8707718977986822127654) (lf 4630683653)) (node (lf 3288686629) (lf 1080973869248479267) (lf 3288686629) (lf 3288686629)) (node (lf 57729259970569) (lf 950363984107126792) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 8707655913298387664908) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 2080497675) (lf 3440973) (lf 8707800048277673082928) (lf 2080497675)) (node (lf 11289920813158002606098) (lf 8855301930079440338968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967755) (lf 1044951123436044330) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 936826793187835918) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282175639) (lf 3473789) (lf 8560226103384309628990) (lf 12282175639)) (node (lf 136901614297241) (lf 9150539910550412492830) (lf 136901614297241) (lf 136901614297241)) (node (lf 581655) (lf 7674476113383164837896) (lf 581655) (lf 581655)) (node (lf 136905641205973) (lf 828755800662409258) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953329823) (lf 878304194132918326) (lf 12953329823) (lf 12953329823)) (node (lf 17114325151) (lf 9150666026733141884986) (lf 17114325151) (lf 17114325151)) (node (lf 140751985574048) (lf 7674728314962298044424) (lf 140751985574048) (lf 140751985574048)) (node (lf 14093884496544902398014) (lf 6494019616045590200356) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 801734196187250730) (lf 2617368583)) (node (lf 4093943821) (lf 1117004870861127756) (lf 4093943821) (lf 4093943821)) (node (lf 8560262142083443753096) (lf 1098994316951322636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 8707718963693170966540) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288457225) (lf 3539285) (lf 7674728338052042227762) (lf 3288457225)) (node (lf 12416491669) (lf 9150512885654113337368) (lf 12416491669) (lf 12416491669)) (node (lf 5436465225) (lf 116010422599730) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 9003056021156922195982) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349897) (lf 878304192119652376) (lf 1153049061915164752) (lf 101715631349897)) (node (lf 105015911276699) (lf 7822284278442500816950) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 87970057519112) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 1044931881311469616) (lf 16712130791) (lf 16712130791))) (node (node (lf 1876133) (lf 864793393975787578) (lf 1876133) (lf 1876133)) (node (lf 106115288670369) (lf 9150512907644345892928) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990891) (lf 6493893502061884063756) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678910) (lf 9002803831672416895012) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4899151881) (lf 3506487) (lf 8560172049193664806954) (lf 4899151881)) (node (lf 16040583345) (lf 1144050657881211000) (lf 16040583345) (lf 16040583345)) (node (lf 59928820162573) (lf 116011631378500) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 765699907113009166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 3178857) (lf 1153051259327840312) (lf 10403094675)) (node (lf 31339772698647) (lf 9371765731446508404766) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 130856044576828) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 1153014973027663892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671579283) (lf 1080947480969371672) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9150512902146787754038) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 747672308961034248) (lf 761931) (lf 761931)) (node (lf 13872496543862660726840) (lf 107762877497404) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416508069) (lf 1080971125435793466) (lf 12416508069) (lf 12416508069)) (node (lf 46734143692805) (lf 9371873840927309676616) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 6493992581253686394892) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8707800041680603316260) (lf 155653)) (node (lf 15637815463) (lf 900825483422728227) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 9372026963314640552008) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 3391803) (lf 8707908131370195288106) (lf 10268778629)) (node (lf 12819193999) (lf 7526983234382605828120) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947084) (lf 129753110380639) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925805) (lf 936836692953399310) (lf 925805) (lf 925805))) (node (node (lf 46730922074131) (lf 3162479) (lf 1071961172301299772) (lf 46730922074131)) (node (lf 93696104703966975552176150) (lf 7822257243650597011486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 950367286265937982) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 8707691946493453205524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805797013) (lf 1144003925751349272) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956087) (lf 9372026953419035902006) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 7231889363602151653384) (lf 1007699) (lf 1007699)) (node (lf 9445854497302812360920) (lf 134151156957244) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597579) (lf 3178773) (lf 801731997163995174) (lf 1597579)) (node (lf 1044931881714614408) (lf 1116998271643877440) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490512007) (lf 9372026966613175435342) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 8707628891700623392780) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 1044931877553012784) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 7379535382582227583000) (lf 7583834161) (lf 7583834161)) (node (lf 1062963875027648652) (lf 1062940778772979750) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826572574799) (lf 792711603769704462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1745045) (lf 3424633) (lf 1099005860212703292) (lf 1745045)) (node (lf 66524816023577) (lf 9371846796239801221150) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098997070630109332) (lf 1071986467847127148) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880243) (lf 1044925284241702948) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 927848736225869854) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 7822338323837052616762) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 855758700152324104) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1071984265401319528) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3522847) (lf 1153051258119880742) (lf 13221568645)) (node (lf 2885984269) (lf 1117002671837872200) (lf 2885984269) (lf 2885984269)) (node (lf 99135754527527676485877768) (lf 950350790235832332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016103) (lf 828739301277106188) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671480971) (lf 3408207) (lf 8781695110963702595632) (lf 10671480971)) (node (lf 12550824083) (lf 7822320290746845429784) (lf 12550824083) (lf 12550824083)) (node (lf 131405532684431) (lf 950357389721616432) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 140747018305550) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159239) (lf 3408255) (lf 1153052359242137662) (lf 12282159239)) (node (lf 2039993) (lf 7084387493895012302902) (lf 2039993) (lf 2039993)) (node (lf 2023641) (lf 6272532570977943535624) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 1044928582776586282) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 7822320312737077985344) (lf 35738356228145) (lf 35738356228145)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187)) (node (lf 141304358985967) (lf 8560054952304818077732) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 882798990016872490) (lf 11208302727)) (node (lf 11068532859376584917004) (lf 1144027568137027662) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 15772262603) (lf 950352989795991572) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 8707800028486463782924) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436219405) (lf 3359067) (lf 1044936275599523896) (lf 5436219405)) (node (lf 134152768077988) (lf 9150666008041444212760) (lf 134152768077988) (lf 134152768077988)) (node (lf 7583965257) (lf 950373882933149752) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 792721505279934484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161576584) (lf 900803493190197272) (lf 8781713156148537688168) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 7600959378354602573878) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777877) (lf 1062937482117349384) (lf 1777877) (lf 1777877)) (node (lf 17114783927) (lf 97867272781874) (lf 17114783927) (lf 17114783927))) (node (node (lf 10847144912192639614982) (lf 900822184887869498) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231119024) (lf 9150666030031676768320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 6493920523659648335884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067201) (lf 8707691955289546227748) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1153049058962374692) (lf 77978150488493595035746308)) (node (lf 12416589989) (lf 918839888039215168) (lf 12416589989) (lf 12416589989)) (node (lf 125908377247941) (lf 9150512914241415659596) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1153011673955860492) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3350935) (lf 1153055656434892842) (lf 2885787659)) (node (lf 16040583335) (lf 9150296712871999160344) (lf 16040583335) (lf 16040583335)) (node (lf 114912724082829) (lf 950356289404665892) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 6272631653468280750094) (lf 893005) (lf 893005))) (node (node (lf 1243039678052057092) (lf 3342703) (lf 1044942872669356092) (lf 1243039678052057092)) (node (lf 135802102669491) (lf 7379562407478526738462) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 950373883738456132) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 1062930883168141332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 87971266199692) (lf 878301993499017246) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216705567) (lf 7600923351756606799930) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 1153014972222357512) (lf 1007643) (lf 1007643)) (node (lf 9445854497302006923448) (lf 1062953976402378814) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 872488965) (lf 3326229) (lf 882796790993616934) (lf 872488965)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9372063014101892137072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 6567833600744187363340) (lf 1908841) (lf 1908841))) (node (node (lf 106501) (lf 3408201) (lf 140749300006960) (lf 106501)) (node (lf 16174817457) (lf 8855274908481676066840) (lf 16174817457) (lf 16174817457)) (node (lf 61028331806735) (lf 950356289807319082) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090831) (lf 8707655914397899292686) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 3539321) (lf 140753326932028) (lf 3691192343)) (node (lf 1405189058262908952) (lf 9150503881753393463326) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 974937) (lf 5239505895649074839560) (lf 974937) (lf 974937)) (node (lf 66528306159701) (lf 765703206855852070) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 855771900802187406) (lf 1080971123556745246) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 140200551866551) (lf 7822347331036307374138) (lf 140200551866551) (lf 140200551866551)) (node (lf 14564335777) (lf 1062924286098374664) (lf 14564335777) (lf 14564335777)) (node (lf 1711434936395595868) (lf 140753327358060) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 7231916403891613597738) (lf 11074183301)) (node (lf 7315218445) (lf 954875282128011340) (lf 7315218445) (lf 7315218445)) (node (lf 114912455598217) (lf 950360685840629772) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 936825693676208140) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955783) (lf 3539279) (lf 1153051258790969392) (lf 113810124955783)) (node (lf 8929061901273685835922) (lf 7600977376260437671960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416623758) (lf 950367285326413872) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 8560226076996030562318) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 3539327) (lf 8707908145663846449220) (lf 31337759285257)) (node (lf 34638710399027) (lf 7822257256844736544822) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 8707502788712033533960) (lf 1728663) (lf 1728663)) (node (lf 8121147447) (lf 140748898172970) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351843) (lf 1080963973643681827) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 7600977398250670227520) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (node (lf 140204578889967) (lf 792723698397610020) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 1071950177185005610) (lf 13355835527)) (node (lf 12819243179) (lf 1144030864524427348) (lf 12819243179) (lf 12819243179)) (node (lf 8634004080183119200394) (lf 950373880517230612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 8781713105571002810380) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023082331226120) (lf 3539291) (lf 7674701319752812838968) (lf 1225023082331226120)) (node (lf 134152767963284) (lf 7084369466302363254814) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178595533) (lf 116011227922492) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363565) (lf 738671706776043540) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595979) (lf 927831143637172248) (lf 1153055660595642472) (lf 2080595979)) (node (lf 1126004372998013082) (lf 9371846809433940754486) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777865) (lf 6493992579054663139336) (lf 1777865) (lf 1777865)) (node (lf 66528440295481) (lf 1071954578587369522) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1892519) (lf 927843788759089210) (lf 1892519) (lf 1892519)) (node (lf 565315) (lf 7822338331533634011208) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 765699906978791436) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 1044925280483246116) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 6494019617145101828134) (lf 1335429)) (node (lf 15637880997) (lf 927847081589628992) (lf 15637880997) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 9371900864724097204300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 6494019602851450667020) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3473729) (lf 828759092486406192) (lf 10403029131)) (node (lf 1071953479747289230) (lf 7379517368183718068248) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323589) (lf 950363985986175012) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957302051044) (lf 8707601871202370748430) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14295408787) (lf 3457393) (lf 140750642249788) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8855301933377975222302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 1062965524495695952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 747687708834709540) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10738630796) (lf 864780749256523806) (lf 10738630796) (lf 10738630796)) (node (lf 106115691405495) (lf 9371810782835944980538) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 8560081958509419560968) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 1062957274937262148) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 1071947978161750054) (lf 2483134469)) (node (lf 15772115115) (lf 927851487487967304) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874309) (lf 950360685572194312) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044900) (lf 7231916387398939181068) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13758472325) (lf 3539273) (lf 8707746005082144538672) (lf 13758472325)) (node (lf 63225878437907) (lf 7527136356769936703512) (lf 63225878437907) (lf 63225878437907)) (node (lf 100949364644900102929465358) (lf 950363986388828202) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 9002839848374808018958) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893331) (lf 3391869) (lf 7674728344649111994430) (lf 10268893331)) (node (lf 12416639129) (lf 9150512888952648220702) (lf 12416639129) (lf 12416639129)) (node (lf 679959) (lf 6493884492663606050824) (lf 679959) (lf 679959)) (node (lf 7852564565) (lf 1062940782262845478) (lf 7852564565) (lf 7852564565))) (node (node (lf 12953329823) (lf 1144021518340046878) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 8855392020763685584954) (lf 12819292319) (lf 12819292319)) (node (lf 14497218720) (lf 7231979435594699227144) (lf 14497218720) (lf 14497218720)) (node (lf 1711431637323710524) (lf 7674593222366639472676) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1105927) (lf 3227943) (lf 8781442906086034505770) (lf 1105927)) (node (lf 4094042125) (lf 1117004865827602467) (lf 4094042125) (lf 4094042125)) (node (lf 8560226109437932765320) (lf 950373879980359692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712081641) (lf 1098955282677465100) (lf 16712081641) (lf 16712081641))) (node (node (lf 1006739465) (lf 3424597) (lf 1044932977064640562) (lf 1006739465)) (node (lf 12013838485) (lf 9371864807339775852568) (lf 12013838485) (lf 12013838485)) (node (lf 62127843434573) (lf 1071972721602969648) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 1153035863346249742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84628054252196339615170568) (lf 837753097467224088) (lf 8707908152260916215888) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 7379562420672666271798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004269683425430) (lf 7674512142180183867400) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7986798647) (lf 855780696961564720) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351717) (lf 1116999922186387510) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 9371864829330008408128) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887)) (node (lf 1153061709118619838) (lf 8560081973902582349860) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 4899020807) (lf 3309875) (lf 8707718980185845383210) (lf 4899020807)) (node (lf 11879637135) (lf 1144046255204073507) (lf 11879637135) (lf 11879637135)) (node (lf 42336231399437) (lf 116009886548010) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1153055654421626892) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3195235) (lf 8707800052675719594040) (lf 3422724115)) (node (lf 34638441930791) (lf 7822239229252087496734) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 129749620514876) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 6494019607249497178132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269907) (lf 954870333587488792) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 9371864823832450269238) (lf 4362575931) (lf 4362575931)) (node (lf 14564270233) (lf 8560027915313891016712) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164280) (lf 1062950677867495480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503646887) (lf 954870335869190202) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 7822347338732888768584) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1062937482385784844) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 140748494700580) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 792724797909237798) (lf 1335431)) (node (lf 15637815433) (lf 1080969471201902627) (lf 15637815433) (lf 15637815433)) (node (lf 5302198343) (lf 8855392031758801862734) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 7010528436916257636364) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3178821) (lf 1153022671488221232) (lf 11476787339)) (node (lf 1450033) (lf 8855256894083166552088) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 950352991003951142) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131957302001868) (lf 6494019603950962294798) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10268876933) (lf 3359091) (lf 1098992666072973372) (lf 10268876933)) (node (lf 1515577) (lf 7600959365160463040542) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 1098992666073096272) (lf 134704738771141) (lf 134704738771141)) (node (lf 111830139851395719213236274) (lf 90170691387428) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960965571011592206) (lf 900827138461597726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 8855337977568157040698) (lf 12953575607) (lf 12953575607)) (node (lf 137453047988378) (lf 801715504489578504) (lf 137453047988378) (lf 137453047988378)) (node (lf 17114816755) (lf 1071971071261786192) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 7674728331454972461094) (lf 4630814725)) (node (lf 4094042155) (lf 1080973872671359048) (lf 4094042155) (lf 4094042155)) (node (lf 57729796874249) (lf 950373879711924232) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860028488) (lf 8781442889593360089100) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5301723147) (lf 3457357) (lf 8781587024572645507120) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 9150449835259330035736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858300559) (lf 1062965521945559082) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 1044913185855340558) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546515) (lf 3506557) (lf 8707800055974254477374) (lf 10671546515)) (node (lf 1581241) (lf 9371900839435329765406) (lf 1581241) (lf 1581241)) (node (lf 974871) (lf 8707493781512778776584) (lf 974871) (lf 974871)) (node (lf 16712114405) (lf 93469226270762) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953329817) (lf 864791194952532022) (lf 12953329817) (lf 12953329817)) (node (lf 9371810785588751548574) (lf 9372026955618059157562) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877)) (node (lf 14093884496544365527102) (lf 6789167521225479897124) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 828755793951522858) (lf 4764852231)) (node (lf 7315365925) (lf 1144026468625399884) (lf 7315365925) (lf 7315365925)) (node (lf 1663051) (lf 140751649472524) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7674728317161321299980) (lf 1925227) (lf 1925227))) (node (node (lf 5435940873) (lf 3359063) (lf 8707908135768241799218) (lf 5435940873)) (node (lf 16443187365) (lf 9371873814539030609944) (lf 16443187365) (lf 16443187365)) (node (lf 7583965263) (lf 1062965522482430002) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 1153051256509267982) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6789122479188201341064) (lf 864780748853870616) (lf 8781713142954398154832) (lf 6789122479188201341064)) (node (lf 138001528610995) (lf 8855301946572114755638) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 855771899257929736) (lf 5973385241) (lf 5973385241)) (node (lf 16712130743) (lf 1062946279820984368) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368103) (lf 864793387533336634) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 9371873836529263165504) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 639588116927201292) (lf 1925315) (lf 1925315)) (node (lf 141304358969585) (lf 1153018272636338212) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205143286557491204) (lf 3178809) (lf 8707746001783609655338) (lf 9740205143286557491204)) (node (lf 16040468623) (lf 6715326495137909162008) (lf 16040468623) (lf 16040468623)) (node (lf 59928551661581) (lf 116012436684880) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 792721504877281294) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3211625) (lf 882809985133166652) (lf 12013707411)) (node (lf 34638307680295) (lf 7084387480700872769566) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 134154579509308) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856721) (lf 792714902304587796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579275) (lf 1080971123154092056) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 9371873831031705026614) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 7674593206973476683784) (lf 1007709) (lf 1007709)) (node (lf 13872496542763149099064) (lf 114359947362364) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11208532105) (lf 1116994973108994106) (lf 11208532105) (lf 11208532105)) (node (lf 55531042086981) (lf 8855392028460266979400) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 6789140486433576091660) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 8560172045895129923620) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8781587017975575740452) (lf 286725)) (node (lf 12416508041) (lf 900825489529700416) (lf 12416508041) (lf 12416508041)) (node (lf 125907840344261) (lf 9372062992111659581512) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8560027917512914272268) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3211583) (lf 1153049059365027882) (lf 13490004101)) (node (lf 16040583339) (lf 7600770210677578252312) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939107644646129676) (lf 130856044986478) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 1044923084010487822) (lf 7584194637) (lf 7584194637))) (node (node (lf 46730922074117) (lf 3211631) (lf 1098982770468175932) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 8855274911780210950174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 1044951124778221630) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 882786895388966932) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805797005) (lf 1143997876692082712) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956063) (lf 9372062982216054931510) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 7674611221371986198536) (lf 679963) (lf 679963)) (node (lf 9445854497302812360888) (lf 17181179964) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597587) (lf 3195157) (lf 828753594928267302) (lf 1597587)) (node (lf 1044936279761125512) (lf 1116999922857476160) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15503843527) (lf 9372062995410194464846) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 8781415867995595816972) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3293511) (lf 1062946276330930224) (lf 1155085)) (node (lf 1581233) (lf 7527109335172172431384) (lf 1581233) (lf 1581233)) (node (lf 1695823) (lf 1062965521677123622) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573222) (lf 7231916388498450808846) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408773) (lf 3449251) (lf 140753058463804) (lf 14295408773)) (node (lf 1405158271937331224) (lf 7600977379558972555294) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1098995421161226388) (lf 1099008065611399276) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 1062939682751217700) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014032031887) (lf 954870333990141982) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117023) (lf 8855355991966666555450) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 882780298319200264) (lf 1040479) (lf 1040479)) (node (lf 1144052310303654074) (lf 140753058922600) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 6567833617236861780010) (lf 10000375941)) (node (lf 7315218469) (lf 1144024264971190307) (lf 7315218469) (lf 7315218469)) (node (lf 99135754527527676485861384) (lf 950352989259120652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 7674674273965792755724) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124955787) (lf 3440975) (lf 1153049059767681072) (lf 113810124955787)) (node (lf 16308986035) (lf 8855337958876459368472) (lf 16308986035) (lf 16308986035)) (node (lf 1071971074416656582) (lf 950360688256548912) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911055) (lf 7674728318260832927758) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 8707800059272789360708) (lf 6715326495144419672198)) (node (lf 16711622809) (lf 7379535399074901999670) (lf 16711622809) (lf 16711622809)) (node (lf 1777815) (lf 6493893499862860808200) (lf 1777815) (lf 1777815)) (node (lf 8121147507) (lf 1062942981286101034) (lf 8121147507) (lf 8121147507))) (node (node (lf 319523) (lf 918841538581725238) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 8855337980866691924032) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 8781587002582412951560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985919) (lf 8707628904894762926116) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13355786375) (lf 3440941) (lf 936842186350624810) (lf 13355786375)) (node (lf 11068532865974057385996) (lf 1080980471888609364) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 13758980235) (lf 950356288330924052) (lf 13758980235) (lf 13758980235)) (node (lf 8255266859) (lf 8781587004781436207116) (lf 8255266859) (lf 8255266859))) (node (node (lf 5436219401) (lf 3391835) (lf 1062950674377441336) (lf 5436219401)) (node (lf 134152768077972) (lf 9372026936926361485336) (lf 134152768077972) (lf 134152768077972)) (node (lf 12396716465226540220488) (lf 1044951124375568440) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488242360368) (lf 87970862825492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822190145161560200) (lf 900827138058944536) (lf 1153051262549065832) (lf 7969822190145161560200)) (node (lf 855786745484361882) (lf 7822320307239519846454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 1071944681372106760) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 855781796473192498) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144912192639614982) (lf 900827140340645946) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231119008) (lf 9372026958916594040896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 666609714691473420) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 855774093315112996) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8781713118765142343716) (lf 1106053)) (node (lf 11879620745) (lf 918841539252813888) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 9371873843126332932172) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 747674507984289804) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3375425) (lf 801737494722134064) (lf 2885804043)) (node (lf 16040583311) (lf 9371657641756916432920) (lf 16040583311) (lf 16040583311)) (node (lf 130305886871749) (lf 90165524004900) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 6493992582353198022670) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243039678253408260) (lf 3375473) (lf 1062957271447273532) (lf 1243039678253408260)) (node (lf 105015642841255) (lf 7527136360068471586846) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327403610181) (lf 1062965523690389572) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464107210014928) (lf 140747420958740) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10738679956) (lf 837756396002107422) (lf 10738679956) (lf 10738679956)) (node (lf 69823216672799) (lf 7822284280641524072506) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 792708305234821128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854496202495295672) (lf 1071961175657136190) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 936839987327369254) (lf 1409359877)) (node (lf 3959775243) (lf 927851479636181027) (lf 3959775243) (lf 3959775243)) (node (lf 40136939708425) (lf 116009215262728) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 6789194529629104635916) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167489029) (lf 3424585) (lf 8707718983484380266544) (lf 5167489029)) (node (lf 1466419) (lf 9150422813661565763608) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 950357389318963242) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194347) (lf 9002803819577788989454) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080563219) (lf 3187075) (lf 1099009158747635772) (lf 2080563219)) (node (lf 1405189058732695576) (lf 9371864810638310735902) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 729111) (lf 720652915320127496) (lf 729111) (lf 729111)) (node (lf 7852679253) (lf 792724804620124198) (lf 7852679253) (lf 7852679253))) (node (node (lf 855771900802154638) (lf 1116982328389730334) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325087) (lf 8855364999165921312826) (lf 12819325087) (lf 12819325087)) (node (lf 17248755873) (lf 1071931485487333384) (lf 17248755873) (lf 17248755873)) (node (lf 1711434936395595836) (lf 1099009161700474990) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 7674638261661448142890) (lf 13221666949)) (node (lf 4094042149) (lf 954875284275494988) (lf 4094042149) (lf 4094042149)) (node (lf 128106595131529) (lf 116007872462860) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 1044912086343712780) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892706439) (lf 3211601) (lf 1153052358302613552) (lf 13892706439)) (node (lf 12416606373) (lf 7822338305145354944536) (lf 12416606373) (lf 12416606373)) (node (lf 1071970524325265550) (lf 950373882396278832) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946281) (lf 8707800029585975410702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428896601853558792) (lf 734173610880778264) (lf 8781713136357328388164) (lf 10330428896601853558792)) (node (lf 34638710399019) (lf 8855274924974350483510) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 1152999579059339272) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 801737501433020464) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 7822338327135587500096) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 9003056017858387312648) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 7010555471708161441828) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 1098971775351881770) (lf 7305658333200028598407)) (node (lf 11879669903) (lf 1144030866671910996) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 1062965520469164052) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 9003074034455920082956) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331209736) (lf 3318163) (lf 7674728341350577111096) (lf 1225023082331209736)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 116011630624828) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 8707601874500905631764) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 927825091357073432) (lf 1153052362329145452) (lf 3959676955)) (node (lf 1126002723126591642) (lf 7822338321638029361206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2040025) (lf 738665109706276872) (lf 2040025) (lf 2040025)) (node (lf 66528306077753) (lf 101165807665208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282290311) (lf 927848738104918074) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 8855355999663247949896) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 792721504743063564) (lf 7047258149) (lf 7047258149)) (node (lf 1157564758855909568) (lf 1062939679261163556) (lf 1157564758855909568) (lf 1157564758855909568))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 765703200144965670) (lf 1597573)) (node (lf 15637717129) (lf 927848738507571264) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 9150666036628746534988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 6567806579146423091212) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3506497) (lf 7674674293757002055728) (lf 11476770955)) (node (lf 1071961176731369614) (lf 7527091320773662916632) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724033677) (lf 950373881590972452) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 1153011674090078222) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268876933) (lf 3482023) (lf 1044949469739221052) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 9150449838557864919070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1062963868517261392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 765702107344224292) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 7527172404258653405242) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 8707655911099364409352) (lf 2056395) (lf 2056395)) (node (lf 1007675) (lf 1071964474192019524) (lf 1007675) (lf 1007675)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 1098969576328626214) (lf 4630618117)) (node (lf 15771984011) (lf 954873083104755784) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 74772361216008) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7674638245168773726220) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112159649513604) (lf 3375437) (lf 1153029268558086192) (lf 112159649513604)) (node (lf 11289668611578869858322) (lf 7600923333064909127704) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929432590) (lf 950367284923760682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 855761998687207438) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 3416479) (lf 8560172060188781084734) (lf 10671562903)) (node (lf 16711622839) (lf 9371873817837565493278) (lf 16711622839) (lf 16711622839)) (node (lf 778263) (lf 630578718649188360) (lf 778263) (lf 778263)) (node (lf 16712114419) (lf 792727003643379754) (lf 16712114419) (lf 16712114419))) (node (node (lf 1319071) (lf 837769590141796387) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 9150539925943575281722) (lf 17114325175) (lf 17114325175)) (node (lf 17181638816) (lf 7674701293364533772296) (lf 17181638816) (lf 17181638816)) (node (lf 2089087) (lf 8707610890496253411364) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 9002803834970951778346) (lf 1006706695)) (node (lf 7315365937) (lf 1117004868713644108) (lf 7315365937) (lf 7315365937)) (node (lf 8560262138234951729288) (lf 1044951121422778380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 140746884087820) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288457229) (lf 3473749) (lf 1062947375842558002) (lf 3288457229)) (node (lf 16443138213) (lf 7822347312344609701912) (lf 16443138213) (lf 16443138213)) (node (lf 5436465229) (lf 1098994319367241776) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913457) (lf 8707908115977032499214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988168) (lf 837759151089598488) (lf 8781695128555888640080) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 7527136373262611120182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 765699906710355976) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 882802294725836848) (lf 16712130803) (lf 16712130803))) (node (node (lf 1315106069256880132) (lf 1144021519950659638) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744817) (lf 7822347334334842257472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547)) (node (lf 1153061709118554302) (lf 8707655926492527198244) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1677795333) (lf 3359031) (lf 1153025969620500522) (lf 1677795333)) (node (lf 16040468647) (lf 1144046257687216240) (lf 16040468647) (lf 16040468647)) (node (lf 59928820162629) (lf 116010289201200) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 6493920524759159963662) (lf 16846250155) (lf 16846250155))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 8707908139066776682552) (lf 82814444134824463330082835)) (node (lf 34638441930775) (lf 8855256897381701435422) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178579145) (lf 129756532932668) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363505) (lf 765693304540315668) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269899) (lf 1080947480969109528) (lf 1269899) (lf 1269899)) (node (lf 499771) (lf 7822347328837284118582) (lf 499771) (lf 499771)) (node (lf 16711884953) (lf 8707601867903835865096) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466033208) (lf 140749837697080) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15503515783) (lf 1080966172666970147) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 8855365006862502707272) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 140748226920460) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 7674701308757696561188) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 7674638259462424887334) (lf 1597575)) (node (lf 15637880969) (lf 1080969474624847936) (lf 15637880969) (lf 15637880969)) (node (lf 98531217785703672605851654) (lf 9150539936938691559502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 7231889365801174908940) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3195205) (lf 855780690384879664) (lf 13624270987)) (node (lf 532529) (lf 9150404799263056248856) (lf 532529) (lf 532529)) (node (lf 936861435992506508) (lf 950356289538883622) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 765690006005432334) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 3252619) (lf 140751447654460) (lf 14295441557)) (node (lf 35737953558553) (lf 7822320294045380313118) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 1062977069569114216) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 855774099891798052) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 918823944785068062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 9150485882748046737466) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 7674647250169005228040) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 1098992669026058320) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 8707745999584586399782) (lf 9463472261)) (node (lf 3288686605) (lf 1080973869248479299) (lf 3288686605) (lf 3288686605)) (node (lf 99135754527527676485877828) (lf 1062965519663857672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 9002803818478277361676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080497671) (lf 3490125) (lf 9002947953457562779696) (lf 2080497671)) (node (lf 12550856883) (lf 9371810764144247308312) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 1071972721200316458) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 1062927584633257998) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159251) (lf 3539325) (lf 8781587032269226901566) (lf 12282159251)) (node (lf 12953526425) (lf 9150666011339979096094) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038938879508502) (lf 1152998479547695112) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114389) (lf 855777398426681386) (lf 16712114389) (lf 16712114389))) (node (node (lf 1319065) (lf 878307492667850806) (lf 1319065) (lf 1319065)) (node (lf 1581121) (lf 9372062984415078187066) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 9002893888271801679880) (lf 942181) (lf 942181)) (node (lf 14093884494345342271550) (lf 765702100633337892) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 8707691958588081111082) (lf 4765048839)) (node (lf 7315169293) (lf 954876383787122766) (lf 7315169293) (lf 7315169293)) (node (lf 5302231115) (lf 950352989393338382) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 8707745985290935238668) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219407) (lf 3408215) (lf 855785088431390776) (lf 5436219407)) (node (lf 16443187349) (lf 8855392002071987912728) (lf 16443187349) (lf 16443187349)) (node (lf 62127843418185) (lf 116010825252920) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 1153052356020912142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969714099905612644488) (lf 878307490654584856) (lf 1153051260938453072) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 9150449851752004452406) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 882793497022201864) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 1071953479075741744) (lf 17114783987) (lf 17114783987))) (node (node (lf 1324087979878400006) (lf 878307492936286266) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 141300197695649) (lf 8855392024062220468288) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925283) (lf 7674485122781442850828) (lf 1925283) (lf 1925283)) (node (lf 17249067257) (lf 801730897652367396) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 10268778631) (lf 3211577) (lf 8560226092389193351210) (lf 10268778631)) (node (lf 12819194023) (lf 6862900447727854010392) (lf 12819194023) (lf 12819194023)) (node (lf 100344827939109294114947140) (lf 127557510103144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 828750301896310798) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013756563) (lf 3260777) (lf 936853181466918972) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 7379535385880762466334) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696403) (lf 17180549180) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 7674638249566820237332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550660251) (lf 1116982327987077144) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 8855392018564662329398) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 8707610875103090622472) (lf 761883) (lf 761883)) (node (lf 141303956300021) (lf 127554087092284) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637733541) (lf 1116999922454822970) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 9150539933640156676168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 738667308729532428) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 8707745998485074772004) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 1153035864822644772) (lf 90119)) (node (lf 15637880999) (lf 900825483422752832) (lf 15637880999) (lf 15637880999)) (node (lf 112713432342661) (lf 7822347340931912024140) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 8707601870102859120652) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490135177) (lf 3244351) (lf 8781713122063677227050) (lf 13490135177)) (node (lf 16040419471) (lf 7822131139562495524888) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114897932) (lf 17181597856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 1062937482520002574) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243006692703223812) (lf 3244399) (lf 140750239547452) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 9150422816960100646942) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 1062965523287736382) (lf 1990867) (lf 1990867)) (node (lf 141303419314353) (lf 936830091722719252) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094669) (lf 1144021517937393688) (lf 10403094669) (lf 10403094669)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 8560054936911655288840) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812229816) (lf 936853186835775550) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 8707691956389057855526) (lf 7158066364012550996100)) (node (lf 1044936280432230536) (lf 1144019869408149568) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893165191) (lf 9150666041026793046100) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 9002776796880513089548) (lf 16040911015) (lf 16040911015))) (node (node (lf 106507) (lf 3342663) (lf 1071953475719888944) (lf 106507)) (node (lf 1974449) (lf 7600896311467144855576) (lf 1974449) (lf 1974449)) (node (lf 61028331806795) (lf 1062940778773078054) (lf 61028331806795) (lf 61028331806795)) (node (lf 13503521126143666995278) (lf 7674638246268285353998) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1237015) (lf 3473785) (lf 1071986461069115452) (lf 1237015)) (node (lf 1405189058732695606) (lf 7822338308443889827870) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778329) (lf 140753327775852) (lf 778329) (lf 778329)) (node (lf 9224480056519836713138) (lf 1071946882005975076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720663361889681550) (lf 1080950779503992862) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325111) (lf 9150503897146556252218) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 936823494652952584) (lf 778271) (lf 778271)) (node (lf 8255348797) (lf 1071986464424575084) (lf 8255348797) (lf 8255348797)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 6789194546121779052586) (lf 11074117765)) (node (lf 4093992973) (lf 1144024269602144328) (lf 4093992973) (lf 4093992973)) (node (lf 119311039013061) (lf 950356287794053132) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803301) (lf 855760899175579660) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706443) (lf 3457359) (lf 8781713125362212110384) (lf 13892706443)) (node (lf 102816619585683) (lf 9150485864056349065240) (lf 102816619585683) (lf 102816619585683)) (node (lf 936862535504150670) (lf 116010288382000) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 8707745986390446866446) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 3473791) (lf 9002947964452679057476) (lf 1253401)) (node (lf 16711688377) (lf 7527109351664846848054) (lf 16711688377) (lf 16711688377)) (node (lf 1728711) (lf 639585917903945736) (lf 1728711) (lf 1728711)) (node (lf 8523817079) (lf 1071950180540858410) (lf 8523817079) (lf 8523817079))) (node (node (lf 352291) (lf 927848737836482614) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 9150485886046581620800) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 9002947931467330224136) (lf 1892581) (lf 1892581)) (node (lf 141304358953151) (lf 8781415881189735350308) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 1044928579018129450) (lf 10134610055)) (node (lf 11068532865974057336844) (lf 1117009266760155220) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 15772278987) (lf 116008409333780) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 9002947933666353479692) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080049508360) (lf 3440987) (lf 1071957873766400056) (lf 1225023080049508360)) (node (lf 1098979476094877844) (lf 9372062965723380514840) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 114912858317001) (lf 1062965522885083192) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312604388730732592) (lf 1062937482922655764) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 918841536568459288) (lf 9003083092232709718120) (lf 1269787)) (node (lf 1126004372998078634) (lf 8855337975369133785142) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885013) (lf 140748226887688) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 936846589766008882) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1499303) (lf 918836589504331834) (lf 1499303) (lf 1499303)) (node (lf 1153027620231053472) (lf 9372062987713613070400) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (node (lf 141303956250817) (lf 882795691481989156) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 9003074047650059616292) (lf 1138821)) (node (lf 15637815461) (lf 927847081589604387) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172896167502018) (lf 8855392030659290234956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 7674593209172499939340) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033287691) (lf 3408193) (lf 8707664940288851722288) (lf 5033287691)) (node (lf 855780697633505422) (lf 6863008534118911098904) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 112713566560397) (lf 116009483075620) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 738668408241160206) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876947) (lf 3408241) (lf 1071964470836232252) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 7600923336363444011038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995510293) (lf 140751649931332) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014896) (lf 8707745989688981749780) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10738679948) (lf 837759151492251678) (lf 10738679948) (lf 10738679948)) (node (lf 11732417495893935570974) (lf 8855301948771138011194) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1728715) (lf 7231916385199915925512) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 140750240350270) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 1044926379994873894) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 927851485340483656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874311) (lf 950352988990685192) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 792710504258076684) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 630797) (lf 3457353) (lf 7674728336952530599984) (lf 630797)) (node (lf 32439284424723) (lf 9371783742546483036184) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929465414) (lf 950360687853895722) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 828740400788733966) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563207) (lf 3219847) (lf 140753461166140) (lf 2080563207)) (node (lf 12953526455) (lf 7822347315643144585246) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 6051162634893771505672) (lf 680007) (lf 680007)) (node (lf 8121131109) (lf 91270203015206) (lf 8121131109) (lf 8121131109))) (node (node (lf 855771350710796430) (lf 1116999920575774750) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 9150512904345811009594) (lf 17114325179) (lf 17114325179)) (node (lf 17248690337) (lf 1098953083654209544) (lf 17248690337) (lf 17248690337)) (node (lf 1711434936395464764) (lf 140753864228980) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8560081977201117233194) (lf 13221798021)) (node (lf 3288637453) (lf 1080976071694614604) (lf 3288637453) (lf 3288637453)) (node (lf 8560262142083443769540) (lf 950363984375562252) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 1062926485121630220) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892837519) (lf 3375445) (lf 1153055656837546032) (lf 13892837519)) (node (lf 12416606357) (lf 8855355973274968883224) (lf 12416606357) (lf 12416606357)) (node (lf 1712209) (lf 1044951123838697520) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 8781587005880947834894) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 878288798956634136) (lf 1153051260133146692) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 9150422830154240180278) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 6493920521460625080328) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 828759099197292592) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400995) (lf 1080963973643788342) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 8855355995265201438784) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 8781713103371979554824) (lf 1876131) (lf 1876131)) (node (lf 140204310388927) (lf 7231916400593078714404) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3227955) (lf 140748897353770) (lf 1122313)) (node (lf 16040468651) (lf 1117024659922944112) (lf 16040468651) (lf 16040468651)) (node (lf 44535388921925) (lf 140751649538068) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 1153051256375050252) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3514795) (lf 8707746009480191049784) (lf 1204243)) (node (lf 34638441930803) (lf 7527091324072197799966) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 116012436029500) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 747678906030800916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3959644171) (lf 927848735823216664) (lf 1153055660864077932) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 8855355989767643299894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777817) (lf 7231862342004387381256) (lf 1777817) (lf 1777817)) (node (lf 66527500640313) (lf 855785095008075832) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15503646887) (lf 954865381221548067) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 9150503904843137646664) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 87970325954572) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 1071946878650122276) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 8707628905994274553894) (lf 1138823)) (node (lf 12416589961) (lf 954868685058244672) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 9372026965513663807564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 6789167508031340363788) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3522881) (lf 8560118009296671146032) (lf 13624254603)) (node (lf 1071961176731336846) (lf 7600878297068635340824) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306155323533) (lf 1062965521542905892) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957302051020) (lf 747675607495917582) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1253525) (lf 3506545) (lf 1062963868517138492) (lf 1253525)) (node (lf 9076653869361651826838) (lf 9371810767442782191646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 1071972723750453328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 792723705108496420) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 34636696870927) (lf 900806791724818462) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115691405471) (lf 7600959380553625829434) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 9002803816279254106120) (lf 1663131) (lf 1663131)) (node (lf 8523833459) (lf 1044949473497514064) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 140748628918310) (lf 2483200005)) (node (lf 1053944578863022218) (lf 954873085252239432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933166948361) (lf 116007604027400) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 8560081960708442816524) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 3391821) (lf 8560226095687728234544) (lf 1171471)) (node (lf 11289920815357227327522) (lf 7822284261949826400280) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644899552838074382) (lf 950373881993625642) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 882783596854083598) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893319) (lf 3441021) (lf 8707746012778725933118) (lf 10268893319)) (node (lf 16711622839) (lf 8855392005370522796062) (lf 16711622839) (lf 16711622839)) (node (lf 974919) (lf 7231754255613330292744) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 801734202898137130) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805829785) (lf 837769597188259894) (lf 10805829785) (lf 10805829785)) (node (lf 140200551833759) (lf 9371900854828492554298) (lf 140200551833759) (lf 140200551833759)) (node (lf 17181573280) (lf 8560145008904202862600) (lf 17181573280) (lf 17181573280)) (node (lf 14093884496544902529118) (lf 1153012775078117412) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 1153018273038991402) (lf 2617319431)) (node (lf 7315267597) (lf 1117004865827602499) (lf 7315267597) (lf 7315267597)) (node (lf 8560262142083443769480) (lf 1062965519932293132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016073) (lf 7674701295563557027852) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435940877) (lf 3490133) (lf 140749434224690) (lf 5435940877)) (node (lf 16443138197) (lf 8855364980474223640600) (lf 16443138197) (lf 16443138197)) (node (lf 62127843434569) (lf 140751649767472) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 8781695092272004923406) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560971784) (lf 837753098071392280) (lf 9003056057440805912656) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 7600923349557583544374) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 792721504474628104) (lf 5973385289) (lf 5973385289)) (node (lf 17114800375) (lf 936845490254381104) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351813) (lf 864793387331960867) (lf 1351813) (lf 1351813)) (node (lf 141300197744801) (lf 8855365002464456196160) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892515) (lf 6272532573176966791180) (lf 1892515) (lf 1892515)) (node (lf 1153061708850118846) (lf 8781442902787499622436) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 4899020805) (lf 3424567) (lf 7674728333653995716650) (lf 4899020805)) (node (lf 12819243151) (lf 1144046259834699888) (lf 12819243151) (lf 12819243151)) (node (lf 44535388872717) (lf 14161281084) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 738678309348737038) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3342691) (lf 8781713129760258621496) (lf 10134659219)) (node (lf 65425170178103) (lf 9150404802561591132190) (lf 65425170178103) (lf 65425170178103)) (node (lf 16174948557) (lf 129749620613180) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 8707628896098669903892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1532059) (lf 1080953530968047640) (lf 1532059) (lf 1532059)) (node (lf 532541) (lf 8855364996966898057270) (lf 532541) (lf 532541)) (node (lf 778333) (lf 1153011673687425032) (lf 778333) (lf 778333)) (node (lf 113643491687329514818043960) (lf 104464342564924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11879637157) (lf 1080966176089964602) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 9150512912042392404040) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 8707718976887310499876) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 8707655927592038826022) (lf 1204363)) (node (lf 828759099600830600) (lf 1080969471201927232) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893181639) (lf 9371900865823608832078) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 7674611223571009454092) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3260741) (lf 882802288551755824) (lf 11476885643)) (node (lf 7583834161) (lf 9371765728147973521432) (lf 7583834161) (lf 7583834161)) (node (lf 1062963875027697804) (lf 950360687585460262) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856929871) (lf 7674611224670521081870) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220741) (lf 3375481) (lf 1062977062656868412) (lf 1220741)) (node (lf 66524816023607) (lf 8855337962174994251806) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098997070630109380) (lf 1071984268823871592) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 882795697656070180) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399822) (lf 918841536971112478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 9371846811632964010042) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 828737102253850632) (lf 761941) (lf 761941)) (node (lf 17114816699) (lf 140751448309840) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 8707800042780114944038) (lf 10000343173)) (node (lf 7315267627) (lf 1080973874818842696) (lf 7315267627) (lf 7315267627)) (node (lf 99135164195684672269221896) (lf 950337596096102412) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 1153018271025725452) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 3539277) (lf 1153035865627951152) (lf 5301854223)) (node (lf 12282388627) (lf 7527172385566955733016) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 1098994318964588586) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1071934784022216718) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 3359103) (lf 8781713133058793504830) (lf 10671546503)) (node (lf 16711688377) (lf 9372026940224896368670) (lf 16711688377) (lf 16711688377)) (node (lf 1777875) (lf 720654014831771656) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 882798996190953514) (lf 16443547861) (lf 16443547861))) (node (node (lf 1581217) (lf 900819985864507427) (lf 1581217) (lf 1581217)) (node (lf 35738356260921) (lf 7527172407557188288576) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 1153029265873731592) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 7010528450110397169700) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 1153022671085568042) (lf 9597689991)) (node (lf 7315365901) (lf 1080977173353726030) (lf 7315365901) (lf 7315365901)) (node (lf 7181279307) (lf 116008006680590) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 1153029266142167052) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288440841) (lf 3424599) (lf 882806686598266936) (lf 3288440841)) (node (lf 16443023509) (lf 9150539907251877609496) (lf 16443023509) (lf 16443023509)) (node (lf 5436448841) (lf 950363987328352312) (lf 5436448841) (lf 5436448841)) (node (lf 62129454063665) (lf 1153055654555844622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576596) (lf 900803493189935128) (lf 1153052360450097232) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 9371810780636921724982) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 936836692550746120) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 1098975076840013872) (lf 16577880247) (lf 16577880247))) (node (node (lf 1324114369164140578) (lf 900822184887795747) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 141300197630113) (lf 9150539929242110165056) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990851) (lf 8707502790911056789516) (lf 1990851) (lf 1990851)) (node (lf 17249067249) (lf 828752495416639524) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 110511187370119) (lf 3277113) (lf 8707800044979138199594) (lf 110511187370119)) (node (lf 11476983951) (lf 7084261376612771282968) (lf 11476983951) (lf 11476983951)) (node (lf 100344237589254090412032012) (lf 129753110380627) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893035) (lf 87970460172302) (lf 893035) (lf 893035))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 1044939574134423612) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 7527109338470707314718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942163) (lf 17181597756) (lf 942163) (lf 942163)) (node (lf 141303419347153) (lf 8707655917696434176020) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550627475) (lf 1116999920173121560) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 9371900852629469298742) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007711) (lf 6494019600652427411464) (lf 1007711) (lf 1007711)) (node (lf 141303956283625) (lf 129753110380604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416589991) (lf 1144016570873266234) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 9371900862525073948744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 7010501415318493364236) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 1153029267752779812) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p41944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc4424c3ba3de000c6b883632445221661d8885242636e469c48a191da22826dcc0031ae209646d34885a44a19b444280031ae2070c134826f04da35ec6e28d490c32016490086950bca18146dc803b03aa0784914c8f7108948960018d71244736141208da6a42712442cd52118842115a906c48f0b3547ce30b8636a3df07440018d711b4e0964120825b1a7236146e191db812a47ba8d4c423004d354e1f5851107fd105e30180031ae200a401d8037006636e46a98d3907de147420b48859b22000c6b8886b849a369a3fdc5650aa51e3602691a88f0b1e142a1878c8303199c349417f830205fc01347f58cc637123f7c7ef00151fce0bf83688fe3071417882b688b31fcc00540058c0e1a4a001c4591b22484c22c8d910396369c129823b04aa34e46c28dc3012a19b411b8349244636e400183eb000a371c16f82db05aa354c6d08d9d078a072407987f11af609f413f8db51a920bbc15a886d10e21fd43fd88850ff20e3c05c80bd00151fc60e482f1056a21b43fa8851244a077c6da8619241900166d384591b2209546e1823b1b0a19b40e582531a72025411b8349244636e400180051b4207e410982cd05b235ec2298d9d1aa607148f99210800b30ec04a866d039608dc1a48047000a1fc4427886b23b636741b1836105860d5c6da92251af607a4013922787e6166a912c1c505e6077c0ee861900b237141438d48a4431b5431951db83921c6491082b6800b19b49118db90bea476a001c003000a00e46a982df05a60b646e38d9d1b4217d438c82bb10d61fc48edc8f90d26372436586eb0df237146e0876d23b5488e24c8698a4430bbc1788db504fa35ea90fc6750b3548769028698a43719a434c521987de105e24c8416a42f0fac2fa851108014856246859aa4231c640799210a427181c6e182551b4d484608582bb1046483e496886a906f0554404c809106d48361428dc4a41701ac2a9520987de105a47bc92d109d1fde3fb88529007171440188f6a40f1a44902c6690cd6166a8fec143062d47e6428885d925e217222cc1f708b2369a8f2c0f3056911668fc8db508b2371c8f2834b23f9480e0bb8368a3cb35ec1058da123f236d417984591b8e07148f28d53041e0b546e08d9d0c2e03cc90151f9a3f2369a901c2b510da1fd442881dea3f309ac6c284591b8e0b546ce834f1af607141058da105e247946a980f3056a21b43fa8851041e370430b91f8a4031c046e451ff90d624b443d51fd85aa367222ccd7b08b247f41078dc0a3fb082c6d082f31b6a369c0e286170f52370c6e486070e021a4c32d866d1b0a09dc6a4808d23b221443fa885d06ea08ba8fdc3ef009e183420951f9a3b209dc6a451f787d600e420051f58bb21a4a8f9c50b0a2236e48f8c3ef009e183420a51ef8cda08da22ccd7b038a47946a9820b1b42083c6e085e90eda185c22c850b0a2236e41f7804f0c1a1054214863723de23e222ccd7b041e370430b820b1b421db42f4872923ca354c61d91f11b720fbc027860d08b218dc21484150ac6148a22cc1c511f223ec3f887f5109e209422c800123e547c61078dc10c2e082c6d0876d0bd207148f28d53007247c4365863311f223ec3f887f5109e209422c91f38012042a8f8d1e51aa600e41078dc10c2e082c6d0876d038a47bc1f585e9113623e4200863308da1a0434b8dc2905307140ef47ff8ffe20a28f7c7f1109e077a42dc92d10b547b63368692a3d719b434a51e5841636848f28dc30c0e07dc10782d305be35ec6e08da71b3a371c0e2861705e21c646e487010d2619b46c2834f03be0adc8f4c85123cf24bc43651e5a3ca34e40c48d5ea3cb097c6d351e38a8a0c5a8f0d1a30321477e2b28522a3bb19dc0508236a3b7184c319469b8ac616ca34bc6970b921a6a8ecc1c700b207828ebc81523ab250441c51d38a7a20f449288dea3a32cf405f8c20a39f473c8e88bed09aa2fd28e8c4e109b62fa28e7c4e309be136460451cd80ae185c0f051cb82ea4726050859aa38f1c842fe8740a38b06fc19d83e8a38702742cd51c1879a46fe49189251121201e2d685ab0fa216542624805924e24a44028807115e20d4221853902a546f648a88aea37700740068609082946e628185630aa546de2b687e50b6946d62748461098d46ce0b881a6989f313c2a95097a12e1b7c36e90f4a12f425c36c9098a363469436451af86da46b63d187a10bc546ae0bd802688b3185c0f1445388b2150422951a987de14743048416a34f0fbc24a860d0246105a8d2c6710cde166a2b9c57302c1468e0b98175004d18ee49a88d08c7318ec2dd8638a343117423f519f88d213328cec1cb039a0892464c8071191466e1dc8bb6a3330d0408e81608a6b14ec29a87b8a32f107c23084e7098d46562769193883e132a8c8c41f09da131a8c7c79f0fa9463627985b0a317118424d5189850e0daa8c3c5a70ac204a419181a1230b05548c1c839128220b28c0c5a702da1e640cf88cd8f72059642088ef1291056e0b2854502b50d9e44e892f11990d961b3859906c945fe30986630d4d45f62fe8658a2f705f40d451798ac20c843ba5177870238028bac6d30d9e447a2bbc34102c1149e27e85270aee145a8b9c17103513806098819c9a6f024c04b859a805700ac019802f1a6d00ae700802b1add45c62f885f92019) (q (ReplayFast.packedGroup 6 0x4c960a89323a5362242435c50310d54c8644b83cea63f0e0c1e44913922a244a98ec88d07994c6e0378456a63313bc8c953178f2a1d1c9884d718b4e35c297cc77512674be44994c3b86fa04a41e48c3b24894c563639194a627491c447526d8f3e49b2988c38b119b169446652fd8ac24bf2987d2e10ee9493e2d2924ea61b0a04187530b823e009a94bc125252d4c260a0817d035d4c1e3188442a60b11842cd53038b2e1282936c17724d94c060598190a5ff1f8c19783e491a3167c46852fd82a21fd43ba52fb8d463e0297cc93512410c4615e836504d20c3e1878551062123463c8874709fa156439888d0a55f4abc3b848cd919a067297bc4fd0e62145a97ac3730791213e1d5884ea5e715bc95652f182024bbe0bb818ca55b04e419992aca5db1d1c1bf924ea5d70674974cc3b07994b9e48e83caa5cb0af419982e491a3145c46888d7126a23bc490894312761dc43db86cd0f554b8e8d1818aa5c318ec49052df8e8e48ea8efc50323bd220e49a8882a5bb13f41fb8512a5b700f405a4875928221d296cc9210ee949a60b881350ade45cc8d985b507a6063c934818c8d7b1af494552d7a4c2247a96ac41b11b7250446d853ca5171d743b085e2a4970e04925928aa5a7162c92b52d18e521dd2967c4f9259b15ac2d8524b90720dcc92552a18f224a8496548979132225a965c82d24ba0542964c947118f245446352c780f2055294cc5a7071a4a62962c33d02b54b0e3188681223d45ee1d8917aa58315743188778a57f06d49595255a35a495295ec39307c10e760b8839ca5770e9c6e052b98a0e166a92ac3a706d20dac1649254a56f01e40e152b59a6e009a959c141076645ca958c511029d4abe29b8442a55b045c0af52ab8eb61e1a954c79124ad4a9e27b85b0a54b01e40a752998f224a6470052a38aa20e5c8bd52a1928224fc92f48439132210a94fc3a706254a761808877924a21da94dc92510611d563ac87550bc54a660b29256a52f044c0134d719ae2067294ac93512661ec2926c383249a497a48ec91d127d4a4e1d6917a90df0eb443743a5874a06a42cc87d2a5231e743cd85e2a4cb141c3cd87269083210493283caa51f1e7c1d887d8a51b140c291528b82624912944c5fb0d254a1e7b783c51ea5147e281851ea50b199c3748416a507460c0a852818252491293fc3b91b8f1adc3eb46478c8e371a93ec62b24f70c6c3c552798d7a1b0c2f1527780f210fa93ac7350e76178a939c6b70fa149c615e8364a4df1e541b987aea4db0af41b446af8d521abc2f1526b8aea057a934c1630122017c08a439d873a05040d45267837a063291ac55b09fa48d2932c8ef1129498e2b886510f1548de91b88d0a48715b49215261928224fa92fc5a50ea20e0c3dc525d8202063292dc11703191e061f3878107c1496608c818ca4af16943a8838d0f71495611985e2a4a70ea40a0917aa48706fc92152518afa1eba927c7b9249b24fc925c941111a0f2208ac115021e009a924c41f08ad491e49a8932a48b169c1be816d0339490e3f485b4a483111491fc8d1247b24d445548d3924a234a91dc5a50f2221c43dc9239926648de49a8942a46b145c0a8923391a224d44175225875e1f4a8f7c13502bd371e3ab863d0bc61e7435487d09b8b04e40af4dc1857a0c4a6dcc0bf01d5367647788409af701bc0754d71879230ee41c891d92822232442c381063e3dba438c7910f5d21be09a917a90db1594290486b88061482430c3230ac2055242fc4692321213e3cf88358ec61f4a0e1c0031ae2070c43547f59252170e4778834882f17ec34a41e5839e48ca0e1d1ef1b6a22146ce9237110a367420b8dc70e32000c6b891ef1b6a070c0f28d850b8635ec13987f51a920234117885f123a21bc15b82ef03fe36822e1c1e51b0a22146ce84171b8e1c640018d7123de36d40e182fb056e21c4484885510c2170c6a4827b1b8a198c30c92348b87023402c8db9045d07964428d9d082e371c38c80031ae247bc6da81c304da09a41378d491af6371417d80590c320adc8f481e4882f000c6b885c3082e17942f985ed1b86370437e91ed2449170e32d85c31b8a213c6e188538c061bbc34945c3910a36748f78db5246e000c6b881c30fea35ec2df88851b3a47bc6da82fb0cc636141368d4900b20794428892f10da170c15b47f584d209d43fa8d84882f47bc6da88851b3a105c42982fb1af609d46e2861304063702429d1ef1b6a22146ce80031ae2070c61d8dc504de09d413d8d851af635241a88059011a08bc42f891d10a6077261dc5c123de36d44428d9d000635c40e186191af609a41398d851a920d44046822f10be247443782b6909f000c6b8826f109d105e20b8c3b1b8548de1a58da69877000c61d8d70909f09146c241d58386075220bc41723de36d44428d9d000635c40e18da70482361413682691a9235ec02c82fb03ca213c496884503a948d60f28007045d47be6d3923523de361291ac0031ae209ac435c86b1b2148ce04a8236a4030bcc30c9200a463027c2cd522f91122424430522d8cd2484a0efc1c310f621fc4968909109e21240ef81dd0b7600040ea48078a82150c403522b904e242442452238eb615c432b8788a403070c0ef51ef800609046b84db98b7e0792442c0031ae222146e18c3b84b6369a442d1ef1876) (ReplayFast.packedGroup 6 0x4f629c2d3850a2d50ce9a68442a863161c3d5542f85ba0632a16c53902a950ae2ca84a0a85307bc3b28628a84f010c04452d1a5a24a329c8c16d2721509602f8088a8471e44a06c74728195086094890b817e242aa0fc3b9283b1e7c3e9541b928a04ac29e54198fa61f441bc869d034212cca0bc8c7107d50561a1878aa827125c05a532d8e524cb2a08c7910f6d503e29d8774a81b1a8c3db538186624e02a05c62b08a95026021803d09450b063af82c10e4d4d9e1fa9366a80f162c3dc540584620daaa01cd3701694b4e8ea92611c034b4c70054018ac616c29ffc5e327fb119c35584c4a7f702541b253f9918e12ca9dbc7470f2214f44528945126e24a49db53f78f224fd63a387b6a7e70d8c2cd53f1a4ae4b5c8bc53ef89fa115c229841907ea208431d8512a7db4f1c3fa9344a7d700fc04453e99012252a9f3c03d09394f962fe917d27c7174c3a053e18d8e13229efc44527bb48fc289539b827a4e6a9edc0b127914f6641e88c512154f5e9e387f522f14ed61c693b524ad4f5601e80b5002e02229e9c79927a31d1c3dc53538e524d4a9e7d1a5098211aa9a2c32126894f3620f84c6a79702c401353c988ca12729e3c12b064205529e2c41b09614f0e31988e311f54f060218410a77f1cc49dec631255d4eee3018692a773118c2cd491b8286246a9dbc7b70ee21eac34e862b0cf61c429dac9491b3a06829d9c56d0fca16c29d8c6b909914ebe8ea819aa75b22ec46a53ab9192245a9d4c1230e814c1e20d9306a74f04ec01353a58e8e4e8e3c887b8a7431a04371539f8a8a46ca9cec62b0f114e6e15f80fea733182420952e1a5c2144a9cbc46109894e562ad87310b3e145c91a863b0a764b629c9c56d0b654e463cc838711994e3e3a5855b09fa1cc42cf9179123e248446d863b085a144a9c6c45d09614e2e2c484b0a71304ec07f53878bfe104a9c2d233029d4e0e0f38296a703079c18b51fd83da47f298bd3170ee14dd63f78822a63f19cc11b53178a6e10f2934c45d095d479616981fd0629469e15e830ea333029423f518183ce0c3a4a0c1d903ae482249ac75b0f1124be20f844e925b00fc0218520924b01942a949238816147a48dc13d004d245646088b49217168c9ba48058abe2012484c16d262d191e3ed864692070c7c98f4901837649a247ac047234d23ce1c5918091e319a434948ef83924792476c5692331067e2d3819e83bb07140ee42b983920ae215bc1c9056d0aee0e482ba856b072415a41e1838a0782117c1c7045d0ff61f583fc87ff0fac1ff440187d6100228cc4fd0a3112c62d184b08a2f13f428b451389fa144a3dcc5a50f71068e2d381a28337169c0cd41a18b4e06823ddc5a50f751ede2d287b68f7f16943df44b78b4612da25ac5a3096912be2d184ae8967168c25948df91de237a452c8ef11492076477881c916323bc45848e3925e238a22cc92f08b12276497889c904b24bc4124847925e211a45dc9151175219e48a88669037245440d453d924a14f246ec9251245229e49a88a6916f24d445b4863926a218a38dc9410e35222e4a088dc81eb250407a480191162002475c88b121523a644589009147222c451441d91da1072409c8ed1025203e476880e91132424444487f921221fa413c909104d171649685c48fdf24b43f748e7925a240a38dc91b0e35171647885c491cb23d42e248e391e617122c6c8eb0b192386473858c91bf23a42c648dd91c61632453c8e50b1914f646f853c914b238429e482191ba14f220ec8a508392006453841c81eb208407a400b9002002a3fcc7f900154dfe3a393118f3205b4988537d8c2e078e0e281e2a6f704c40cec5a703394ce60b881b1026a06a23dec5a50f7945e63a59178a2ef169c8bb52f3837a4bca436c50310d9485e01c9216a4470cdc911440f87de103a20ac3ef08291c9e283872681ff142407f45258a061492290c5030a4111ae1f9846a88230fbc208441387de104a11bc1cf046d0b2e0e882caa61315ac99c43a987524c221cec1b3073949963ae9264a3b7073c8ed51dd839e47728c6c56b23194de6021849c8a47159c28181230a454dde1fb843ea6eb066c2c484b08a471cf4291537388c2127a9b8d2d70ee94dbe20f8552a6db220c41d536b80de0fd422853698a2233529b3c62b089d4ce627985b2915b4ce44565365927622f647788bca6c7226449d523d8836468421f923d116d48963cf9224915f245429b88af08854d8649987aea62f04a498b535f82aa1fd43bc535d88c24d6e274849aa6b324843b853578b4e04a40ce5355a37e0f1a48ec91d07994d4e080928ca6a304040af48398a5a20e29a7c88d07954d3649288ac906320c4492889107914bb62d2879925d94d2e3bc891f127f25042d2893f0f714d263cc85a507121d443dc53478a12154a9a2c74b0ef120d61db8834a6872304454451589fa14529a0d325079d4bae2d392ea9073169c1e6888d1122250449288391246067429d8778a67f2434372533d8836110a99dc8c110294ce64928910a66f072c17153358f1618842a953338eae1e1a998c3f708791ff600588ed0ff94cbe09481509c03169c1c68e00a65b13f40808516a65746f441948d789c642da44cc8ef11ad207e44c881ea653053494d88189183250446041578c3a1b220a6c1570a5a0532993c8751119))) (q (ReplayFast.packedGroup 6 0xd2c8335071a1fe0d3c83855d389d216c2ae8ce55048641baae7cdeb048237a2ae6cfe91c96093c85055cb84ba3ef2ae4c07d004d571e2b185b4ab2306ccac855c58a8649faae1c6552a4d57061d09172ab7f032c0628026ab7b09fc111461587da185420e88ff0c6956ee14881eb235956e60e681cb044556de0258524ab6b012c0278520ab6705dc0c85375805a4d5c0d0858502d605a402a853d02160fb49ba535391ba4a6c9a94303838a072418155b18c7e1acc38a4581907e231c41e85a70b0156be2b0863100f2055499584448b0302fc20d853d0b0212c2ad6c6c7231d56ae94d841b2b5302fc9ec55a78ac20542ad2c56129e5568e0bb818ea6a715849a99178895f161c2575353a6a60542ad0c45d0d46120ca5a87b6ab3f23dc41152d18e961584a35816d107a4a0c46e810125a156760f58628ab371e4496bc77525ae1edaaccc469004d21ae2b2886aab2f19ac23555958aca115aac9c04500921482ac8c171031d563e2fd8222a43f08dc8ee921ea35704ec0d681ab027e46aaac6d28b0fad562e8b9813b02e2151409f81ab031614840488049004d56263ca87aeab0f1384a8a46bd8fa61af43ea55858f5602bca4b558383aa18d4ac0c8e9109955fe7a68f51069e3cd2abec595093555ee0be81aaaaf315142a78454a6db4db41a95389a9920ff20bcc179271155de1cb81aaaaeb1dd449987b2827704ec8b9557382e20632ab8c80f11fd55be22e84b2a95315aca54556d8b2a1f529d3c13f274d55ae2ac855d15850f9e1ca83e6874b1f8c2da85430a8a0e9296ac5a325a94c3e398930eaad31cc47d755678c623e92ab2c6810f61558e34087950f6116e62b584f90b7155862b08079278d4c3e9878512aabf542c0d154b98b3a0fdca5c555d91be24ea941c13125064dea310c41b0c41556e3a59532aab308dc14395578f3a1f62aaac68b0f61554e2a285b4a88b5114aaa95532092096470955558472093c1268e18aaa709041218e2ea88b51147e58df9048e3ee2a22d4451bee094c7de5551847209441269068aa03090412290a4a88b08f411d8dfc8a3342a471e824720a910c627e8519119e236431d88db101224840a984310eed149e094928326ad146627e85270a3251140a9882d1012236c4959500a88b10b421c88db123e1dda310c0792889187e310861f0aa55536aa684c6aa9f1374920554d851a1312aa5c8b7090555262ce8483275a145aaa3c241049a415aaa2c12b02a1550e3a39532aa830fdc28a553fa6c621c29b8c79126e21ee2a9ec7470e962a7aa9dc73128a154e61fb94b6aa6f13c42db5535817e3b0aa99c5592a631cc42cf9450aa5f13dc2db552d8ad616d2a95d1792a534b5c9a4529d8ea24a744a25527883e13bc22b54d982ee5362436c409024221b2a92c4cb2a4715042d85505aa0a113aa90c7310ee919462b88651089d547e923883aaa3b003c044551ba48e1ebaa8cc09b004d545e040802680e3200c038800aaa2b1a0424155138cda0012a88c7030b61543e27886b90e2954363b18dc6aa17505c25a55098f224fc2a83c4eb099154160219208aa07182c3a0550188561ddaa7fc6b7231d53f6154839507c553ee3268784a9f31cc49eb54f78f161f4c3eb873b0c3a4a42a7ac551035d53ce03c863127d953560f391fd061e0b1c01342bf85ca0bac15f81d729aa009aa78d2910fa137062a2854307263702a77c87910ee3674a76c9451c0153ae3a38774a9d3079c11054e78102021401354e58c8a193c2f154e383d2087aa70c6670bc5239647288a107f9537e3278405089d537600794d4a9b70af4a6cc79f06d1535e2e18154a9ab02c48f054d3814a0642a68c6570f154fa69f48154a99f08cc1b554cd817e039aa65c0bf0335513e0b6944ea45b118c24e849b030a48b2a64c8a31099531e85a85111e01531632987848d831b0435d85e2a9871814209417b82f603140d354c18d461e4493094630f7602dc1bc81aca97f0fdc8a7539182624e42a5ec9310f5552ee05f93c4a973144c9d68486a96f16748d093ad0a2552d645e8948a9671e5444548a5914a24a2a58c131295f4aa4a56c7510a7a2512a36d46d033552ae21380cd236952a632a84f908ad529e3ee9332a94b210c49554a38682056aa50c79f0fb1527e2a68456a93b079c112549b883e1312a4cc07d026e0572a4bc5870905525646e934d262d524e45b924729231a04a18d43108f9523e22e888aa91b0124208548b809252263048414a90f02fc0cf5485883649a2a41c4150c0a127aa40c1af28ff030c0648026a8fb468c0c6490b8836242a8c5c4eb231551ee3ed87570f1551e60f4806ca8ef1d5c3e85475896a0364372547385921c9aa38c751274551be32685e2a77f4d3446e93bea38f0b848e382eaa8db14e4258545d822e5172a35c38702da4deaa34c6c70989519e3519465896a12cc29c85890335518e93088c128c31e4435187b70a6e12d2a2fc6670d2951761a2815aa8b7018c110545991f2239c35254578a9a1332a2ac3b7035149061fb859d24821452a29c0bf11e551469878516a89f0e2c9ab544d8092104aa25c51328934d8c3d554478b4a04ac3a888a512921edaa22c129017e053ca21d29b27b1510604880b4a87f05d405a543d8aa206a29e6c4ef279950ee27c94398ad616caa1bc3b3035150d620d80bf2866) (q (ReplayFast.packedGroup 6 0x121c373970b917a245ab84c7712e0f24cc3d557058c7e192494857038d6e0ed414b57019faa4f1c82856ff8e961d1c5af56cf822e5b3ab7eccd11a3a1b5469156fb823e064a750cebd1d26090475056f9817e2c42b7bc3f10a0a154a970c55925c15bd6b7a90c50df6432ab7ac7050dfe4302b66d5e90ad24e64b664e3d84d609a418b4de39c7a14446f156f3826603fab78d09f1f9e096c85956ef8a7e152c0af5479884651e2b76c59903155bae84f90a90a223beab74c42300d958e61be9638adcf115c22885ff24115b4e2b496d2adcb045caf485692d9a1824209959303254b6e0ba811706824b6c0ad56e382e6074416585df23455b862da85b309f21fb29eec4fd0b3a229a21ed3dd08791dce3b9852b0ef5490626e863124815b7e35c949aadbb1d1c35187bd259255bab6dc59d0ab218c41fb92e1a5c21deaa59c16d296559f62ac967cadb30bac170872105955b5e05a818a9317031c8cf49899312262c01356d5826e01fc0ae56d3abd20464b6686090316564c20956d182ee496ab67c08729455b3608c928cad97045c1a0815ead930eb4abd56c386fe0dccb615553aaa606b291dc747070a48eab63c1772d8b048c0c651938d72464ab61c7470b3a1cc491d56c18ad613b42d956bf8b420fdc98756bd846202d2b5dc7292d695ae62d0873107ee49bc9b1d3630a255ade2a085b2ad6b158c091928cad671674aa0413f827e03dc013563986f60dfc57c55ed87ea5a2284bd0972bd9566e3a3959aaac71684ab1555981365562aa7c5572a9d4f5e2b093d6a7db15849f653b582624ed2920c55724811dde2b08776ac530734b1c5501870658a2a6dc66d2bfd4f1e11c9500a68b0eaca6d471b8ac24d12280c561278d03d628080f489ff13fc38d480187da200220ec3ed08391476304851cad631e4492f556b8ac255aa6e0c32f1b8149b61d5926ca94f15b4a53545582825152468c5a511a15abe2b18520ad5b06f417f43a583720e92b55c79906fe4f42b54c2c524c95a9e35184af0f755a96420819eab33132c26484272b3159ae15e81d903ae59aab51c1c12b8d5a863b0875d25221abc3ea47fb8a061fea9e7d1d50b4e1e54922816d0a66222a04ec59b013a4f3a97cc74725f221c28f7c1b123dd245648a847cad3f0bac17087210e811dde3a583210eed5a761f7969b82461482b4cc3732ac54a1e94383bf07823d3ab4bcf85048e3d2ab4ad07f217208ec88b5693814a064ab48c68b0d062942b47c6810e6245bab46c9432d17491c3d555a189a656829adc3ef07e64d6ab44c5630a3d5a1e1fb868b1cb95a161f795e8ad074d8c3d656818f4a166ab3fc5570aba29a2b3ec731289159ee08b8192a2ab454c85b86d122a959e631888ac9daf1a8c05f8ed6abbf25fc3188964abbb577caee567787161ee4b3ac53b03390fa615583e8ace7074cae5825b2bad0d761ae859aa90f0e2ca4355e98ad257a2328c3ef07e21942b38c5750a0a0fc43ad81390aa559be50683f7143159b619195a6acd70c3c0f681ef02fe46b41b448ad89ae4cf445686e6acd31f6ca3b5667a8be1a4433487d0a893167ca248516accb13849d0566389de24ba28ec51d082951be321946eacc3187433785e2a9ef15b43ee875729ee529a3d9c2a12cbd1eb63d6857b0f65597e34186e2a5a30e1c19092d0acbb210c4a587baaa531584a949344acb7105424d5659ac920f82b2bc39523b55956006801701694866024860524311ab635986ad0bc5594e1698368aca309a4314564f83a2073c1b651cd838a4732b26d22903a9592eb208368ac930624175564784020c5a915d22b020d58eeb1d81d4ac8b0a0c1b6564382da4d5ab20c26b06d95606ac081d4ac7f0e141bf8afeac7b2094406563b901e212ab1cc5d503ea009ab1bc06300be0a4ab1ad625162d58ce1c58b428b7b16f415c535f82524d7a8bfc4ab22fd4e463a89390ac631dfc3a0562fa452585ab16c1eb044158ae1c2838306fe2ba2b14c38d07122beab13c0572c2158961c38b92ac471c6415b562185e620a2b0fc05703c5587647b8828ac371b54b0cc6130c69585e02c9610ac2b01640ee561380b20782b08c61903c1583e04880d0a9d30cc4a74560d80b2582e30b81e0ac1301bca66560783c2581631a960391d22162b00c05f01a10bfe2b785b485fb0bfc29d82fcabff181c34c55fd8376064aafdc56f0382057a1d4c0cf07511ac63588425098957e623084eb0d1e102c24d55f7889a17fc0218414abeb06f4a1d54cd89aa5332a5cc557297157ce2fd86030f0503e607c8099004d52562ae8631292957c67178fcb04ba4292af7c64d0f111fc638c87f0abdb43cc84a86db21e157ae33686070d293e8e7d38f5d0db63e8a96bc74725ad57a608c8520abcf1bbc34a55e588521962af1d5e321563f6c12c8e3eabc7578c7f9824f1ca9578e12682531c155786af090671fd608e485155e1abc208ec1268fc2abc33f4c120904eaba357447e48e2904b241baae8d5d1048e090470555d1aba23fcaaefd5df1fd2090c72555df848e090470155dda0ca387c12c8fc0abb70bacaecc0fb0595572eaec95cb1c3209146fe55cb8496572aaecce4f1fda090c83455d7abae091c12c8fc4abaf388c1208e06abab092c88b4fcd9f9a57547fb82551fc95756126825122013f367e690ad04b64272838d07106a2) (ReplayFast.packedGroup 6 0x1962110c5cf0bae07340e58659044151462ac9450afd3153cb6557e78b4e05b43ca93dcae1b18c41fb82a12e19238629e88e0afcb1a1437357e3808a5eaaa03c775123e4754930940726ad576eaed82e2afc317242e587a4afbf516c0408228afbb171c3b357dba2524324126900eafb3158c94693992d5d5f5e225892d08255e9e0c3859aae4f1a1415080af1c711fee15097268af3108c3fd44878cda08da240c4810af2121aa0ed179294a51aa87cc5430a8a0c52186d0f906190e663f18399283a16d287cd0f92f4e0a9434084e105425cca9c3c449270d5f560f88318af5f1b2c34b52f78ab24bdabb0c33b2ec15e9e87c86cb2f0711b434b577382ee1e7c1b5576d8976166abb0c2a507c14abe2ae863109ba4abaa84c03b0bf20ffc95ec8a11096075287cc33b02465dcc0df810108da5f5434b92bd0fc60f941cf83992f4e54243988add0d160c8487c550988da1a5cbb052bd8202048cbea976d037e5e0c95e95090e620c446148b7d2fba495aa84c10102465f5495e81bf2f060c44bee9508a57b2b943c897d886230e4c18892bcaf071684bed873117665e0c6145773837e0b74bb997aeaf4f5e9c3ca8b4caf5f048c16b811f0e520404beb97aeafbb0c845be97a917055426a1f953315ba30a4a848b7caf5f06fc23697db02ee063cbd5836506da0e4c3c7943f2fb25ebcbd357db8b421a2cbe1967d18522ecc1c5968caf4f5e9c5be41ef843e07bc11457d9af4e2b72bebc2dd2fab06fc3f583e8afa7108c0408454a5fb04a497e57d1817e12c2b46c7912d193ea63408fa8af9f2b841fb8ac8aee71f8cbb9576faede3dca186c33b06195f362e485d90e815db62ac856115b950fe3a5976c861b50fc152830caedf3b9c0a58d62861b06fc3b4818d032611b497783e102ea05ccbb7969f238e0b8411085cb061a0b2abe5c03d2f555f26304804924115f1e09494caa87f158c0df846d03260634ac9943ea96b168456b8ae5234252d49d257c58b42121c9b287aaaf871e543c88bbaaf83093480857bf85b65d4abdec7630fad52f63ca94b329795eee34b8faaad1b5a349d257b9a3ba02542cd879d046d5ede0df87eb2f6b0cec1f454b38b4e52cabd9cad525ba2b02bd8c42308ad495e1c69256af5f0c8409892fcaf5b5c1c3ba57ab812a02d2bd4c7912f4f1a2cb3e5753a3be5d4abd2c33b29f95e8e3018740a9db20f4a7657a1a0de415c1268fc8af3f109c26657818b420e2cbc093a4af3b116cb6f579b883e1feabc1c38b2f055e6639894b8af1b1684bc65797a0be092487c57958f221dd4bab8920aefb1684bbe579381360a5abc8c98b09965e3e0668026af1b48e4bbe578b916e11fabc4d77d1551516ea2d8228af0f01e45a2519389de464abc2c8990a255a86b508dc6a3c7150c8f1545ba8b602229fdd3fb01695df63ca977ca73705cc9cd55bbab760daabc1d3a50f225e0691c977ca7a70e2c9e9577f87360f82bbec3752aa95dee0bb82bd06ca0b840c89779812a5dbabbbc1e7234d5dd688e908104924572bacc7312eb15dce1d183e4aee31a2c0578482adbf13bcb6f576f808e02d2bb6c74717055d663c89758827f05c48b981ab012204fabb5c9cd13a2009abb4c19b2ecf02dc2665757a48e5d62a0ec54328394b160dd811725895b561fb9148ac8f591c1f05259822e49629eed2470c7616842ac87310a265d5c9ee52598ad25b9492c96d523455d963019557a8be555c3485763a4c24e92badc59b234a5d6a8e4c79f23920daabb0c68b22dd5d7e34587acaebb0dd47bf575b8d8e11aabacc68b0f5507be0f7917caeaf11c43d557558e62561692388b70b421a2cac25753a3f61492ba8c1cb05c15d3e04281d7043d5d36b5e8047007a08a2ba5c1ed044d5d262a1854525755d1e39896daae8b0a7c1e6531182524c42b7dd48d2df61042b1cc38106fa2d42b15d62b2c722c22ba1c7290e625ad454c43c7878e5d0698987acae7f0e143c893a51286251c4a592471226225c3d586e70eda0f32b9ec5a106e65a64b9dd313079549262b584ed24915ce67bb85af21f95cde97481a0a1d73dbc2d790ea907305b41be88392e5124164718904ae6b117405f819b282e12c2b99d7272195425684a8f4ea64f4c9c1805711ae223db2b98c3732ac64c4c1e75283870204a419193d722f2247c49591d5112e4a0ab97c12906460e1449f93a5128a252494d8d9d10c203640d0487982520c8c43c88750b86367444688612507068406c83cca4af04ac0a89283105a162c9309256ae5b0dc461d50bda19e3d7c2d790bcae571684094891f124224a48ea88b7248e170c3d588610b1615ec069819aae5305b41be92eaae4f3d6c2d790b8ae4b16841bb83cf111e22dc923857b0f615c66b8c8f72ae375c6c7bf5497921a243c93088b70f7215ee2bd9496927f1d1c1c283cd25d622342c5893eaa97117405f819b01d215f4aa58816ae470f34975888f0afa1624aa555178ad613b420f844f08ae010ca8b5721a7a2162c9ab571f86fe2474b55571d9ea242ac2d790a0ae3744ac2d79116a12b42542d7909aa3070df4094964323062182b8cd0f90b5e43cab8bc0e9102a4754930819f0b164f428d3c3a7234d5c562b1969aae271a148c8919508b61a74241970b27414d7e2b0935eae2343842d790e8ae1f05b41be83712d495c3627080af0d0a)))) (q (q (ReplayFast.packedGroup 6 0x4b843159248a6eb1cc42d081290ac24c561fb851311b2202403c886093df0c8cb9693751a7a1cc44f74d3d864615843a38385280d1abe191972d08da140cb5a97150ac6048c394873f0e6e0fbc1fa8d3d25061abc436982f262a4f3434084e1275e2d2419883b50ec6555cb8c53cd8a06158cb5a87292e2a0fbc1fa81230e7e1cdc357886d262a60bc9ccc3232e5a54dc5d65315a5060c8cb9685a102524c5434084e12e561dcc315924900de2184a49882e8d5f1ca4941832302520fbcb96846d273247eca26800d001e004c02186af2e0649e49e657138d024ebab81cb45304e2d329e6c3232e5a4f3434084e12e561dcc0f383310c5608929e6c763173601e426f83b503861f5c3ec85af2dd91abeb9681950fbe1ad406886af16925e1c05f8d4c8d5f1abc3ef981e9a7b5ad4394971506465cb4094846d0ed25cbc9418b51279a34f4236812906465cb4b5a97152e5e1ca49418b51279a21b4091939b13fe0fbc39b873f09f21ab4a86954b976254de26a95158d164ebaa86c41f2f214f36394939923f6010c5cf982717760a9c0f38331043d4d7e3ef8dc6a62b60bc4fb936f169934f63f68bbb28021a04509c4e109da4ebc5d84a0f8b16066a457c2a709e211be35c871088bf13840579514801704a469e93cd08de60bc0058b8d171e117c5c5862d89c21a040579755054220ecaa5445f9a7a4f34237800b171a60bc5c780b989c21684057975505425c4c40b80b701d1002ec1785a1025215840b68795305222bc27e87312fce20ec40b819b016e02e405e800b262a2f5c34084e12cfa52f43d5814b1276226428984732a19002ebf3882f12421cc427e85a1025215849ca81550ee61dd4081810500de18ac3a4874524922f5c5078a130d0218b400594bd08be200a457c1290b421e540b6982917aa22bcc07883a915f05b4094819b016e4c52237c5a1025215842378b8d170e1cc403c84df07ee144c9ef88cf0c6247544608b8f12161ad45c54807a6be22bc41946b58fbe1ad42789537100e16c2237c16d02525df4498893b23aa2074a35819b016e5e04057846f0e622f0cb81807909be2f74a86c2a101d911be057816d02525df449891d5033602dcb21837928d624dc46e893b11322074458868b0f2a16842b0950d2f0a13f4b3e85132966052c1fb846f01da0a845e2578597862f7403c92aeaa1b1f7cb81851307ee54345a9570396b2079c1539702af0305b4094977d126247540cd80b72c860de4a35893910ce24ec2e183750d161e542d0856102aa60a405780d900f22f041328b530d8e08ac0f38298a79b5e14c0d812930462e4c3a38b8d0e6213f42b585a10ac2169c34593cd2f025d6405797ad2e120fd40a58931127618ac46d881d0832533422784ed1715608e2b585a102521da40b6937f30522f845ed97e709da20ec2d8819b0fda02dc8c957858b421584bc28b8d17262e1c398975907ee4d8abc2c5a1025215849bf977d17c22f2449d873107ee5e1269ed6b52e2a1cfcc1183211a7960a62d398329a7b0fd41f787290ac6140c9e6982913b22d0c0578d3d10da60bc9b78b8f1716138415080bf2b0a60d640b80e8b0531a2c1fa87290ac61684094816d0f2a5df4498893b23aa22f40cd80b7305260bc05780bf2f8a1214270845b23222f5ac14c68b07ea1ca405797c5099e138426f85b10fbe2f129e6c68b0b4204a43b4981b0f5602bc498893b2f8a475445e84cf09be135424285b10b12116c3f69357033602dcc14838b170e4f345c5582997924f345ed5823ae2a5ad439f9829304560ce22e80bf09aa5cd40cd852f3063229c41d582987ea0fbc39485610d1660c40578d3d305e2e3c2709585275e24845c598290ee934f62b1846d273251345c3892d00f2137c69c8d3d0b5e34b2c18c68b025215840b6977d126224ec8ea85c3117a066c0aa80af01b61202c11d6b50e521a2cc115781b0361a2cb3e8be12f022e329b7c76326de107c2768143123616c48d184690b361f0c262582f8fbe4b3ac16c0b7232160ae1fa87292d1160a62b184ed0b62107c43689d90a061d0c3a591b91686050c48d91a308d2526cb45c7c30b354ebe2d081290ac202fcb4585372f5a1dd42c593af123d5a2e05f845d0b425cd4258858b2d16230ac13c56100f218c40aa87f50ee5609632a8710b047606c2d081290ac25eb43d585310e8e24c449d8b9323aa52cc2e1816d0336116c22e8155016e2f6c03c9191179160865c68b8f2e8e2e1ac0fc763076a1f5ac0ec2391fe5606e3c887951725016e02d816902d61fe63fc8827020d606618f9817870204c4bfe58158e960c7c3ba58138bf61962bead7d5004d604618f81311ae1603e923977ca3d30c8c46e929b10ee1c6c8bc966d10c20c04182871901e647a2c06c879060147a615d91e92399602e09197feb0130cc487458078e624a0ac02c2eb0c065a7ac01c7310f5d5ff61bb83c91ae2223c2be97fca52b223c2c59294b003165c0c857ff8e7e4a32bfec58b0d164a52bfdc7fd10ad4dd619181290ac2169c3a383850f221ee4b9089451292247c4168d9d0eea21840a8873126e95c868ea92612e415fe60ba859aafef231c46a57f58b3206422bcc91b0af15fce191972c861b11b418697f18376045c93392db2bf95fbe2c784ccafdb17542ef87672ded5a062ef85db07e65a02bf5c5cd0baa) (q (ReplayFast.packedGroup 6 0x1de4436846d02ee1e7c28181231427500c0c8478d81d2207c45f47798fea002c3bc92e106360c8450993670d9615ac09487690fda16c4276878d2eee2d5a9b3c12917c21b2c2b587690fda16c4276862d17b5284e97083210ef21fd4005812926ce1da443686cb0ad61fb42d884ed0246284c3c68b56a6cf1fd443692e10642002c5af812314254b863bc87f5001605dc094856126ce4ebc9704e899d9e16bc74453af8e8e1b2c2b587690fda16c426784ed0f1a54ec5ea52e1a6ce1de43fa8be109c21b2c2b587690fda16c439884ed25c14daeb73804908a11e36270878ca6cf1de436587f50ad6002c0bb85610ed25ad4b8a81230fda1ca41fa81910b62029426784ed25c21d1c3ba8921116e1a0424052e1ae262f6a3c6c0bf280d1de63fa800b0ef20c8418d93670ad605dc09485610b4e11b4bc884fd0b3a1e345ad8b5f0e625ea427c86550202064415393b70832113c8abc9412f920baa3c6c31b06424d9cbc8878d057a05dc23697a90202064497082e08f1b0c6c19093672f2216742b581290ac2169c2368be509f21cc432a936b02024e1403793ef2a4e114c3b58bdb0f1a13548ab536b857a0b840eb8a12a6cf15ac0bb846d10da5ad409197ff2d3a1ca439b819114262d6c5af89bb0b4213e432a96bd054e1ab4388867b2d1a0de4add4a1382ee56a40c847798fea002c9d78a130b3a04a42d387792dfe4dac9b3531b88324c6a9b5c56b0252169c3988791114a4fc427c8b5aa6cf15ac5f284f90e6222923bcc56b142616740bb846d057a4dac3bc84cf09da13e45eb87312a291de63a384fd025215842d388a50e5256ac08095a7105a20bc40488db0c7624ac20c851526ce1de2ad5c2bd02ee064417492e1808e4b82452c4fd0ac222929b5c56b0b3a04a42b0846d17ca13e4398939502020644052936b105e20cc404863b103624ac289877b07ea18acb3184532c122f6a9b5c56102aa01bc32a833108a6250417048a5a6d61dd420c88a4942715ac0bb812917ba2f8427c87470f2256ac5ac94ed276a284c05f8bd4ab57168409485610b4e0af41d383690b2a5b7c057868b17aa117426a98290906161445a88b911b6237494d84190ef2055498dc62b26354ebe3fa856b001605dc094856108da21b4b4e96b502465ffc3948737032256acb7f8775123e24a446e85c302aa01bc9d7972129da0de45ad89bb2d7a0dac8d6842129514ebe09485612dfe1dd449485c302aa01bc2b58a2717ca13e432a82a70d5a549c3888bdb0cf613549d755ab82ee048c0c8886d2b5311b49fdc2bd25c30e9c9fd47f5801605dc23697032cd649b497087f506422d644f78b528feb4b84005966b09c249b423681772e0615843fa8bc316a61d2ca9dc59d0d021cc4a9d87752f5a04044908191116e02942bd47f582521fd42b094f316b14b8600581772cd649b4236970302521584ad583212b522d6c5ac83f709be5c342ce873125c156ae2b0846d001605dcb81966b24da56ac094972b178a56a439886b50e961dd45e0892109aa5612b95c59d02ee1584b9580a503220404aa092332b4d5cae2b0972b0e965afab95c3f716b65c3426f8731296d56ae0948bdd1786137c03c86b502aa56ac5ea566baf0a0c8418d800b08da05dcb81972b0202603c5048a0516a60af417083a72cd5603e005817708da5c0cbc2831b06425cac0808191014a5e44398979589be1a2ca5c572b82521584b9597910b3a550446c880925495e46bbb8b58af0b002c23681772e065e1408081292b4e4a6c9ca8be129da2d64bc3c3312eed5e1623681772e06158423685a12f0a1cc4bc38bc90e8e5e52bc3c7310b4215841fb96bf0a2614dc46a91bd09be49dabc2c1290ac22f0c5f0807902aa20b494d972129da0de45ac978186625deab81c1232e055d1e19891fcae572f24bd48bc2ae1b1f7c35a884f16ad5c0e0c895af8ac6564cbec55a9978a2d4caa5c7df109d541614e893ea80f1a8cab788cb118e210c4a3819b0b164fd29ccc4ed083e15aca829248a6d715843ba8921125218ec2e1851326d60552509c56111ba4a6c3bc81550c5601bc92447f589c21fd24f7c59d2e191fd61fb95ae8d5f0c8c094954a8017002c191812908da5cb435787f513de284c9cc8731176613841518681280e56a29ccc3232e5a11b49cc868109c24a0c9d794071691524e1988f70942727bc191972d0252284c27694930e622ecc36382a3293616549e695a99696552e3a583812a6f47a4a86c8910799524e19184ed2e5a4a0c363949b0b2a4f345a580b916994f363b183b50fb1284e4f783232e5a04a42368a13279a2e645cd87310d024a0cb81940786621a5cb8c53cd8b420c8c03c8861105e20cc31d8913279a1cc45d98681054618c437353cd8ac2609c96e8bb29427138426f8b9a93df0c8cb9685a1025260bc3ef86b513de284c3988b9917564dd603c80bf0836510c4304a1393de4a0c5098b451b8f1d8c1da8dc6942704a42b0807910c220b441791d5118218ec48592dd175527be26f84d5172d1fd635789ef06465cb43b48bb70e621fd43f68bbb0d025d1c5cf856b142616c23fac73106465cb43fa954aa5c3106c28988d32b511fd6191939502021cc4b968a0113fe1684094856109e24dd45cf856b083e4a0c5a886b927365434970966308a218ac037877b0fea2182970c3f50086) (ReplayFast.packedGroup 6 0x468445a88b9117e230446e881f2b561dcc98d80e6a6c743f45538aaf08ba02fc3a38903128a251c46e88c70eea14a4ad550fd8b420dccb81923b15b5257eb5d862d09da50043b4856b2d3a21b428184850b42002c236895f0fda2444b5a81232ffe1cdc87e8a1382ee1e7c50950fd8ad62554555936f0d820a8c5479195063e0e0409880b72e6d24460b6837d24de24c48ea8911279d257e31684850b42257c46f90fca5c30e143a38775079a14b446681a10b12037423f50fd8d6a18b4242800b08da2abc87e9819153d43f6091817725c206424b1d1ad0b35257e93789312dbe116c9e7491188b660b40cf48df8d165a32316c485001611b446f956b0c5a2b0c4af896302d22b244888ac109aa5c0c55193af158a1a04a82491192be258c0b48ac912222a8c0bb86b5158a13849368a930e960c7ca9d41698e6216842d38747070a1e44b46923b1206250c4a2863b27ba237497b851302d205ac3ba8039020e11ec23a83c510465c5c05e87ee92230df41b997e72d86223c56483cb0d6a0a8c562462daad618b4a18891126c643f2a18c4df0b421cc456a845d2976230c45b9770a6c755ac2d08911299a240ca1893af15522a9c1fb9362a99b250c4a3863b118e52ecbd9543195c22b6cbe79363a9765fdc28949118b425b9c937462d89be55ac2d093630c5a43f43988aa915ba0a8c34086312e7e1b9c570891124da2374a668a98a1fb16849578add15560fdc28988cf24c2240c572926d15361d2c18f96be92070e149d2462daad64d8c26f86b509e250c43988aa915c20e149d2894b112e18b43d490fd12060e9cba1462d8d6a18b2a18c4df0d1655ac2d0968d15c25f3c28988d511a622ec49b9430a6c716841a496b92dce5e2246fc485001611b49b188df158259acb81c0bf08ba16842d3816d06fa1e540cf9829107614cc45348df80161a2c46f491591ba503a46fc8df0b42137c23697152a2a0fd4553845d122a52ea46fc55d0b42237cb73d5ed06e60df40b684df0b4224c449d893d23aa4f3c4588897248a067c23883cb0a72036421f53638b421214005846d26c65b9c56286b515920e149d28943248e5ad4a8a872924de2a8ab73c46d05465824b35d515154558261be973ca6c712149b196bb255f0a8c26f86810c621b9c48888dd122e22c44879247116e24348ea855d0b421eb43d592af0ef6162c2bd80d3077e067a9b1c00b2c1211b49b196bb0d6a59aab46c3852d1959ae2d0846d06ee48eca8a8aaeac131a2caf6c79506e60df42d087b1127a225caddc29d079556a649b88dd126247543b8853b248953363a5831f25814d8ea8a8aaa9af70fd4b8a48dfad7649ba316c5a10c5a0e143c893a51286491c1bb87b08c5b55ac2d097cf15c20ddc39893630f591216a66800b090a2ae4270800b015e0a8446f862d102e243c31587b30d3a35ec55a80bf01d135ee8ca9249016e35eaa66c00b090a2ae455886310c5b1a0427082a111be243c3734485801618b42b5982f09f22af42428ab70e6215643c887470b4202bc34597592e1224ec315881d1132144c1fa84532cc601bca668ab4890b18b4005982f157a1e444ad895d015e1a2c2428ab508ba02fc26a88df1186205c25894cd083201bca5444858ad61684b6f95a908b64a34b57872907ea1eac9b28484ab5713542585527a74a250c45b85a1015e1a2cb46982b090918b6005862d2a4e2a82ad4c113024213c435c9599019a031c94b552780162ac426f80af0d16549cbcc8ab6aa4f11b4a8a54bb89be1174a5d551582ee5c0a46fc8b7015e1a2cac2975509021ca4af68ab68c5b002c2d085a702da1e54316982f157a1d1c1c593a526fe23cc4a48533017e237cbce8ab48c5b002c3168ab08ef31d1c479462d89be002c057868b2efa24ec45e848107ea0fdcb8a8ab6801718b4191877900161e7c0bb83af06d602bc14e83770d1608ac1e7826510ce224aa82c69706ee5c6aa7fc32302520e04c0653eda71e53e298ac29d26294ebe3ef9367875e53fa43cc563251921ce67d8cd504aa349242fc56b083e13b4228441d883a4a0a3bcc62d064604a4a82862d00161de442f9366883b0c8c09485610b4e1d2c1c091e90d5e21e441e8305060245dc0d080590e3216140b480bf01b20aec43093ed10e620b430b841d11b54d9e191812906920a7435793150e524ebc9b39407820259b494d889106ee0f3a9b3c17726ce06429d7c73116fd4d9e15e95a9008e0ba298ac3770d165d041e751a987e246a242fc1770a0621b4b5a971502461ca41fa81912506217a970c86d27f5217e052846d280602d43c7809110be56a45bd868b09aa5f12452c4df01d91de6316800b02ee11b43bc9703064604a4b9788a50e622dfc1c097fc914b5cbc2d081290ac24a0c5b5931516fd1fee8f494ec8ef318b4005817708da5c0c19181292e5e1fec3988bff09be1de23fdc5a1057a05dc23683a706d21e3c3fd9757105d1feeb3681012f011fd61bb975e8ef302bc345829d2e4918b6970800b0fea1de4c17856b025249b445287fb06422d6431680b916ad1fee2b5982f24da22940bb84e10f3e11b41d7869729b20dac34282a12e3208cc11882cf0ff65ccc0c685af04de463a3fdc56b0b621fec68982170432166c924846a914b04a42d38bdd16b61674398874b064245e44528921099e5d52970c00b0fea))) (q (ReplayFast.packedGroup 6 0x157449089270c7646f497b933d020201bc0ae56e18a8e166a1e3c683053e0f1a9aad3550ee515e6201886b27b615e2b6dc59f24dd5ae61d794d88a4f0c8c29356b7864630eab46c3b51f1d59ae1b9965f8f2a5cec3d7563389d25adc9cb55a9ab521ebab04c2a32bdb02fcb525351824e4d42ad5c4e90b65555620596888af321b42bc9296aa77118c1198678a9a7224446e8772a7571b949d584b4a99b02fc2ae874b070204c42c081a0a6eb04a49ba540fa64224aa98ac7df2a5d4abe26d84e3158148ee56284d915ad43ae296940e93b70a7cb2f4885910a35c248ac6c7279915ee34580af0af6283a464c12903352216448852d12290c36464889481730df497a40a9817202a40de846d10720c34b72856f023206f423695e90b664a3430497d702ba04dc0ad872907ea0fbc267943b10da5b44a1791a30326276450e80a50f2a1a04be240a9861a02a441c80b9037a5b445c6816d25e62d641c381310e9615bc2d996ad08da1da4aa08bc30aba22143f68117142e28642b781bd0b665ab427d83412d965264b77815b0a9e04cc041802725c611a4a0180910f861332442c4cf032a13c45ea96f90b02068a41cc0b90ade06f42d9846d022e20e4af4928d2dca21b4225815b285e05d405a8192907302e40de96d125e602a42b785b32d5a0c344428839063e2d2c34095ec90730c3405c81bd2d5a15bc2d980a925e65b448758885302e2d9441c8b4a910b221418f8b7d09e2276a442c88516fa492c5d94885832a1f7c27883bb110a276a875d5410171276e5ba970316952466373881f1231275e18d8d70815302e42b781bd0b665ab40a3830d0ed24abc87592f32da24c543f696ff09e248eca5e94cd13b62e1c5c589d7015153363cc87b92fce250a91dc731247552f61c69632a47713e42788bc917b60fdca5d97f7299943aea5e92af01724bcc1868195037a5b441dd856f0b665ab43b490eb0fda1674382870b06360e147c492870eda48ea875d4bd255e02e4979830d032a06f4b6883bb0ade16ccb5684cf070a0d0487554bda55e02e497981bd2da20c340ca83bb0ade16ccb5687690fda13c4a5e888586822212a5ecb7b2e062d4298ac0b9037a4abc2b7830d0ed25b8296cc3f729994abe39894d3255e02e4b5687df0b3a13f42b781bd0b66133c186846d25b20c6c08b96d102be056cb77854f026e54ec3408169262a550427d8b87140a28243ca94bd01061eac22d91a31262166c3e19416aa8306f4b67553bad9e02bc34594b917894c562ce84fd16862d4ca5e96c108ba2d5a0b4c59d07ee18c40b452d9a9a64abc05c96ad0fbe16742ac84fd0ade06f42d9830d2da24b64b6d8681262a142cb679820a5b315645ad8b8f0e965f9c96c53158f2a52f4bd6845d0e962d5c2768b52a55f1cc405c931525e60c7c18d96ad0fbe15bc0de811702be049c95792452fce20ea957c0b9037a5b445a696cf255e2d1298ac7312629549e0de96d0a9a74bcc05c54cd8ab2167428954b5affe4a2a8e4d1c90b3552ce18f924aa5cb045c9725453826224fa316c0bf08ba18b2a18c0bf0341505e8ea813102da0e1ca5981a308b65d9a9fdc763075652820b4c55d02d14cc63a59574a62f0fdc88851c180de056a87ec37724752a669238a0f8b420ddcaaa496d8b4249ba05cc30d017120e61518631107111fe22e80bf2b5502b63a39452815316742ac84fd09aa11742d3841b07ee52ec46188c5116e18ec29e847f2a8204b409780ad01521fe24b4c90d12af0a84373495389ba4cc23c6c4e1015e1e3422f49118ad613b42d848df853a0f3245fc37125d918b60d094172b5512163b183b526bd05a628988d50c7646f449093168173121400585a10c5a22fc05c873102d22b7427082a30d025cfcb048ae1155249b4c0c974282d31cc4236982f15c205a42b586552cc64e6430288ae817322fc242800b11be02e44ab9315063e24449368a9712a62a62488d3fb1552254c55340b991be22fc242862d0ad61684005876909da24442d887ed12d20c7c4b6926d153602e454c496d955202e45554969a62a12124afd1c10ee9237e45f84850c5a002cc1788df12af05a45708adb12a702fc26a80af053a5d54c1a416992be25a44b6816915a9237e316982f117e12142d0800b08da24444a9931506360c7c46f856b153e0af432a96632732250430482e292a72aa4557895712a605a62ac8168917f5aec45f495f817e11741c28903128e25244638d9d2b5614e40d048bf92be18b44368503090a002c23688bf21fa5c5409183f5141e4fee1be970315ae284e151973c941f284c2d08aa71556117405f84d50d0211f445a88bb23aa230449c95ab0f5614e450753dd86e60df49379313079147263cf91c926c70dac98dc67708d54b8615183cea1fb22fc4af862d10da1684242800b0ed21fb487e9401099e5c5409183f525c20c7c98d83852d1a1a0455594b502ee534a98dcaaf02ee4c6c0c852e18b424d8c0bb8191014a4b841c2968d0d0252d2970c0a515ca4c6c1518681070204c4b9148bf92be18b42b5886d0b421214005982f09f243f4b8a812307ea22fc18f92e102ee064446f931aa6df13548d0531b88da4fec54f52e1b05e2a9c557845d070a549a45fc5a126c605dc0c880a5117e2b6c3c88903128625144a4894b116e23746ce889725c122fe22e80bf09aa) (q (ReplayFast.packedGroup 6 0x46c0ad4a6b892a52324f3c38102624baa4ebc2cf29b1261610c8f88910b0ab41a94841a3ae03aa41cc59f0ff31cc49374525910a0f22205c377053a0f3a1fcc73f081614920f7c6812f7504761bb8f84811f1a0c60b405b811e051c2b783f91206250c31d811d060621042cf87f925ee016c08081ef2da220e2420c56f0b664bcc27c80a92dca5b445b6939117450fe6047856f028e0fe408e884100b61fe49798839262a2d42420c11d011e15bc2d984f7108104761fc808f0ade051c08e855900b64bcc3fc8839169a4c2408b8b450b6618c427184e91692106c05f923f024e4f641a091c1277d1fe6398859f24de4f74498893b0636475444c924526a24bda08ec3f9011e15bc97988410b6613a44c2816d06e652cc08e87f916f92616420808f0ade16cc27484cf26120fe4979898517322eaca668b4a930b210408ec08f0ade16cc08e8981abda5aba420c08f0ade16cc04792f3108205b41be8373296626040548b6c930315bc08e96af251a1824beb815d02b6049c4eb484187f221041fc808f023a5a14b5796e5081202a44f39258907320e45a3484190722e8a3fccb4b2b4e2dd23bdc2a307950fe6b68808e860713dc2d9405b8e62167c2ac84fd0b4e1d2c18f8381026260549879533123e0fac01c91d510ea236c8bb81a10606016a0f7c3331b8904be2cf873121f904b60b69486811f023c05cc9031296225c1c2809986ee56ea047c0b92612026427b952f0d361f7cab581ef011e0c8c094972d176e2e7c2cf873100f24a0c4308b51105e2024198863b12563dc428984330ef5023eab5898513022b845648aaf0b3e1cc40b6837d24de24c449d91d5279e2264922819f011e4bdc289812d025e0fe43fc41ef8172026427b85b30a8a150c2a093090d3654bc3ef81ef064621049f68b7f17fe0e0403c9187016e02fc8da8c1e90830c8c9f682bd14da29ac0bb818d031e0e9c088811f01625f520f7cae103de54f454f831f25e254ca0f7c5450a860af40f7859f02ee063408092f711b210761bb829d264107be18d929e813302e498483bd0ed20264b7c87ed0b6a16dc26784e903de1074191972d173e4dd45d8441d95ca2b6cb528aae83df55ac20e83231eea0cc442081ef16fe53cc5ff48419852601c5c1441d95ca2b2456d8631054653347d28f61153e0864ba44099a612597cab5940710820c8c094972d152e321c3988099304e10745a2409986465cb454b8c870ec602642d985450662079cb8c409986464e5408087312e5a04a4c1384e90ec60c8c9848195172e02fc19883b51cfa47f406880990319321e1919309173253cc271949316952a5e191972d02524c245cd8bb300f2167c3988861105a20bc40491d5118218ec49585130ef610ac21994212e7a2eb2420d4072cbe4c243b494ff0b3e1cc46438841152e4eaca5996e715252a5e26784e92e6e05b41be83732966582454b573795462a3ca668aa69083501cb2f94ff0b3e1cc46439309108216cc2a093ab02da0df41b9926f2e7624c423084c723aa02dc0cf53ab8ed25b9c55148418b3e1cc46439309099e13a49d5816d06e621029d5c7630b3e2a8c4aa8959154e18c415180bf08364eac34e8331076a4f340f38317024e4f6446992f702025bb405880b31235321e555816d2e7a321aa7fcadd155205b41b9973d2e6d501eb2f973f29fe04a41918177053e501c0c654ff864649b49f68b7d0e9653fc15696b8ae7f1e7cb9f97412e7a4c2495783771ef55d060bb818f0916166c1bb8c76ae7f2b749368177153606343a5831f2b51524e9ba949309d22eaab9ec6c72c655cee9578f7aae6f2aa4ad38ad4ae574c8c1e756e789c618c47ce93e51f2d5a9605f82a32e1d597e34d9715024657b624a8192ab4f0a8c05f837d2d49210664382a310820df4b2f484195462a9c2ae8631017e106c42093ab0a761a740cd93cd10761e3ca8d4c8795ae2aac05f837d24de547c0cf48418ee2247c49088c1248e12c42c387ae8d531034496884081730ef43b480b910722b4c191972d17521aa43f68c8718264fb69789394990f1a6c26784f109f25b9a354d5c71eea304c0f7c7311f5e05dca1740b9907207bc3ef85b92b8e321c35a85b50a86569c35495ed2ad6169c05c81292e5a2d1c5d193ed17291aa63cf81770fa2063c2cd86a92d1b34dc23555a7a4da569c1918aa506fa5a32ad3c3311ee907be41c81ef2b4e57b618f83231529569e05c972d2bda569c5a398071745569e0948177031a04049ca95a716da303c94d838111225d12af6d72d2d6a5b1c3949283168d02e654a80b90e965b1c0bb8acd031a56a6080953283df20e4936972b06360c8c5678aa502da0df41b987952bda2afc2ae863103de2b342cf87312b5107beb8a96b50d36158c09197ff2fae133c0f755edad820a8caf68aca83df1ca41fa8acf0ed22afc8fd949503de224414d83caae5749b441c80b92e5a2e9434b868306623dcab92c6830f5902e6552816d06fa0dcc05c8d711122237487587290e625ad45664841ab6a01420cec841033952162689484a6db4db49225723a4f24f32b90c1e70ec65c661da8316ae2f0af49a28365039e05fab89d27929415c362cf92f6ae13100caf456f98d36571c27b87ecadcf2fc49ba8c0ca47f1cc42cf841b0aba5b9c3b9831b02be058c080806f25ee48fc22156e78b3e) (ReplayFast.packedGroup 6 0x62ce1258f3a9e7b0d2c1a78f3cb163096c7ad562fac5e0752aebc4cd09f5572eae595d704be09246fb58afb15e00dc01d8f04b15f3bac01c8fe68e471c7439182e8b15b03cc08442b98e320ae2c4dc5f7006e07528a1c5ed03a944f6178989a9f1b44f47c685af228562ae18e92f4aa8b0c74aa258a982620682963c55f258d629e35c8712adf705c40d74d5d88da142c1fb96fb1ab9546e2be951ab14b03cc08358a39b6210e488958a18046005405a589f8042004c05a589d8daa1b6c8b656dd89a65b72c4dc8f7241e587c2e082b8b133058c0af805f007e03e2c4bd2c9096962560b68131070e068a09fc189027d624e2f3861708761b6431a58918bd64734c47c3fd311b227442854838bf2520ac45c1bf178960de78d82391e7557c6af89836a3931e7c8e4452d8a5a14e42215793af2608da8c4c17d0f3e4624947588982e25b12c43c675046d62160b89226a5771d6c19b92bab1070e143c887bb02ca4d5ac40c7311a7961fe2b083230ee961f63f195c6b0f757a42b4811903765b9419e923f031a10340af859902e64ad2c3cc56d0b6161de336866906d561d60b881aaabe361d4af8824d049e393aaf8d8751c720964af8587584b609741288e2eb06f61d4c1b8df904be57c2c1bc255306d61d67ea8e0704a63fb2c39c751060961c646091d52dcd61be8e987b9128a252429e8d9d0b0a068a8e9c58b0b06474c0d147bf836a50ea25bc1a1033e14e429d85890b1612dc96487beb0db06fc2da586b826a06dc0d65869836a45cac33c79f0fa10fa621c83fc868f0d1c1f4586587064b9cb5852f586f64bd2c31c6a31f4d61862b687dd0b69540ea8182e4b0bf1f8c1f2585d82da0df40cf5769824e153cbb45817819a605ac2dd24530b34754addc88d2b75192e325864125215b8eb71838b06fa2f6ab71cb8b070a2ec2a32cb930d462e3a491c8c123aa5d0239cc0bf23aa2304c0083790fae1a74a3245678e72159c4915479810251e2b15c1772dc54fb69f6962aa8e71d7ca3956b38aae5aca9dbc5a5276d0afeba882bea6a70c849a954d5874e5352218c55f086151d626d9474a71f04ac9c7458189b21602a7cc55929f1479610991e4a9631694a58490b89b2242a9efc55727bd4e162ad9384a47b134491e56998b425a62c2bc2a101d56156a2b87d6b0a714dc3df58518cae1152c27c19102ce222ab3bc16d24c247543cc9676b09b1c94172513ba27a44ec3669138b01f04c4c075645ac8a0da2c25c6c73079612608b95b2b08f1c1437c84a2b08b4b4cc21c88d013161061e59801111960fe0c884950a4160f61d794a0aa37162ca8d888eb077194c3c547bda3aa49843dd87bd0b1659d2c1cc3370f1160de12b8dfcb06b1d643c5583383d6089ac16c3f307de1282c15c7910f6137766ee80df1d4d608e1bb877aad4f1ef429b96a6b0431e443dd581986d6166c136826f0a8e1332c0bc4612f3d603e3a888ccb01b0b14a375807817e4ed2c00c8c123aa02fc9c5c1a1033e14e49c557ff82520682a03c763076a501cb9155078682541abfbc047288152d62a1969d296937163948dc4afcf0c7c1c083ccafcb119405152278a0a489abeac24720ad5f3e1bb87aeaf8b04a41919728af77225c04c57b3853a03a2a81d50305c15eb66778241196d5ea6894906d047e42a2bcec1f1234d5d460e89750af33118426457978e6258e2b36c1292cd95e461918a8eaf1f209c44f56e188c25b8426651878f2a1a0c8c35713875e593eb279712ab770dc4add5507810e15caa36c655089d4c2e118930a92c71184a8344eb8a06118427586b112c5161e46091d50b16161ca365789af2e43a2bc2c4612dbd5e0623084eb0d62462c347868d2571519e05f94668d5302cc3545767807222741fe4dc587ea3712bafc0c72f1d5d662cb818509415d5e2a6806caeab18d41fe9749913a23eaba1c9130f655d0605f9464ae7f0a84bf2573d92360c5a88dc2d522354e8615093a0a73704449cd53bd80f24ef2b9dc68312ad5cde8eb8190ae331184273949aae2f1d8c0f382972ab20a42b7cc6b1257157e636397bc92c757e44b156e989d61184358841f27fa4ae4347840523154ae62f191ad25715b9e05f946cad7f048cad956398a26145c1fa81012c4b600424e5609858e03faafec59527992a5e1a08a96a56b152c09b92b4a80b05fca028026abdb0c849a994eca413181490455a782ee593aa9ed4bd2c4a2d7aa90c2451e7553fe01794f38be607525bacb751ee9533603782268a3b013428e54b386e21dea5bacb751ec1524e3828f84a92323ac42c534b8e8e4d2aa43c13107020682a41c84703a9501e0e881cd06314fb61c29638a7bb02a455f53cf877e0f0c7a851dfa52e477a9e5c1ed2dd14efe9438f76a75707440e78364a6f349b45b6537584823d2a9a8c2770fb14c8620d84d1087d4bde30286030a3d4a7ec0985fb24b10eae1d59716a5071814349526f864202a45aa52598ba21a4a91fc1172bf91dc64a288dd0ee147e69d292372e19475e2cb9379234547062ee8692a30b04a48c2819aa30f0dd43d842c18e6e0b028bbc79506ea1eba87ecb8926fe2f4a7c4c3312e413dc602f80269cfb1564a904dc58b425242643c55d2d7d307e9e592e29757045c1a0815b152e01f48d1818b2de64f2a5bfd1f9045d2dd61e28f849693520c24e4a978106))))) (q (q (q (ReplayFast.packedGroup 6 0x225cafd840b16b52256afd8b5b00b62bd43b489cd13a205c4091818b2b16140cae385632e2a1a6c3f69593092a1f14a01415dad5a021c3f640c9836a05c4afd8b5b139a274409a9417267263342b780b706f2133c06180c9022a47bc0c5815d0636029403783c901ce207444a55fbad0a2bd4afd8a9b2dca0de4b778b832e12210c4a59243274a2e02b84d44f072a2d32b77c3a32dc95bb619d83e0adcb06fcbb056cf837e61f2b42c171139a27441d098deacf305c41cb98deabf727344e895fb16de59e44808af4abf727344e895fb2e1261eaafdcb7d318e2bd40dd968517021cc42ac98cd261213a45b38b77083602fc08b83bd018a50fc5c185a703764bbc5a693d307162514c3788dd024e43ac18d95faad0b06ec4e689d1247e49ac08b80b3026e51f2b3cd24301522e02b23c57108ad550609a986aa98b07440e6830e87d317ac1f4549982fa1e7c1d8836aa82f06c48d9535183c2580c31952e3870a04a431652df9d9635266a484391d89361683b84391b0900ae018802aa56b3cd47a882411e2d48c61dc80cf0fb216542cc84cd0a9e06ba87ac59f0e624b7a86dc79106ee4b9c9e84f03a3ba19b491882369d6308a411381d703d2501260fc343298904e60dd813897570c7c9264087810e045c97981bd2da215bcb6594a3068204cc10696d8952f0e041be8b4e915b3e2c3668f8c85cf07440e7836e82d306f402d80c4823305a406280872d5a1f7c0de98d1319e016c97981bd2da20a6caa081192dca0b9c3988b268233045c14d81bd319a15bc27496cb152e528ca4c813300de2eac45681191352307a456c55d0c623ac460f88ad13413ac64d188ad8d0622b25d5c99b1332307a173caff16522bbc58c837b06e60c7c318935482d306f423681692a825b920b4c1bd319a2eac27696ad015211b40628087099e1f7c2b792f3022e0b9cc678169063e5b2c54b94a3040208341a0854f0aa21a5c34586c71fc6409c78190f521ee262c2f680372c5e5b5c758859926a141060b89454975706f4b5687df08da6334b6784fa82d32bcc5768af50e6205a2511c1bd2dc90316062811725e6021cb5687e30fbe06f41a096cf294608041738a2303a2173c2ee8a05143a26ec34986310d06436c87a82f12081288e0de80872d5a1f8c3ef94a300de15bcb6581330a9e045ca4c8a972d9e633c062829b31a2633451184fb0d8e262c013899501522832511c1bd319a13a460f96851442282450a967f0d0659e2062c11725e606f4b6896ad0fc61f7c2b798d1319a288c51280c52d962a5c5d5813331e21e6c16540c594465b3c5ae96d117222f442d096e509f62f7c06284fd162a5df436396cb1262153ca0b42e78432086c0ad4221826a069a062c171267204d40d380c50f8e1f140d280cb2dee142408a8027031600f40ae41199356016c5384087810e5ab43f187df037a634408b81192dda0a7411042b9979e2c4c0548be28443045c0de856f06825b3cb658a97044263c41508a208233045c2b781bd293215bc0de96ad319a1f7c15c811725e65b44c6883412d9e5b2c54b94a3044204ccc7b80272bd2046215cd6cf012202c40118021003e003c27d97e9233e1f0c95a96ca810f5ab43ef856f037a6344c6680872da24bcc08b83412d9e5b2c54b94a331ee5264b77854f02660ae427492db2c8e5b5c048919e857357a41a08221022e13ec05880270233177c1659502810f5ab43ef98d132020464043808300fa06f40a392f3022e0d040c582210b2e58ac97185cd0bbe176c1f797eb0e821a4c17384a103f65a4480f90c91dfe4304847909901e61db417882b88233021c041807d037a15bcb4e811925c60d041105901837a528e08b94a2b1ff08dc2ec82cab1fb1d0417458fb8b425dc2b23c7c31a6e591c2cd58f982e226544c991a2b1ef125422596e5082163d61258fb8a4b3171c92c58f3af9a4eeac78c1bd026e5db497158ef892e1a5abb6c13325695d6e3e1975aac8f469425c846a834b0694bb653c78abe55128bad3c722ea44543669116a78f446489086d9224d4ab69569551278e4122956cfcb1fda08fc7de413982720cf495692c50a86591ab34d1310eda44929efc4df07ee4f7a355c6ab2935557e20d84d9017e557a491c4db124547fe378966885730cac8ff82b891fb21fc47e58ed805a17a421c851107fe5d2431b58ebb1d6400c2f88ff8b1d717e42f99144aaef06e4abb58e98aba13649a6929b267a1dac96358978d46625ca1158e78d46136c3c89665121a6396460926124d214dc3db58df8372637ac71c1172a0563863f5952eb1bf0634ac8813f823e04fac6ec1bd00b5626627893b2a44b1d5c3ee9224a7734ee42f1579989d25e62c35c1b70ade6264c3558db836a494ac6cc7e531a9635e2b698d5836a16d2b34c6470f3659a2c4cd8990351634e1da94f6b1a31f74b5658cf87724ce2c66c56f0b65632e09a926b822e0d1493558c99296225cc1158c787424ce20a8c12b06420542c62c31d2499630e3a38323249d63068958ff3317f091483758bd82823e22a7ad4f50fb11ef61c287bd269d15de2a5853f0aed5f663418d26a79f1a3c2f153bf925a5f62472c3eb11c94a1e9df9287279e3db2c5dc395046d1f5e3ab87d68bff17fc20a58b988ea10d41fe53759e524dd47c258b79e7a3ddc1a583511e7562d67bf82411e89) (q (ReplayFast.packedGroup 6 0x10a42f78f4905be0b547708f3b1e6e00b40a5825501e63cd40fb8f2b00ae61ba8f9d5211e2a082cc3545efaa423c542f78f2b03ee61aa2f7c5ef2a423c54c2a842900ae5bbc770802d029601ec40888e91e76095479a820f1e861db48f9513d81e644f2b77c5ef2a423c54c2a842905a63cec79b825505e23cd41078f430eda185cb77937cb0ab548478a98551aaa61ac0fb820b1e563ce4c3d8f3f30fa3d243d48f3ab0fb013c30684150a16147416a8ee11e6e00b40a580f3315a44f4411587bb0d6548478a820f1e8607dc79598551aaa015c1058f39006210e479d87a91e920b7c16a8ee11e6e052c079986f80f644f44055855b0aa61ae79a82551e756156a90820d1e2956ee90b80390a2256eac20d64d03c1581e30b80592c0d60de22588cd01114d4630b805926a15fa6214849528995e3e00481069f4b228c408807a9bd73e946f78deb049237cabb8cf151e4a092478d5753b16a548612d9520a907520c47d57138c2e4d42b84d7091e2a096479d5709848e090c78d55718c6e55c403d56efac0618dab69c8f723995a5e73c8fa50d2e1c04b4b52b584161e127d7c1232ea53e967d28f45048e3dfa7d2c25f31653dd67d78fa50eda3dd273cce79256a57ec1299647847a3ceaafdcdef047637aa95ace791e6a37b41238f509e97176434c4e799cf23d2c95a823b306d56eebc7810ca43710a40444f4b9cf23cd478a824d1e7539e6adb86972436011c05a80911cf23cd4adb80dd1e821bfc7a5521b808e02d4adb86072b7608ec63a921aab77181c63b921ba43634daadbd5b72b763d1411d8f7eab77095411f8f3aab6f3cd47ad82491ea1201e0948561064618c42718079100e4b1a8f4c74b23d147beb9c91068a5b01e419184e30c620f34448934d25360cce29692c6811f0ccc0478c1286670ccc3b483bd037a057402d95f5165a05c4b69433386662b4a047c33315a606f402d8b2d0ade045ca93808f23dd0cce3b483bd06461584add8c130e62167cadb8b2d06662ea4b6d893b126e170c44c88dd2b16144c875877317e210e443055bbab7606d4adb8b2cab771da41de805b165a562c5f880792d764f5c9598b7286672f4c0da952715a6158419196c724a6304c5b9874b25e254c2047cba90636023c596972d24962b4c1998b72811f0c6c04792bf16e5023e3ca83730b3e4bd444792470f5e1ec439881b5183246dc04755b7ab6e2dccbf99787175156debf98ba92b6e2fc4a8a807929f2304aadbc05b037a2b4c09497f317525e1c5b9874b070247a441e8891290e5f9c05b80bf054630348c98c16ab1715ac3df956d8fda63529a9c12b26a52336b6684108a6706f4c6645318a6614c446654619086252c41f88c7017e518229ac94310761e6429a9244a717230c41d938aa9a315c43ad833729a154e6295815480e301d4038550da7d6022401e818aa96b013cadb54a180f2136407353f3a74e154a86dc38521b54dc61c29677269f0dcc9a74d1f82da0dcc0ce4b83815e1a2c2404b8188ba5dc25bec31f25e92dde95997ec96df1564398874726e12d9e6628cc305e232725adc6d10db6347a5a6c381070e2e3a57ac32321d12a6e1b093f293a355b4c2a49cf8ac613b4b6083dd0b61273632b9646939713649e2493f88520fdc26f8df1291a3e4244ac55d0e6254e2041c08302c11cce0d898ca896707f4149430d82520c8c49f40c9abf62d6c0648b4d02ee0c3425987331702272c0da81bd15ea2a6c44a8b7d0e6262045c1879f075e1f641b58369053a09bc1688377215122560648b4d139605dc4e885632d6a602c44a87370f3e5c4a4e5c7430a92150cafd8b5b0e662e04259831b01922d340bb89cd112a1e7c1d7859b29b20dac33b82cf081652d44488b7d11ba39f244ac73317020c340de95fb16b62a6c0da8af500162dbc0648b4d02ee2e0c3f698810b622df43dec123307d1cce1a184b381922d342598a9b061a05dcafd8b5b036a2bd4094829d06ee1ccc5c18791070a1ef404c869d111a223c8ea92470342283c05b80bf16de5e645bb473386ee27344e8873306462e042b687570fba529c67f878b30ce1cd48d2946e8e671e7c1bb829d025243a420590932e221f744488b81075e4a6c430836b01b609b475744b3837a0c3639980c9169a05dcafd8b5b053a0ddc44a8b83010e1e7c8bd83b130c22a6c2a2854b0aa261d4a508b810b66166c05b869d097a0c8c267845b16ee0f3c18684b2912b1ccc0648b4d2bf62d6c4e689d1112a0de409d987528fe047c97748958f220ddc14e83cb111a223c4499261248e206c3dd8a0f0d3a2dbcb19930916ee2d9c26c96c9252602dc09a80eb00f22a6a399d5fb16b62bd402d8b810e660a741bb856d30c216cc5c184cf09d20e14c208b768e672dbcafd8b5b06ee1a5c3458f7e88d719c423545c5a5365432064c0c92bf62d6c2e2837d036a2bd22e2c0c9036a2bd406485c5037a2a6a2e2c16d2bf62d6c1b98129053a0672064d5fb16b622545c0986117060dfc0648af52cee56ea064d5fb16b622545c09861170615b42d984cf0a462df41b980c91536156c1bf859f06e61e544e789cb01322234447889124c222dc923934d27461eec2bd87af0f6214dc3a6874f0cba2dbc39985c5261223e45b380790c66110a44ad5fb0ed222540ae8a9a912b57ec5ad8323112a2df439896db127a) (ReplayFast.packedGroup 6 0x8c00a80252ce226241bd83bd0692176c2ea8533010e133c4d986c907761a8c7c649a38fca5ab2328c37f134514c68de93208a5f13e4328443d8b46229c29797d0828b10f45248a5d06e61e54c6281450a0a0d2421e84312d02059c5248a5d06e61e542d18a5f08ba1684c678531321a26aa298c37f0a6a14c44534a5f8a0a0d2421e84312d02059c2b68a4914ba0dcc1f785db0baa297c531899f134a298429086c91356060c97d4a63b1061a8cc86852314c9051600a8025004600740a289890e864c4252fc59f10e2049c52f899f325664345284a5f94be29862b687e5254d297e52f89ab0d460a8cc664a5f86fe616a52ec9b302520df4b968d1f063a2754c8682a314ed29262ef843d0692176c50ac7a5310927b621f85eb2785271e09594ad2691268e3cc86a30f7525be4ea814110e110f639e843d0862008c00e87dd01a21b961b99534887b1d5c39e814508621f74c3c84cf0ada1d5c2918335134a529c3c5859f0e5218acb6d893912261b944d59263254e266c21e899e8dcb0a8c37283b50d3a5ef20a2c147004a00740a299208e7b1f74c6b4431ada21cf4531896f14c21f742b68757324a27b4c908127086228541f798d513465484922883b248e5c5419a8a5d26661ca4b6d496f8e7a298cb68896f086228541f783231492268c52f89ed036a41044e3874b2e2a638a52fc73d1466298a524d6d112de10c450a83230e7a298cb9689ed14671e7c46fc177244d21c63ad99208e7b5b444b78431142a1cf4c918a5d10e224c449b893d24c2237444b96b13252271c530875b0ada64744d1838511bd21c62188a1506ee648c52e859f10e260ac3988a610ada5b444b783ef002a00743418a5f0fca4b3c9538a330112292403c83f71b7d648e1f797148e7b5b444b78431142a0fbc1918a613246297439e9688b2475b444b78431142a0c8c530856d063a271c3ad991d1346643452f859f324664ae1b9967726e205b449898830da260aac94c3230e8e39f2c93c7a908f96496427941f2a415b460de96d0b19705dc1dd56d1a5e6271cc6589a3010e298c9c896d113d9648ebc389ecb197021c2b781b7026a5bdcc6589c70eb62ddac65c087036e15bc09a82ed31965fb2c71ca5d311339f43988921248e5b6aad4c17d244d10c6218924314c20fbc2ef85cd037e0e649778a6302024ea43a3968914ba54cc8fc88d106360de452f92ff8fd60f92218d24314c24bfc4e3874b004a177c16595e912de0c8421889a30366622452e95a92486177c97f80250596648aaf4c3ef0bbe0cf4af498e288634bfc4e3813113da490c530843126fe298a218d24314c20fbcb8a8a5d0e62177c0df92ff138e04c42d3874b004a0b2c04387e312de54b41908a3308620404c91c33b2a054bfe97989ed248629844b7839d1346649497f9922b24b490c530839f3247242453159218ada5bdaba9d7532ee1647e3ad991d82825bdac8dc5910aa564661be8bbab0d704a4c35522f872248bc1175917a40a4a22c8ac5e90872354abeec56d0fba1e0a1f1c28307c5233624a88cca8eb0354761533da8ea4cf29a1c71d2fba1d02258c41b07ee117499093430961644e0e2861910054d2e318934ab22315141d098688ff71d2c1c081310ff547a68f488908ff74e443fd571f80f2157c18e85c58b8a055298ec2a307065a9c98e5537864204ac3a583832e3e54dac81c12925a60c74c81492988ae114c20391a8895f106c26b86a3095e4fd2493c0790c62138c9608927125246f42e18332a80b569ca02590f8b36122ca01590d8eb60cdcc78590b8eb6194c19b878ab2130404b3652ff837e4bfac83c597093564162b787eb30d957b609495ecb20720b49635873826253bcc3959018fb6371a93bc3f724ed63de1c192d3063a4c72c78c56d0fca60eac68c4db31a1639639e8878ad4f498446086a309b65a9ac6fc56d0b6963461c284b6b19f134c340879130561a8cc728930aabb5574ab15417826a505a25bc6a328c202fc25b52a182564a82c66c79106e60dfcad0524d86e64932998c5590e624cc2c5ac0b706f261d2ad0d2e70f75508e91491cca7f3508c22e86a32b42639c4a380d527f162ce3a387910d021684ad080a52b210c461978310aa17106c35180bf2a16532a2c0c5810a7a1614a6558ad8b0a14f2952c55f254961f62af8620a88702fc26c841b0252510c963587b89b250d2c35c55f00f250d221ec55707ee134420d843c8c7b1d6431e878aad270404b49436f84660dbaaf3c20f05c50fa601883e8aa43007401281452ded48f608b9750a0330fdc91e5013a026406c1a79018a7bf0aa41f353878b3a4f7a7a4d7fb2c211ba62fd86e90d25214e33388529bd7199caf348f5892a4e1a2f7d5210bde19ecbb845efb0d63d242f7823f049219ec6f58f791ea23db4106820f03ee35647be8f2f0c2e015c47a8f7b0876624c47c88ff11ee203c0f182f11ec60b4c772986f829600b403d48f5808e125405a88f501260632c35c5ef047e0924a90867b2ee2082c7a858558c2618d4b69d6d311f1580e30b86352c064762b77c049241a500ab02c1c7011a01543f751f391ce1a9a7a4c5ef047e0924a90867b2ee23d44106820f03ee35647be8f2f1dc3185c21c80310be262448e686852c09354e01c8d528bdf548478a85ef1aaa0834c3545efa3e63ce4a908f1530aa))) (q (ReplayFast.packedGroup 6 0x68c21887b10ff202fcc2e884312965aac0b6837d0b460fbc1f8856b126606f4b528a7712f61d8c2b091830252149c037810108a25abc26784f30b5e299452884fd0b3a11742c6878f283124ce98480a914a2023c15181692f8a259a3fcc7b11dae194425a81450ff24acc456d309133e26ac2ed85df0b9a648c3a08691134a1cc47d447f9896a15ac76b86510346051421883ef07e206d40de89ab129e136c15183230ff216bc2278451043a086c84a47f9a31a267c4d585db0bbe1734c9187410d225a3c4d247b19dae19440d184310f6202fcc2e91d5111a5a945be80c88f633b5c32884b50346051400a8025004600743d880c9131215ac0da87f92612254415189c506465cc23d8ced70ca212d40d183ef0e960c7c45689ab036a4c2452897150b421ec453248ad828a068c25a86511dae0dec18f8431263a5d1426d82a31122237494d8933063e15ac0da98d52612562cc4281b50bb617343e187c50d223dbc7a988ad130924ce1f783f1136615ac043894f0e3624cc2804ed985460c7c1e64ed7a8da12d23fcc13526720ee4bf647b18f621fe2499c06f28151ec64998e7c8ca3051421881a3096a1ec44bf95f5010e29c453c865131a226ba3d8c1a3028a12d4218926914d2167c3d88931127a475444b9281135e06d495998ab13a51ec61b9879507de0fcc3d8867b1dae572c279849a9daf06d43df930914e2558c52c4e858f320dfc35195a09b9b1e542d1845d2ab9358645b91a0896b0d242828d61096a35260b8968096ef0c749634651836a15bc5bb44b59ac235240d18145086212d44d58a7114ee5aac4a48d9d025912d66b081a3028a10c46e68a4314f226bc20d84d70ca21a8c4a388c7017e12d26e6cd61034610c46e6899b13665aac3518945128e4d344638913267937360d185db1a9217546b086c9028a5fac2188dcd0aba3e3c3188431004600740688e851dae261a742c631037a02fc7424dcd948e5aac4a38949118e3674a2789650a66133ca334d61834605146b0808712ca290c2b09923146e5fcc39896db133624dc0da904111ba60544e14d619a92068c04381452fd6005400e80891b9a06d49599923077235844bf897b12e625441b982a32bbe1cc418f837b26a9358603c8d611ab60dec064863113a537360438015003a02240a297eb0862177c01185cd01a2648cb3f87411db23e3c4d789ab134a01e431887311b993e3e940883f103604a40b6837d09b201e405f955f230650d407586d514e13b662ef85cd0e825fac4bf894f12f625cc05f95df0e623b626a4c1a3028a10c4011801d1f1e43d4a5680d1010e1f7c2ef85cd32461d046a4897f12e6253c39880bf1dbd35262ef85cd32461d04b3f8015003a021c04483ef299626bc9de84d900f204a405f84f71a9250d2a65c015003a021c04487df2fe6269403c87311ba552b63ef94caa1eb10c40a283490bb6177cc9187a5310a52b4ae595c506e643d2ae5ca592e0626baae2c5df0692176c3d298852b8a267c4d996c313495716054805b037a259aa56c5df0692176c3d298850a0a5a04c9183ef07e613dc24e8533030a52b44bf805b129d52b61b890f514f226bca10c29d26e143d6b5b89b321ea26929dec41b14b226bc26892faa1eb0dfc87a4b77826a2dda7c7c1a3028a290c7c7899b015228ac27b85332fe625927c7c145148606d495989c306f64ef43ef83b91f1d4ef6c42878f148e0dc45d55359a0de42ac11f912a942b176c2ef8a14a4d31594b4e4539ad5e0b7cb4441a3828a10c4ae28a21034649a44ae8a2507de00541f88023003a1e54c918a190b3e14e43158631141215ac22784f3141a02a434094ad132a59f40da81012dad14e6512992314321cc42cf87950ac2136c1ba87af0a7224ec49b856b116223749de8a088a7315843d7853912621d0c29b874b23aa2304b7b9421137a05044ca52698232289229cc7af248e4d620d1ca21086205145128a290d461e649fa8945269a251c4638913267a28244a48d9d09b649a429c95cb02da0e2c05f81a2ab9710c40a28a2514521a8c3cc93f5128a4d344a388c712264cf4504958b132949a693484b5141a02fc98481b513294cf626d855d0c62106c99e55c5828a28941a484312b8a28a405680150a0a0074c7c9680a8db0fbc1f8856b09f251b2ae2c7df0862005400e96ad12ba4b3c504808909b201e4ae28a0d09ee3722ae2c4310fbe4b3c50484d908365ab44ae92fb132a532eae298d4a5f705b497d54ad82ce46f4c7c52fb82525cd2931c07924c615c4504526387de0fc4037807930a228227b2c39d2d093cf67bb8f3d1ec9297e05f879909b6297a922c16d2f8d3e36b3995ca887b09e43e94145828a10c47c6924306924914b3889bd017e625441f88c7107605b43ca9263141a117426a85a10879498e3ca9671137a02fcc4a8a611442136c52f80c514513e360a28f8d24860d24922ca4913293e360a284311f1a490c0b6895d0f2a489e2d091bd825260a27c6c16d032a051421880150046007405f80d1237a2984921895d144204a426d87952996297c51487dd231a02247c651bda48628327c6ca0914c701e46a64a5f9086252c41f88c70d460e2cc2984b494bb1f743f28a76828b29740a2816d06fa10c405f9859033d29761a48a498ada14140b898d50fba5a020a2c431028a253c4d189ab003a) (q (ReplayFast.packedGroup 6 0x5c40da839713ba0c8c4389455324626e44f9874b24ba54c2438c58d142a00921cbc0250b1a05c428283a52d0106ae0d9839702fa06ac95191888b1b0094c6d802502fa046409c8769086216342a281b510e2635446f969d0b661e3c3cf84cf0fda55dc97780b7020223144a8894f130e23444b9495193aa23444e4494f8ac21d2c190953314da1a8cc4b98b325ae106c526930903452316a1f80c9130a29944bd83210b3e5142438c871086204e401281190b1a06d42a2817d0b460c0c3b483ef0bbe173400e98d528da5a743f58a090e8228644ae89bd2cde5434398938f1b7921c6012858d036a15140be8871060662840c748718272009451983bd0b1a15143b4956c8b1b00940da92930049046601281390232175409c8769026a15bcb7b85df0ece05c409a81b7286d12be4628945095d14be3a5812b11b5147e28f82df0a41068e3988a36804b648c0d18995027203144c889a50e62167c2ef87690b9a1d0446f878f0f3e26cc3a380251cfa248492397ce804b00540128023003a0c7c191898925ca253a0d1c0c5132204e4c9181bf134a4bbc1cc8559020226cc8fc874711a20de4a9889ab06364bfa09cc1392486068c2c680c5132210c409c85db0a5e270c2ea86c9136626ac4ca86a306ee26ac2ed85cd0d261a0c893452f8a5e266c530899f0fca0fbc00a801d2d5a253c04480791b7e0fdca8a89a48347068c4388a4912a2270c5144a498f6a068c2c681390862176c01185d5003a254452487e514421b2435180d1017e136c7444a4992a204e42b685b1099e297421881a3017e00742c6802301a204e41f78a4914c214bc504966f1d9129760d181390b1a10c41f78023003a5abc08096ad12ba034405f8a490a5e61f45044a498f6a10c42ed85d514421b243518edc92a3490c09c4871834604e4062924313b9068e09c80c5086225440d1887114022924c8089f894931f74b3889590eb602fc26d82a30e722054075807929a22792438c1a302722544b38858d0862176c01185cd003a21c436589c301a202fc26d8a4914b61a443408ecd1db616bc7434a49930e005400e89db09e6291c04480791a7e16bc6a649db87de0fcc2ed85cd0d26126a438ca5d109e643453b41a3870a04e44a88871024e10c405f81a2938b1e443dd89471226276a4a8c139018a10c400a80250046007452489b912a25dac4e198d113a912de26d84b69387489409c495192a24ebc4ea495194c2271429789c30fca106c97196ad12a129262c68139018a292452f8a0107021414b5889491b3a5a040b3937a94bf15b43ab87dd2d5a5482524c139244a04e42188a492a4e261c18e8381026202fca2181a1148e4754297888d2e8a29da524d6b1129236741c08131286210c24b7c4db124622b24b2c4db28c121be1bb98c48f6f02bc731458d836a163409c80c50f6e2594c308a0112de21bc4c3831d025656a43c7837705460f3c4478891248e4a6c9638a472612296c2d0956492cb1edc2b68a5d31a91ede52487b50ada647c21885db0baa05f443787b70d961b241518015003a639c52f930901121a8c15184db07de3e546b28a7912a225941c184392d4e4cfa53cc07913a6270a52fc967138a274e18e931c8f6f1ed41de8791236e03244bd87b7063a04ac93092cb0a46156c532458d8272490c4e9856d323e031421889dd137a288426d88df0f1e1e7c514858d0d465d0c4a349d38ada63624d7c5cd0bb61a444f4899113f202fc3408ecc92ff15c422a48ad921a1eca3dbc0c914ee497c510458d8d461d443db44b58e023e7a09cc0c513fa10c40bb84b5027202dc05f9577135d04e606289fd096a0e5446f879f14f206fcc91813902ee0c444e9875112fe29a42ad84fd0f1e10c4011801d0b1a03448b9854531aa16cc3f584cf14e21a8ca089447128e106c4638a432ade4c2452c458daaee26bc1c68e80896b03144fe813912fe10c451288df0f3e29e4c918a690ab605dc25a89af036a4afc4e9831d254112d605f8129070a068e0d08145a3aa610a09cc0c52a4e27f2062c13903460ef40a283490862176c2ef8505096a64140628a7114f21e94b40988502ce26bc05f8a5f0716067a25ac1a3037e04e40a28431002a008c00e897f096a16349848a43115a0e944d7808901a201e405f8d3e915b10c40a28139096a29c40d181bf0b1a4c2452184d70692176c2ef850514f21e94b40988502ce26bc094950a8b1b051409c8a710346648c53481bf0862176c2ea85cd14b21a44340858d0fc629e436498628b1b29c434083ef2a5a52fc52144b5834606fc09c814508621fac2c692cf31c24ef4521413983465edc0d184b5028a648c09c85df0b9a1d0445689330fc635243a393110e6225ca6a4c73114d926163988a649267648c2ef85cd0e8206fca9697eb06763dd2456c1a3037e0dd47c1413983460514456839b027122b61a480250bbe0b2caf447f98bde3a1a25ac1a3096a64143fc84b5034605140df98e1133e253c1f780150bbe173400e946d3246266c04489a50e820fdc03c87311b791fe62c684b48f6341ac829824d1f8d1946832904d049a3f022c6c1a30a4f1facc8898d4896b068c1a48505096a0e946a444b5828a068cc9184310bb6177c2ea85cd135626943a08731096a266cbf5863122d61f8c36489b30d46459a25ac1bf1159068e76b8651096a) (ReplayFast.packedGroup 6 0xc4c4774c4591be32ac658825318890c4e1a5831319653b762a5853f02c206240b14ed78a06151c29f845508ae12544a04c19814a32f246fced7185e0adc6448edd05be318c01681f70416083c64d8caf1972015c30b8c19196a10e446f880b11ee078c17882d51959306602b82b719120b7c631802d0a0647c421482d511be30646564edd9dae0adc64485030a8e14fc65f8edd03ee082c1078c9b195e32e42f4876d1df225048f88457092612546588cbb04be311277cccb90c2e30bc02b82b7191232d421c863711f223dc0f182f105a632b276ec2b719123b741058cae9dbb3b5c6178c63005a0adc6448503029607dc1078c9b1972015c30b85e90eda63b465a91f1085255c276bc2b7041a3222768c04324113b262f68df78c2e18d26f1d21709be26ca6e1c61d1b850ade6f18df7056e32bc10c8cb9042e07fc6178e81193517de28185f693a310e44e84eb38a7e1c04a884e81a846450a65ec59303210ade65882b71979370e28385050bf65382189c3d719810ade15b8dc318e50ade65882b7193609c42c9859106d6141c284831303ce0b2a189ccb3077e0c6c2a4854b195a0c4c1a582ef168517de2148439087632d45358cb6856f0adc28185f70bf217cc2f68cb5197632e490c95f71d6631122fbc2b70bee09dc6fbccbd196117de65885f7197b093465545f78bee37dc65a803b18ba58bc65e8279056d381e16b81909bef37dc6228ec9109a23a415b85031c0e3a0461795f708964f0465c94890926185c65f8cbb0eda18cc36686db197a09e46554e819d020ada764c2b700863ace6178e8181a6037c62e82771955381e6fb8c45196e3a040218e069d0332dc622884d11d2163c2818e811972185c759842916921042759c6350c6e1b2c36c86d30eda32ec65e8cbf1d13180c0c04e818a0657dc703c0e1185d37de42688e91096203c28180491d0232dc7038cb92bee17fc6178429005e015c46f8df69d03012428188f5092a32e4be484110c2e32fc214876d0c6d381e28192191976012430b86d90c6a18cc214876d291232fa6fbc5bb18c517de6fb85030bed0ade28182b70bef17e42f985f70bda32d465d8cbf19724864622824f19561bf4c79877f19810ade15b8851108e37de0ea8de3806e00cc6318c450b77062463942b799660bcc28182b7241e21146f1937d03c632e42dd81d5007600bc65a95f7185d378e281800100ae07548a18c2f0bf232e4afb8cb4856f32c465982f30a920c6c2a581db062e164c2c885070a120dac1658cad10520d2c2e082b69b870f7c6604dbf807a141428480911ee136f66de8c97049232226dec25b048232ea6c5cc67029630da618cc65029630c26b2c53f0b35354e30c96171a9b52443534d49a22e037475e4c19a27a202a5c0c0f308b129e611d8e4e94ef29dc53c8e13049238ba53cc25f0496412253bce3920a2091c8524a6d94da093c12b823d1f8929b65368e070472388a536c23f04a237da531ca4917a5297e23d8d0a88f311e46864a5d8a06166a52dc55725b912fe2a384bf0b3529260478c18948f137c5e24a379df2362c0a5905e942b21448f382b686bb0d7c1ae4a019bc638ca430d0eb10c1277639892d893b710e46e149d588720ffa4e8c031312126262cf898882a315840a845d58b4217520e0c55f038127262b193be938717c4c5c43478fce0d1a4b3c02312cd26f63ab97dc8dd3199c37449b9867a48f2015c06f00551aae23386aa936717d46a9495982862562050c0a1263526be9ad802493371e7cb2742bf86620afa4cac18525b51e36150878c93230034bef49898ab24c3a4c3c4e1274125ee270973e92e74abc91d4967804253724acc081279525461c294bc929f048cbdf41f383e60c5a499c7a128e5237e0a5807a91a3012490c84992b2a530a462d4c7219d21c636780c88c43166c2a581a88bab13545c0458d9f46163436886d51f4116367ad86cd1eb115562f9962e8863077c192416996221cc458a4139a2f6154494741198d8e48c2062c3b90d8e033c4e892310f8253d2012c119018a549c0128139015200940ca81390ed2031446f879f0bbe17540df83110ece54842b5855525de0404218816912ce28ac0e0c4d90c4105a60ca876911be1e7c2ef85d50b9a06fc18887672a420fbc1f985db31c21a4c24d85a9126504660628025032a04e43b484310bbe008c2e6801d0232237cc91879f0e82286439880a901a2283405f8edf0fda13dc768946d09b2282208cc025027202a4c6e80c511be1e7cc918025032a04e42188023003a034408c80b9130d046619185df0ed217343a083ef07e202fca21972f14b63524523829d1d6615ac2798451042e3ab2062c169037e04640b487eb0382176c0628a01027210c42ea89f90d921a8cc9187690bbe17344f987410e623eb20e0c1690fc604620b4c0c5023200940ca81390862008c00e80d113ba06540b489590646510c4f2946d13f2136c02d85af13b626ba0b4c56f015206f40b489e914020c0cc6889f88233031408c8025027210c44ee96ad015225644f48323231a510c4f24119823251b4012819502721da406284310bbe008c2e6801d01a21634b5181c113e61d04ab4458d93ca02fc00a801d12b2022453143978ad661b208cc0c513f204e43b4986d037e15ac4f297eb2acd009609c8119018a16344ac8561004a)))) (q (q (ReplayFast.packedGroup 6 0x30cc6a85b326be2df4bad84cf181e224c3ec82a31036621cb4b80e88ff70ec43cf8171036a0276c34813930ea152c04e473386722db43c883b3164e2eacc628c110e662b321d9ca4d14960ecc60787fb182215b43f289a31b8e304c3ab987923fe49ec9344dc793462b341d98c0f0ff630443f292cf17d6640c19c8b6c93470ecc60787fb134630423fdc3b3181e1fec609923b0fbe371c5b643b38766304492e928f1599497695183b3a4ba304c3ee923b16da213c5d1837d076604a43ee884f1746347e1518d1ea4bb0ce45b6838525a62234c11523b810e2b3491d8c1124ba4a3c607523b810e2b3418e923b181e49a63ed8acd0d6a301ca218beb09f261e291dc087159a0c7409882a32e5248945d147fb8ff62b349798b6d053a0c7ca2947fba4761fec5b6525da4ba4ebc60987fb24d14a3e151830d2f8a304c5d186af26f14976bf98ba2a47704a49bf925c87674bcc566433987660ce45d143b3a57e2c9c1bb83850f2229345259527159a630c91d433986fe0dcc9478acd0672293452583b3164e4dc41518c0f321a4a8ec6e8c1086730c6c19c92ed18214a3e1b987993186304494782a3321a303a947d28f06fe0e0c9348ba2a51f1e4448e8b6d251e2e8c9b892bf164d4a3e3c8891d24d35e1c5b6523b98223dbe1d3833527363dbcbbd930b24e10ea63c8856d236e16cc91d8c07075224745b692b3164e4dc492ed78717450ea61bf8383070a2e8c5b683a9164d48ee252923b09f5494e8db82a3181d247692f831d123948ee984943909f248ec6078acd31a248f659383bd0e66057291dd309099e13e460782a331a2274c5938b6d24a605045d194c106fe4d3a918c5d526ca283a734ce6924623fac12f8e04a463096c12e8e4c9cd339a48048259223d4886050835c8a3f47ec28f5209837e638287ad6af092a5002867c24b20dd194632890f50482433a87ad0f51fd146ae120904aa31336341208d7ea2d715042a18628a2cf29e485597d51c7d38ce84f8e33048e412a53cca7920de094c71450f58ca208ec7e850cfa0ca08e48505095a12a3c5678a8241049a3cd278acf1704763c5284acf1b20e33cec11c8f50a0db5e84836981d215541b6aa3823b1fb53f561f883f3098a00927dcd2ad20da3ee411d82551f893ee67ea82491f7141b6956955104b65c023f9c2c30fe53d167238e31049a37fa52dc59d14b5389e0e786ac9c4700ec709c5f92c5d1ab635c80250d59146628c8e131ca608f48364e1384a608ec7134a79847a08ec72a4a7794ee384c711823d14f1388e709906904a6388a709c25504ae08fc70c4df9a8fe46aa240c4dd07ee120269fc5ef1e8929b65368d3f1bf20974c7a4df99bf20914709505fb10e166a7d6c29b01ca03646ee4fa99f423e4c2198f989f47171c9f14f9f82ee0daa7cac6c30ec260f27c7c4e90b6d3dd617096d9031a0064b154f3d921a1b8a656cf3d316e32b41a68f369ee31d5c3e94f6f857a07c41874727858a1c9a77cc5b30b6e15b43f64d3f94da3f5482882431c7134862cf879106461d1c39893611cf9345e54b8af706f62c1a041c34101051e0e3c185af08a5344eb9581549983157c9a6929b285a10fa65fccbb00063a0c06c8f56997732ec06e80e51a7d32ee6ab80db1cf532e67ab8d5f01be37c225ec4bd09f532de106849323e2083c22b4cb58486091c6474cb38f224ed2658cda31b020d446cd4caf8f361e7493c958c995b62dc7b142ff836e0bfa655c5e70cba51643194c9b8eae15b4a5385fd0f15322683890d298e7181cac743b38766550252fd675274511e623c8a5f1a25318e63186d10dba345a631cd230dae344a62ec3432bdd311628385030e8130be28385032c612ed622593c091bf0164bfd488198da34942888d0c90fb0bc4064482b84ae33d23ffc7a91a4111262c78503128247c4224849e8a0b073c28385050cda181c2f145f7864e17a643f885488f311dc23c45bb8c2617a43b69220865b18644144313ae9218d215bc2b70b76311215bccb106ee0c4c6318c451962237c65582b71912164c2c8850304aa0dd465d9219196a0cb416682db06da32fc2888b8c865b32c418982b719120dd463185930b22152c29f8caf0bee32e410a8c2f02c2052c19687ff154117de622850311be32ac6588313056e322412a8cbb243232d40e585470a7e18ac2f585f71b7e07ec62e8c9b0c2e583442c88e9105610a42278635092e5eba415c8df19560adc64481cb188a36fc62e81fb19365834428889d0a0632c412a8cbb243232d44158433196e125c34b86ff198120ae622850311be32ac6588313056e322412a8cbb243232d41ba8c630b2616445c389b30fff0db416a8cbe8bef18ac6578c63056e32242a5853f185e058476b814b0bee2ac2189cc63056e322418982d5197e0cec65783bd188a32c415b8c890b26164428185490a7e1ea465d8cc1243232d4288832d029630bc639821507ae32e43c4837506d61db45da432d988a32c43d48cbb0a06486465a851100723304086882b0ffe228c4409217065a11b43b686970df232e2189cc63067632bc1de8c45056e32240e585070a0632b418995030ed20cb443d887d11ee2094c52802d185e36fc0fd821518ba326cb068cb886270cec6578c4519620adc64481cb029630bc6398dbf03f6085462e8c9b19720bc4b06885123ce) (q (ReplayFast.packedGroup 6 0x4c44b21816d2cee1e6403c8537107622a421f8471114d515e57a90ab220e523c1dd945716262cfc54497c33186534459e54578ad616c42678911215633f4a2b94d1292e305c0548c2aa92f14d4a48c68b174914d60b687990a6a220c11f8354a8af2f3c5f28b8f17ae05b43cc85a108ba515aa47c6d1225e0a1411f906e95eb2bd4a44c69722552bd657a86832906441c135906f2866092c1228e551fe606249ea820b1e1a36c40a590e8a9075244a47991917c92ea6a418bd306fa2ea257ac9110d06522488383bb04d609dc8378ec3286250cc1228ff329a2082c57a91d0a9135244b719489291e2f94b818bbaa9232c4c59f837f1609523e1c2838b171d522660b9483870a0e2c5c45473837e3e12a33c16d3061519636d91f58bce5c4a2e5c5cb23e9518e33a87a4a8c34604064545bacee24c2a2ccb8d0e622e42a2bc5a7114e20ec46196e6a8ab17bc7bf5453849e3c6aa23ce431fbe090c82d5437807a516aa1ad561083614bc41652f7a5ee4bb27a5c5cb1e9507ce3b281f2a8671a0c3458acea8631a0c3458bcea85b2f141fb8bcea8473fbc728824320d5507e3458e6ea8330e34c07540f924e14ecc13540ba8ca2e2a1ecc3db07b23e129a5d353128913be277934b2f3547a6095832323d20f229ffc61903c2524435253f98eda428a9f1c31f2f21257e3a5831f12bd0bfec898858836f06dc2b782fea79f534c1e753cba9ca13cca738928a78b17e40ea53c187aa126a9dfc74b063e4efa17fc3030fda0bfa9dfd40f0ee94cee99d883ea77b5e1c06453b9825647a29d0cb952d6e2c628dfc3c9237e61fa466c04911994e761c69872a71b1864353537b9faa566262ec73b18b94de63d1953a93ab17ac4ea517f8da645fa950c2832ab11c9e3d08726988b180c6224e898dd63a22617c5fd185d326e3ee8c9a938700c44e14967802e259a47ac04911e91aae27786aa9d634a84758493f8a1624fa6aec4291ab94cc62cf9330a3a700dca41457f8afe474a297c5610a5d4bee26a92fa912b17b4b03452d854614b229ac38b0a6913462688894a6c31364c35535f863e0c8c53d535ba352115a9aac079269f13640e1534b8a9a1d7c9ff533f8956354a99dc8c7195d0b9e9d382e68e7f1cfcaaa46a9824a1aa2996ccaf26765282657c45d26590ea61f883f307511af665786bca67b0df40ce41ed828607b418a5339a95605fc982436f857a469c1d381cd06dd4cb626893c4a6530eec9f69106a33b1dfc8ce5325a47a60f248ec38312394c7644b877aa56f138c95b42e782fa0eb4173531b8e524a32932d26524790b9e1739480a62746b49dc530fa49e0f2429d852b26494c2e3ad9838a60f140c97b9206a5ff131c01252eda40a1a4a258c55709a212c2972c6d31eb94b7635c92a6a5b7168ca4752d987060e1457b52ada55a0b8a96bc37f070a2c1a965c28322014abe1bf94b29e7b136c35196a71e794ab699682e0a54f13a49cb52a3a73a1b9a950c1cd0396087a947d53f0a2d49ee20d84d111824e3293cc7df254d49a61fb8b208237441c1e190e88107046c0414df989d24dca0d6c31d2e56551209dc085044504661dc8119027600946fc41198772046406785510359497653c90aaa4a7122c2cd523d8d8e009493c523ba52251da8ffd093213a0bcc80d4dc7870204c40ce4835906a1664a2a4c13a30e4c4ca594c1183d64a42418c31d10625512607c33531a505ee0bd80cb004d03ae03c84d901d5301e38885af0e1d2fae26c8bd4930f4ca4073445f930e5c2c22f44af89c612bc9a6856100f24c1a41bc837116519e62338678979b14dca19436fa35a0dbc2f14ba38e8e138434087910b424fe2371d4970dc52db641f881b01cd2c9e03c9184959b1d5c526d5f32ccd292e2ca859706d1268e6e080c890ef138cc2b47fba1ca09447ef47e98da6428a399c59509390f5634693ce87671804305878887531334012439788c21b1ca2b983c867313d4c1241db8eae1f6209ad0ab07ba3d42061c397164e06d409a83b30fc62f341cb80c3164d04d61d98397164e29345258c13026a2f343f48c110e8e05c4480839d2cf22b345b68ba30ac20c840959349071254a44a2862b253621dc182833b2b2206340ed8101027e054c1ea94cc826b304c09a8c1106722b3492983a886730ecc3f28397247904d66098397164e0ce45b683bd07661da418f87ed0f7e2fac2ae8733159a15bc09a96ca8e670e5c593817106724a845b643b38766303c3fd8acd13462f346038dc718221584191873318261e4419c8b6d2a5a0e0c9a58bea8e67301c4d18bcd072e2c9c8ff8ba306e61cca8ffd17b0aa2507a6e3c39731ae2c9a603c397036a2c9a5d5c1b50b6d268e1cb8b27037216dc1d98c0f072e2c9c1d28c130372133c1d09553016e033c60388ada8c61a8c45647fb872e0bfc59345b9866a53da1d9c397164e06d41cb8b270b722fac0b896ad31aa2b342a280792366359c02f950c872f0ecc5e683972fe22b321cbc3b3179a0e5c60781bf0d2e1a0c15082a51eb50e5e1cb8c0707662f343f586b518261fec48497a517450e5e1d98bcd0fd6268c1cb8bea934702fc09485a70abe01e426c841b27b2268c60898e90b01268e1d9924317991fee9218c108e670ecc59387331826030e1dc8171036a4afc3fd986930c261d45b68ba30a8a152c2a88c11016e) (ReplayFast.packedGroup 6 0x26ae8bf89aa9a0308347f94cfda67e3b0a655d89b29926452376c6ed28bd30ee61d8ec299371c543338698987703646d84ba981ca4472083d12b215609447f940f181e2041a5bfd39b004d2ce602497aa952f1b34b0c4a4d81a63b0a4d5c2731d851aee33690ab1caa038c06a911d1d861bb4141942530925e4a2dcc43307f915fe070911c89771814a26427185e64df20aac15502ee33fc13882a709764d6483692052bfd12ee15390ab046615fc89584bb2bfe578a25dc2a7215615fc8958cff097608cc96796ad27aa1a64153864918e65d3413f85b88aff094412b8ff31caa011cb5e44bb85060a1491084f12a490f9e8898db1206e3b84892427182aa09c40df82a507cd09c61388697286244aa138c2710d75105e2bf93b484e3105cb56834904e212eca48856b2f0e33fc0bb91c92922441c34b912b13561da432b9125149a44bc8d8862528292936366861301920e0c65544bbaf0e56b488386972256105cb5689ab0ed215b4c3c84bb03fe08641058217206e44947f98db10bce015cb8986cd225e1e1613798be89774eac883869722565a440bb90e90f0a3b0c25d827304f6606481b912f0f421e8c179946f01921b348924785a75605dc52698190f421e8ca3787850f161d6493a4a4d894a4eac2ca84670972292c1b5912f04d2197481b8d530d9a603489249ab8d2e44ac4d590e903fe08641058217206e44947f98db1239a26f691494fe935750cc18e832325b22e12138c27704f209c41358ec3225e40dc83786632c2e02345bf464b8c962a024cec7912461222e3458af48ef700f40c845b9a1563b0c06a80d91caa36c401e82052d7a0a3a0aac41702a911cec519124882f06d47c2415582aa51cc20b85b90ef61ebc239464ba7ba2b1a239d90d259e5ab41aa812908e62f445c88bc70c96137c278911c8ef74b3cb5687af14fe2c3458580791b6202bc9ea8e548b73121420bc77b265216e420b477b8ef61f5e3ab834331e11dee35a92cf2d5a1dec3eb888b133a26ac5ce8b4f175e0c74a2149ab81522d1c4cfc38123d1267655680a91549222e0b6888b2d6e30ec18e879516e2489c5bc488b91162b64b818ad091170df40b680a930222a523ebc3550fae49bc5c8864b97a22f1c3258bd88faf1f5c0548bbf28862f2a3ebcbc728862f623bdcd0119fa5ab496786b50ef61ebe15386ba8ef729fc58a8aeb161e50d458546bb853a42aa325c41b25f516e61dd953d220d14b60b6933c88e702a487e4471965649a459c4417962e0eec5759501220d0d5655980a915750d4e1218e5482ab5ab47c281bf08e23e140aa8353082e2ca45448b0506aa0de41bd80c908e62cf4191980888e726ac4d485b886ab0d5459e83230792223c923896d10721ca4b5a8b3686ab441c1aa831d25ea04ac4478891248e4a6c4b692c70e522c7c32b89bc882f105c3409488882f2a0c57f82a3082e0de41bd8aef2f7a1a743638b2509b611cc5958323079e5d0c4494473933a267c2dc441795fe2a0c883877b111e22449238417165614b441c93a1018615ac9a983b515dd105e88382a321562674541899f149a44ac1da8aef04f204acb8f912f28ee2c64366864b22490d4e1a980a9082e11cc1be838113f227dc5dc8c0f019111ce23989f9155627dc5dc875730f215b426787af06364ccc64d878b0e6a190c32b946f2522524435d94768f5f04a41e4888d1122600494d8bad258e24445cd4473a20e11cc5718a4d0d1644aa239cc3b063a0d5220bc3530d0244ac526841706f20df454b87632f7a0a8c270869d0d8e59945d787391219105e2d08681082e2ab409482a30ef64a540ce4417ad324c7449e435386a62b3c5d28c3b06fa0c748838355876a03221a9c35306f20df41c08b4705465ef485586c704f654d45d04353a20e0d4c55282a3025242ac13b8ec3017e2e8448883b5172a5c7c5a3435382da0d4c1518dc7076a2a521a9c1291a3d055667e8d0102aa2c4ca2b8b0d15f629fc89585a109c21e54ab1911d126216ac1a98167030a37344458e55161e11cc2769113161618142098079008636c21a9cb1328ae44ac67f9205240e4c1c20b8603226226f40b4415586a602a41aa8ab9171e2f8c094816d0f2a1684c3c856d237a2f5c2768bc50abe01e40aa964306f21b1c3eb4155907620f4923929b0f5e0554394831b26650d561aa837919fa1a048958ba92922523c5c88387292d523e2b6948ea92f57e45ae5491a39e13ec88e4ba986f215ac4888ba91722523e3ab95f32aad2ea601285a106f205b41c38dcd16ae2f6450886bd0ec657ca1aad1070d0244ac1aa8b91149b1d5c2b68a4c86ab558c49891d52c8651ac1da8a9086a72f3c5c4879506a60de41c38b552f7a1a74363896f17950d4e559812902da2f3c8839643107620f444188dd25360d541a9822b055a2ea45df84e300f24a94963911d1b62040418d84fb05c21b1c0eb820d03f650941494ba9979e24445e580bf1d8609dc14690ab076a44bc5aa86d5224a1c6c32b8bd088e351cc7c2847129112bd62d0982a88e32bd4855847129062ea415194578d022c325d4c681175111c657a90ab220e0eeca47945708e214d63458b2888e333f468084710a6a305c5728bbb015230ecb218c2b063620ec2b6875b0f0e491c394896c8a6b524429a90aa88e32f3c55c8be5171e2f1452385a10abe))) (q (q (ReplayFast.packedGroup 6 0x18968d286250f961b221f2d48b09350e7e1cf83e4a97b36046d5824b1a6952ce1788cd89b17362c66e54a1a0b643941228fdea92f06ec92d54919fde0914835548f81ae34d2a44d489221610ec6d25489886610d46d45415a82a447aa3acd6d1b5609146c0537da6fa445aa39d0611fca0914880546183125152a1bcebd1bb60974747543584ba391a99ed33d206150567f5824520cd4f7674782451d391f569b387d4a743445c7f4825d1c954df683282451fd14cf67d8824520294cce06d8ea2a6534dcc8fd505fa59e417a98ed3a7236506be9d381aea5f75a3416352cf81ca037c725457f8afe369c06e8d4696ff2dfc73f526f831256ba934d4370451497638f835f28c548a695385412ba5489e023804f0941482e04d8dcd81a23734905518fa31e1f56c4387d4a44315242c887d0a3d30a74510517f8a920b1a889c94f128143f62a085430c5253c286bcc191899433e0df8192a0df40d481585111ddd417e69a80e300053b2632e933e9b9b019c0684d4d81ca3dea68fccfb19da14446334b7f81b235620f8c1f116fd3406128911e99fb10a427d4a799e3609447bf472d8bf200ec1fe97491d9116e63098619205d05660ac8f7e882710a4209457f81ca036475c435386ba417a189c6191a9a589a163c1850b3505560e791ad310d046e0a598a4820f041c08d82c70dde199c0028ff3058e046c0838155062641bc1a98275206e3fcc13d8ec30dd2449430b85b9311a4762163c155020e046c89582c7224a1cb42bf8e548f0b097472a472d8f0a3fcc396820d1b611cb63c28ff304ea40dc53c911d0e5a082c8744a7988da12544e891128e5b015c30b9893087623e447f88f7101e587cc3782f11e1a0b4c86b42c782360b1c083457f84de433a189c10704de046a163d12b041e1e147f9411b820e0554236912f058e046c1068db10e5a449453c9037062639544e89113092615fa189c6131b6211b424b8499223a444cc5186d30bd60c4c1f44a79820e07dc08d472d820e083c08dc2c7225e041c0aa8ff30e5a449408d903714f23b0c136906f0486395424b84990b72447488988a10da610cc47f8ec894f33fcc3969125023640dc2f682c7225e0554b0b8851113a16e472a89ab806658ba2dcc5ed08da125c24c911d222600ec2dc411ba25e1cb48928ff30bda0b1c083815508da046c83782431caa125c24c911d222600ec21983fd1136239c4d5472d9fe60b1c897810702aa11b410190370e5a41bc1218e55092e126488e9113149a086c6d84a4d8bf200ec02b8435311e5842396c107058e1bf43369288858f44bc083815522560b1c396906f048a3402396c20d225619747f985f304ba395413682691d8640dc10d91250d9a29e488983e3807658ba163d12f2256041c0aa846d1b620f8c396906f0496395410791250bce1b34163820f224a12540fb911d206e200e21d98548e5b36c4895865d020e05542368269206e200c89285e70d9a0b1c53c8e550e5a2932401c20f020d0f8e6d88ff307c6200c81b4a79892a09b467e911c900744bc895824520de00bc2f9872d2c5e3b0a396c26d020d0f8e8958ff3048a046c83742c79b62200c889411b84d2041e0aa846d21561cb4083811b223a0b1c1f1912503f640dc53c91130932038c72a4a798c2e1b7c2f5843314f12ea630b8a798c6a23e447d88f7113a078435dc00107f90b1e163811b223a041c85581551fe60f8c89286df2bc641b41408287093240dc7619113086622521f1c1070dd20b1e08d911d020e1cb4855815508da44bc7ea86d7058e072c0208215224a1c540fd90372a2641bc92e866309324cfc8898ec30bd610cc02f80912c36009c08888fb2ece3c32163d12f215611b467f8ff32bc641b424c9113007617e4163912508660ff4ba4961a858f12448ed835d0cda073c01e85fb04120a5c02f817f257218fc944411b820e42ac0aa84971caa29e408d912f050e51d208dc72d0236041c10a912502aa125c72a90ab0daa51d4396811b020e010410890e903f640dc0aa8497215629e404d848705065e1c88382f3019213d435d411b820e055424b95e2820f42ac8958d1f02364474855810726b20a1c06e8ec2820f2ea408d8717223a42ac89591250db6041c396912f1faa19749ac809503f640dc99f8ec3042243a402081cb00be0a0c013910705e64e6c064411ba2562ea485581070e5a055468f912b224a179c85586db008211b467f84950916444c08d9359012a0a041438673206e3b0c14282372c1a4d440bb8851321e22743d08363058e0b6c16c9131242e3c32163d107206e435c17d81cb21d20c3cb3480c90c161ab208dd12b224a179c85586db0e1e07ec9ac8211012a40dc8928041039633fc874811b1d860a5c9a8835d0ed259a411b85392f99046e8748095215633fc02f828307c6441c08d8a2105e6468c01380c928c2643c16398869753041c10a872da15636c43968ba902aa125c6e3c0df1ca91cb6855912b0e5a347e12b8e548e5b44ac68f8db121564d645d48db102aa1254396912f050e0364761472da22617c46d8815508da1cb48928803b1460fa4ba48a968e5b197436880310be20fac0aa846d042607f48749037038a589c30c885110b2200c412889d11d60ff420086a50e5a10dc2cf9131251e0b540a598a521ad347e6d88155020e578c85584971751) (ReplayFast.packedGroup 6 0x3f22863c24104b64222861c4db09b22f1285dd0bb216e430436790c2a17742ec36c86d3218d42ee85d90b89d27455436b86dd22c53a2e36a86df22b5377e1248e8a87b70f6c6ea825f1d250f6e12d82591bbd04d61ed83dd026a573eae7824d3161573e78b82551e4937a612f90ca94f337b46f7824d1bd104d653c81348ff71fec84954d385aa5a5a3cdd7092b9e534a1d4c26f04da0ea2160c79b05815b9e3218226adc7190cc19484190825ffab6bd4c503e25cf2b49cae523f22b724f6c4812d265aca221c9ed0885519e2d394672c855b4636c90a29a1f190cc1a4c6f9a52343c2888c6ead970204bd856a78ab25a9ab5ec2eb01f60b8a919d23325495ade9da80c8ad531e7c0bf836aad4f1d1c39887718ee24e92b52c123032550be2cc942eab3356645734581817e160228bc55b0a2d39ce73787a91ce55a8e3a387910e625c1c73e529d82620e3494e92a8ad3b1254307569785a64a32b34c7372d510e7e197839eab93095c850557b8cce1b22956d91b0fb123b6020803f05d515a60e881cb2559020e2b488ed01065722a4cc73b05d54cde0e89336a1771b3485d4df583a2173c0e585e10e820b8a6b3cd671ec2037c6fa50e98a064c121ecd66921d104d61ec8134827304e4abd9498a87b4feca1e478d89a61e32b18c4d52c61200e3698802ad0b010cc1b49538aae254aa7dd7d717692a5e2f38a968977126425d4f75a5de3dd23c1c56b0f054cd63ac9334927f11b449f4cb7996e2502a3fc72728de1e22067c0cf004a51faa67c7a3299d51eea2284872be1062e08f818a98230d0c39d94fa8fb71f6c3ab83432d0a194c939873b28f65a843e68c10ad1f3bfc859851121915a362888f54831702cc0c546bd8d7a59c401256858fb6307ab40c1eb0445229e27e859f114d50f61da9716a4ff0ee4a1e927eacff138cb9d478d854202bc05f845d01d21e3440a857d30e159d60548ad8ace702a455656718d8e607ab37c2170f1520d60da8834ac9f02bc26855ad875e56b293dd27b11694d969b28482823700b408d50198aae4062b1acd0f1a4e11ec62d5631817e600440a80af2f6520de2af883726414e1e3158729270d507e057941e96e71d6c5b950fd8b4643f2b15c8b71705229603c88a4ac3f157c03c84df26ed586e3c88a98a6575a2443c83f502024cac9904a999532102a9ecc5452525160620d855d0b4e04c43a5858127b143f620d852e9823304487e5619a51e29f235ec3b50d79581e486956c979b01e42af8323179949f6a21927d26c14fb62ca9272a5ef4fb497b532ba6560532afec41b09b2168c2b08129017e510c9b093d90ed616025e6c4e325c2249c3188bcd11214f9ea1393e6ab0b01948da47f58b3e1fd240bc0af2b0a205c076488588ba1a8c22f488391060ed44429180abf346e404445358d0614d2af7c0b5280602442a591b28af313cc2bc55e9ae2a46e4a134a999532223aa86c6c52b3946e603080652371535e0b894d7003a5432a6bc1712a1a53dc006801b00be4c7229dc561064620e4c44893b0a76535aaefcab90fca2aea991d3230a014e269c481d49b73136c6dc55d58d8e57f426255cb89c2138c5df55c58b4205b48de55a9817e2baa4e3c5a5138d56867af876d1eb15656aca8ab8ab332a340548ad2ab2b0c84064559180f22f12ac7caa126922a42ac6c14b1aad5506aa08be6a5ef2544b1a8b5ea52b140c97b495192a24a52960caa1071629fa402c4e30c6201e440292c0aaf70a1cabd550180f22c821cbc0b7072d4a56a808aea96fb4d4c4488b7c833b1a0c14f9823033a15f494a558b8e62030a998c31f266155de556805b14f955c62f7976eaadf167c8c35561aac22b8aab6c6a309b61ecaab4c5d10ba61e92ab3c2a326e1559626d9800aac74afc0645561951202a456747b789c21a143db409d82e21e7c1d8809ca51f0dfc947555f824e3e22aaec1290a5955663758fd4a8b7516cbbe5557aefa4d942ea50198b3a4062aa9c07909b2357aaa8c29d0a59551e6ab8f5508723d62a0dc5a50ea2506cb5852e7a5ce283aa9ec0bf175d4b9ebdd893ca51f4b9cb5547f58b42030a3c9c5590e621d262cf928e8d130c8c20588912536237444792470c761584398859f272a39f4a9e90eb0f5a1fd428981050e921d143c992c70d122392695c0dd01c634aa6ecc0e11bb1550658b80a917a50d561aa8a7eaa7f06d4c3485450b6554f62cf9802a73f06d49cf85b29a27158419181291a2554ee5e384df17a14be62cf87310ab24be2a94c5e7100517a62f48324a7871c649e15489a91254a2a9ac5c70ba21a6274ece9d04863a3aa90d5211a69275601889d4aa635d4493a5529a22a369c21c9108aa4336041218d6caa3b38347268d3513a23922a88d06704863faaa85c23d1c954bfe0b898ca87e30fc41f992fea99717eca6554f7802e5472a7acc8f198e093c62654138122504a729cde51c921444729505fa0be3634a78ce2f01c24282a65d28b299505862a58160996b0adc65a8c4ca9cf5c6406854e19fd639341219066a9bb3f9483082431c8d534eb848deea66715fc9998d8ca97f52fc6ac54d18aa25d5aa66cebd047e3a72a65d7050fa1531e03c8d58a6674ccc85054c396fe3d42a60d0652baa392aa5fcdef01a639fa492c0611249522e3da93fe8f9735646f780e11ef510f63ab843d28ed)) (q (ReplayFast.packedGroup 6 0x1140c392132805397641298a49c5737b412a8df29c2b3974715823b1c2939761298247208934c672e8253047634c272ecd33048e35fa729d0e50eda447a6f3cde727ee43026f3c23b04aa420a500ce531402094c12a8e5d1cda14446f34a01ad1e097c5004a439486411c12497a927f2424a823d055208e1db482753f78492413a9f9c0fd06c25b62729d6eb1ca6095c785910d0a2244a29e5d1171fd2094485053c1829658ec03d53a7ab9e3dfc78d82511ea14e8633985e283e71d6c48d8316802b00540f94467802a119a173c01505cd4da600a96d6a6730054baf531d802a56fa041c01501051f6e00a87daa62f0054a3f4579802a15e2989c01529954b0e00a9530a5730054b9b41f1802a07c20aac01502a94a5e00a93f2a523005498e41af802a06ba91dc015247513be00a84eea5170054989436f802a0dba93ac0152781498e00a93caa46f005499c417b802a05ea607c015181d0f5600a83d49edf00547b74755802a1d528f4c0152901478600a96a0a3bf0054b3c4eb1802a3ac28ebc015274d470e00a91dea3830054bb651af802a50128d6c0152e45468e00a9780933700544cd5191802a501a8b9c0152dd1458600a92b8a2a30054b7c44eb802a13aa1d5c0150755432600a91d6827f005409f5099802a5c12825c0152a2d246e00a891aa01f0054b305009802a51ba07cc01501f105fe00a817e857f005415f4feb802a53927ecc01529a93f5600a947c8d8300543604fd3802a49d208ac01502293f0e00a9296920300544804647802a191a680c0152515325600a929096db00548f04a71802a468a534c0152359299600a91ae8bc700542f14027802a009a4f6c8b70c7627b252ccc0101522fb2528d78d2691290e8609687213128fe2e791c082c714fc2a58162946728cc8048241210528ce12d82491f8526de4db93a094570054b5449b7936e096c12f8e02945328a47f58d01214528a6514824d04b64302514d00904aa3f4a512c23b1ad12886124904a94333fc480782551fb128367c6826f2be1019e00a854b00ce05fc8e180269413152490949fd816202cc4f949f999964da463249f3802a4e9c8b949e9802a496434985dd0cce48ea4eecfc704b238923c2c7851fe6382c12f90108f0b27743c2912a93bb096c4ee49e5813e063a4eec2591cdd26de80182591cc526be7bd825f1be1269601b810c930b1a2c3418ba48d2332542cd4621a09e388412990668bbf17bc7cc45dba3ba0a0cc438620828327fc4db8763039a07441db8141063117363cf95a687e7073c0e5944487df02fc5b697c6834706d44ae9613004b06d4ab94023802a073ca8c401d84b23f0a00ad92307e600542e6801d0046177c3a08377226100560128015034613c4aac41a3802a17342ed89dd0d21005600e89af24c6068c00a97ea8347008c1de801d24c61fb44d785df0b9a1d040129399134a0fbc51f8a430d02068c519912906e627921f7c9af24c6008c1de801d0fda26945198023003a0fbc4f48373130a1a04961910d07ee29a24c2c5df003a17343a083ef14ca261498b49e9803a27e44fe89ef13e526962e680252732008c2ef801d0e8229c452c8a51145618c48918373146627a2011c02307e7498c2ed85cd0d2626bc5388985003a0094c5083f32cba1edc2768a4287e71cc4054895d1349008e01291e907e6177c00e85cd0e82176c4ee8a0d0d2229441509691004527762ed85cd0d2626ba1f9c46d0bbe00742e687410bb62774348801514125a4489498a11cda094c011c2a5219100562e685db0d22009400a83f3004613b48c88fd504f60a1c05a8a76941300745128a19141227bc51049dd803a009435a84f11faa1a74a3691510fd6289450c8a2914124fdc91b89dca2a30094278846d0bbe00742e6874107de176c8a8916108ea1a648b74a71803a562c52c4985803a261453856878eda4322b2ec01d07de29a452c80af2d0d498e01291e989e25c5a6dbcfc907bf3ee41ef9752865f0cbc165495d82e206d40c7401d804a626400e45758f2259721f8c4331b6d0ea63c8891c803b176c2e68693248615d4b9783a9305a00744ae8a21141a498c34280af2e4e083469d401da4865cbc1f884cf305a00541d491e90aea009400e84ed01125cc40fb820f07de5a441bb8e4f1b56443488f9031015e2742b98d82d2d225ccab97c9af31415cae86590ab2e3f096c7ed4575837a15d4b3d43f187e23f54143827b14ed0ea67c683a92be115d601298a10aea5c7a9acc37730c947a615091e8a18f1a0c0645057a18e4d6482b824921955c7e0de95aaae2f1ae47ea570b892e16c2231c463240a126a76cc37b1db15c261d39270ac27011408c42fd838a072417e5255892a5f4a0f9c3a703e64952a4cc1d92931557636292a688cf132426584670a9a109493a947eaa574754bff539d926e20e292bc2771ea1186e1758215261505ae398952a80bb1e442ad84fd063a4e74a0d925725324ed402e861b020604140b597fb2c253b7e1b9955c9107220c41d4edb9dbe1ea476d530da4e20af419a930ca8ff0d0ca3f52a38e521ea495142e784620b9ab83c9031a7a2514394929b321221e2b80c4032e294d2e9a596b09303260434d56f78d36048cb8a8193092a56bab4bc1b522ab0ec409c4e8b85363a2c74950c7a6b208ec12a90889f93630486390110492) (ReplayFast.packedGroup 6 0x14fc0b047739f5a34aa25cc61d27410f3e39483cf0f5a1b6436e93ce879f24dc49e88dd112e1dcc36f83ce88d712e42354a519ef637c412c8f2093fb10a40a3846109d24adc4e7c9cb27ce02224e5c05f2b09271e6dc881523aa230448549b9807e246a4d1d1a528ed25e679b82f11e7125de4bb86d70dba45b24bbd15d0da2457a4bac7250f49240e21c84331b41240606e80d71a650e7e06d839e915b37740728dd88ff3109c53847d3a7b63f0a3a9c113280d15ee680983c8adf09b413598748a6b223444791d524c2491c9288a5e8a4b48143028698876719ecb4143a589b622b2182c7530c2e0c121d1c0ff004d048609085031f864a4403592968743179c6fb439f9f5a37740698e34873b181c0c0439999fe316c1298cd6872742ec74586db1d250e263008710851318a42f141c1a13a391c11e9060833f17ac21986132ea904e60e08a89033e2b941dc81c1151206d41c48ab903560704544819f15ca25dc820813905120324555869728660dec880438983822a240cf83a515c90a260b889fd031d06ae0e08a89033e2b941ba8377155606ac55c41c183820a24064819f15ca1f8c0df839e85130a24571819f15ca07043f196cf037e61b456e83990a861cc45558375070e0e8cc2f87d3285e4412144d24303832ae40e0828915560dcc0b6819f15ca25dc1c480c9181e2b8c1c985250e521cc4b5a8adc8727067c57283b50ec61e540b6831b2702460409382ad26d90e260b6819f15ca492cc08946b06362b8c41d94a70a46491c39496db15b90a260e08ab9033e2b94912926d075e536457180c901320ab4098831f0e964c9a0e0cab9033e2b941be838127ee2aaa0cfc19f05122aaa0cfc1c1157208b45448385033e6114064433d87661cec171419f845a2a240cf8311866a5dda144c22d15120704a108ab8845b25dc1168aab02d700940b5895c845b4afc064802512ba01141168acf03822ae4a20939f099e4d244a188b7248e15ea116c1c1157225dc4bc8975036a00944ae9309027e01140588ac529ae0dc414e9291050609dc8248d8d045a01cc03b80cf05120a3407780fb20263d2485341c18f6a01f20cfc7b5033e01f455c419f95c604bc3da807d25e62b7455c856303822b8c3f698d5151255841c289032ba646344a3894915ae2b144638d9d017e272c2c4819e83834bcc2918adc82d70eb409f407d837e490c03e816b062248fc544897715ca3d9401291df155604040e0838926125bdcb494311a48629bc59e890115c505ae921816b062229bc59e8c2b182a477c7b28a5117710c460b58697037e070429a8b3f16520c4419080c9067a5d74582433da5de568cbf18392862316840df96a3166e0c44b638b04862306fc1ba955721ca2cc44e796f6838300944ae989f074105ae0df9243261205ac6008b1f1eca009419081012ab65bdc5fd416b837e4c2403c816b09d207041888b3f16621d1c19e96f7166e13f42cf8731073a47e41bc9760873b157c080814925de4b54582893122ed0cf63a381bf067a2cdca9992f902020dd49778b04867b06fcb2f43118abe01e40df839d1eca00944ae943f02560c8408080b30162054c404892b0eea1ca419d933723ae57020e0c55f028e06fc9218a6f167a30ac61091df1eca535c20d8bb906ea30d44e3416b837e490c2d9854528da06fc2d985450a821a6c2af95c1167e2cdc3a384fd0b3e1cc40b580c91b822c141ba95890f264be4498814925aa0cf4598416b864205ac978955a80fb0c440df807d0b6615ac92181c114b201f418881c1037e1a6c921947d184e3054057893e838306fc2d9856b0a82490c2b78c2b18024c945dc833d25de308408081c08adf15ac2a285430a821a6c2b78bfb18061cc43c8890927e2268c5cd456f8d3601e4afe833d1846306c48494f9175a03241ca9380867b1184aa69760862306fc03e85b30ad614cc0ca924315c655845728311158901f60ca946f01521fe403e81bf18120c445728117067a02ccb3d4311837e0c449778193130202cc19e8add1556167c398837527a648e4ac4433d837e06342cc81930ade26e419e91c102bd0c4621481bf02025bdc08b9693071a0e2c0648311155501f660484f3158a28ec03e4c09a4865584527807c8ff351bc05481bf2902529460b8bed0d2e24242768ba518124bbcad180bf008a5104bd587f8a94b06fc27984e918062fd43c88909017e2e6c9da831101915206a3795fd037e51f42748c2312122eb4a3fc3952ec151f605481bf182e24245d292ef2b460a9402297ab1cf151be0ca81bf248630aca378bb925de568c08080452a4e2b8ca3e8c0100f2070461084e9182a4f5434b868b1ac551f627984ed182a1a5ca2091d10d163a1aa37c1bf264b0e2c0b6837525324c92a36d5c116794c96a368f7687270e4c93843f9acd20fe4946854326493d167238e311e8a0954af58e5887430e8409f546d87360322148d79305215176a529486a80f033c948540582524fe614e83710a5948fe84198c702b9420e84189a9162601f608b92c5247e01f4933803d14e14bc69788b04a7ef49b40645083a106430608b8024a10706f41de89a92cf6045c0ae926724d651742cc803d238141563aa878884730adc82a823b0472323a82accc70482322a823c02525ed41168148da321f643fc7709100865f05dc0b9832e9cdb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c38d81290ac2242405e88a70ad61954b6588f30f762d0c4dd817707662d642cf87310c2a4fbc4978085067256ca3ddc4f7241204b42bf80b90e36242436580bd11e615843c88a610f765e1c5c694590c2a1f4a479c8f316ad229e365812d241215fc38d80bd121202e464b88a72bfa23cebc38b8a914f1b2c09692090afe1c6c05e80b9192e2424bc38b86817b1e449da80bf01790ce615384f70ad61954b6580270a120b0c07f854f29be113c24c96ef06721acc53447d389ee0a9c9048a6113b22e2ca2c95fd27e22e1c5a1856b0caa079c9cd83312d965d3c01347bb8ac65c04af68c972f0e30d45c5472f8ad60e9c48d8933299e5824931471b89ee14cc096857f01721e449048ab5017e4ed43bc8a912f0e2a822bfc48d09ee14cc09682a70afe1c6c232817501624f6c4b3849f053a0ddc080867b2e3a331c717921501c21e3c6898d8d2cfa53dcb808ae08e3704b42bf848d09ee14cc153829d06ee5c7438d970f1d460344b00806b1b1a52a43978ac909b22b6a397c99f00f22dacbc38b9e8e3702fc06d8d1315b515fe2d3848d09ee14cc904812d054e2f6c5138abd02521584afe8bc90ad61954b6583b317c2167c398861501a224bc2bf80b3004e4e6c5af96ff0c734f5c03793ee8aff4ae42bf46158b3e11940588967093e58e4080867b119e51248ea858b2f8d0ece20187d310d505162cf84650162127c1d99638825b13dc29982a72412123453086cb025a2c545a08a8b1666051457b81e7053a0ddcb8e901b09b22c8432a90a30c72185c253d61d11f105163c8886e825b48242468a61025a30945f380bf094e2e14a4383810289129e24684f70a6629840968ae7025248245f383772aa25e1c5de412d94c213dc29992090f2204b42538bd90c2a02fc17681e72f0e0cc45c888f306ea1d3c81690e10bee20a2253c2a7094e0e143c887bb0e3602fc4378b78825b1e4453084f70a664824096861525b21cbc3ddcad9300e2a72397c71b01ba02fcc7b8b788e370514bff461597b2601c5ae44a7870a0a741bb9371213a0e9ca9e84a6825b13dc299920914c25e1c096829d094e4dc4a9e412d825a2f62253c385053a02649b8888d2a562ab2096c4d90f22169c5c88bc702da04b41c597011076210c5ef88a71296129c3dd40bd871a4e944a48d9d128a4a6c46e87510f2204c42d3832127e24ed438d8901258e1cbc05e86148f9b2fac5e147139a8e09246a1448da4f2150c27b87df28024c54c178a610f9a32a424680b30e26172420a448d891a2d2402697f524e512362ca848d141a1f42654c7cd09ee1f7ca00931524f2150c29f8a61245a32a4389c1890e2607442e78d2b8bc263f2389c6b7054e1c4c9898714995701b401347cd89ee60bc3ef9401262a49e42a1853f23e232a40c282a703961f3435b87128f9b1a3c90991e121321f3438a4ca9a7da127264bcb532bfa2d5a61ad5fd170d309e0f291dd0b92596a60dc4330876360c1208d6e981f52846078fbb04b64172607c24104923f8a604c36328c52b961bb837517162e4457d8b872bfa2a82571cad719162b7664b8255191d2b5e56b824d04b6334256bccf504a2331a562cdbd056e33d41228c8e9573123c202916094f347741634a5982aa5bba49ecca519521ea465047ff8b22163c49e87ff19e122b66d88dd30f5237421cfc39f000629644564a019fa61c9a480c1290ac262b49ab48ad920235123b9c38316dd15fe1cf81c312021dcc6a2436781f2464c27886b90996109c26485970a661dec153952508d219dc2ca854712c6129436581cf125e0644bbc95af291a500c01483670df21a642f28603115a070c500857f01ba09346a04a019ad6363c6a78d971b26075421994c9136522b645680db01b242f477e8fd1216e32ac85748ad940239d47528ead1d1a32ac754436789ca22b41b38a0181ca15fc1268e9086cf5bc475383671d5522b606d80d92796217e42f90b8873f0e7c456477ba7d61dec044492f823e044401344e589ca28044978d6a9403094412a8d6c89cb36546ba824d1b550d9e27283671385217e12d8fd081f31ae413680f910be13c4141809b039e18fc3248155140212fc26293fd23ba2b145254a018b26165c0bb84c528f6150416385b290bf13c435c826d01f209fc066809b10bd24be12d8d8c90bf1c44a878487044619b4278853310be509c30297190d31217e0bb84f10a66073c8d197cb0322063c9f585ad125d1fae3f58a7904a6514a3f5ca791ea2096478b44eb8bf61a621c4c111023e008a148c4250c7e50a207cc4f104da1ae404d8389090e1c4c3f587e50e2209fc14180cd0522621c10a86ab27fa151c10980f92ef258cc0c2930481f3026c24393290a725f3404d84871bf2621c0e784bf10be03e401180fd05c90e2627886b904da0e24066809b046613ac55c869914012b1616285e294031ae413684f10e22085438987eb013603342758ab904660e2414181cf158a165452582d510be1fcc011485f8096013ca5a8a0110be030c82f80af159e137c1bb8bc2959f398c12a8e34958b13c40bb91508713181c1c44ab9839e4e5c6fc84610a8e1094303849d02aa013c91b44eb839e011cbbc817f09d645cc8f891a289cb11d421a84e49557198c046822e951300c40cf4a5f82fe0db252cc7731f5a000a49ecd1d0b35225e667859a82c3) (q (ReplayFast.packedGroup 6 0x4ecc038810f09f24ecc4d695f515161e4414e891d15ee464c06386b90ad603e432a95c3052222bcb31904b0c0a3b4409e84ee821f03e4595879124622cca04ec07101f20274b56810f313215b40968b19133a2c6a096c3850f2204b49738abe825b148c096817702a605943ad8335057a1e1c31e833d0e6a0dba0b2c129070a2d845b192e3017e14dc0d081652745054e1c28791276a0c74a7780bf05fa28c402e8bf2825b0e141de87b532160eec883837317322d144f189df00b9043e590838517de032e3c892e6813b03e43f28bef00e22c843c8838525cd01c64ae8025013a06d48db87bf01962904096852700e20114088811729ae043ca0340cb813a06dc09687df0a4e01c4012895d008a1efc0da8153146a032a0a9c02502021cc4b8685590c76234c4908937302a5b6c0a68b9f31b62daa0a6d1f90f260efcaa140cb8222045ca6b80cf004a257402281b5273e1c1437f870b029a025414e8fb905be0b64521409d836e04b43ef852700e200944ae8045020206d48db87bf01f202742ab80cb0e625c3446c863b1012248486094d7021e04440b78153252105be6fa831b29d643ac963898282a702dc02280a5020204fc98e837923f2292426f84d102a62b6a065c09d025a149c03887bf004a06d408b94d701960094088895d008a02940da91b701f213c49cf931d127e2952065c10f004a045c088895d008a04040da91b701f205bc9cf80b70196302caa98ad082df1c14385814d016e032c52a80ce829b56e4948410f92ba06d40488377273e1c2ca61409d825a149c03887bf02e225740da809d01220ddc9cf82210e16535ca61409d804a257402281b5236e1efc07c814d013a05bcb669417021e299c067416f804a257402281b5236e2b7c4be8752813b0534012895d008a02940da91b70f7e03e40a381b714ce475c9488111016e05ec04e414d825a1f7c293807112ba02940128101036a1efc0b880f92182535c0b794c72d8a0c8c03c814d1066206c416926106e6030c26f88a502a60f0405b8d5b274a5b248cd416f804a25740da817101f25b1402280c312e22b8409f91d725221d1c1bc80b72746251c08888c702f632bc56a412d804a257402281b501f204b42da415380f20c8c4c340cbad66233c4608caf15b201e46ae409d95be2ff4061932d183901c60da91b700e205c404e96c517bd02760da91b701f201c45e887bf178e54ec01281012d660fdc46a88bb170501c60128101036a46dc4ae80cb0a1601c48fc954306f20c6c6fa813e80e3009408080cb2e1a233c27e87bf01f201c45e98bbf0fbe1ad4043883517962acc87e8b5480e31efc4ae80cb0e620294038979517921ad45e04071804a0404065970d0c76248446c8809119e21d4398859f0ab213f44ae80a50f7e06d407c84d509a21174a5b8bc9140e280c502954907f61f7c04e8087106a04fc33e8b8715622d4c1bc8795064204ac3a583010eee4b6c0a9830505620abc0b78070819706d40b880cb2d8a05c40da8be10fbe49fa065c02512ba03e40db80c3142e04fc1bc93a5128622dc2ea8bd509e24e7c04880cb125d06de0b881b52d8904b62a29441236503e627b857f0d36298424680f9025a06dc2ff8615156e1b2ca9795df157a0c0c55083750f26040401243038afe03e49ec83028c2b17fc2bf83030a8a13dc530848d01f204b430a869b2a7e0de4012810106ea18e45f38b9317c2636c2cf873116be5bfc19094508c73009431c9293172118e608091f925262e3230ac5ff0afe4c2427b869b14c2123407c812d036e0094a9f94d702020de4a638bc9178e47e45e145ff8afe13dc07c85ff2a7e0a741bb92568bff13dc9cf80f88aff06d407c441da31235aa1d9c2b7076608ec1248cd08767331c11f8cf48673011c020905e837351143808f8c825b06e4c7040f9825a13dc35c92290a665e1427b84610d6203e49b9849d0e020fcc1b383d5288a47c439b96b481f313dc23093b109ee5e140a284610d624b7435c854f0a8e58cc07c87010df212ec0598189030a0b1cadc927526721c9407f40f9a31613dc230849f0092258c2629633012215042a784270312061407c82a7115e3ee42ff81cb29a60e8a0a2c461139d04b620e8145067204b427b8533091a0ddc1d98a8d150e15fc97c43b3828a0ddc14e841d067204b4153848d0646424c19883b30e622cec9ac8af2876705141bb82a7053a04b419190930662158419c848d277e0ecc57c441dae0213dc0a28339091a14cc096841d151a2a042ae857f2d760eca2bfd35f2f0e0a741bb9618883b051419c848d025a0c8c2b096bb083a01e459183b3876653aa20ec12d067213dc0a283232d7615842b186a9091a14cc1d9877529d61d0c59195f9269e2cd21d9c41d1255051619c84f70a66482409682a714fe2c3c4c981450ac61aa41d98b0b00f213640e194f72c0202240f491b92d76123458b87470ac2264c27b93d715d61d7c3b283d50afe0a5c38883790c561dc22bfc9930e7e1ab21d9c6552d960eca0a2c4f70a660a9c096833924122c3c2468b170e8e168c53f856114c22c440b4859f0afe15ac32a96cb028a2bac0958638828b264c0f3939b06625e1cba78afb004e0dd40a2457f94fe167c27e8561161e0a9c5858079083653e49db8aeb2f0e2b9497c81490f250ce627b812d0afe02e43a385a72412) (ReplayFast.packedGroup 6 0x537470d82411bfd22ee623824d188122be36a91188fc3428412c8fd08baf0b8c1ab95da88ef11dc0cf441da0ca542c850435ba846277412382411c110d1e6b982411b0d0aae20e824d05550a5619d8294855728946b542958d2e0d1c152829529b6595cb2c429585561bac15283470bae0f5c1ad80470529175e1528e7885570aaca7e91da85570d1c99b96550bae011caff8a7105565ed4334866b0fc233fc90247e1858e0adc11d8cd68baf0d1c175818926e9174e15b823b19990d1e30186990cd219b41a397cd0a06174c0fa804728050a56a2082948ba7180c34c83472f9a140c334866b0d2e0b1cbda43478cd219ac34b87e707be0b1c1a343df8a7e1524c1d433f84a608ec70d41f5917622bc19f83df0dfe0a94a22835b2a6a12642eb86f90ca21f8474485d32d8e0f5c0c48365016202cc29082c3004e15042a181f50c51174ea2295350932175c2e985d104721e949098e6d0a4206140598fd50a82150c314806900c632ea45dc3df067e1f9c1ad8603054a08e4a2287410e3e39b419d9804915f0a941ef833f06b608e44578603243a048c45d48af854a0f7c19f835b047251142cc8e6d115e22ee301868d05220cec17048afa88a061473c433f854a51141ef835b0d2e12649dd8669047239b419f96af31e50cfe1ef835b054a51149dd8669047239b434b860325da0cfc0c280b307c20e6c7ba47b18dbe1b4c3d8435b854a0cec1ef9445115e08e445d83e105d639b42cc87c525da5f841ad82e291770a9419d964928891ec63d890a704823f5a457c7e1054a08e4a2283df0676596417582e3030e39b4902835b12e90d661ad83592425229e05988758162009a1edc3db1c8521b67fb8e5904b2440231ec6d90da618f2433c43907d200c47d248359b9636a41248d868bd310ec48190ec84e30bcc2f482708fc731ec6168c7d18f232143eac6d31511033621380cd098d1f4e0c795a302ea121a3dfcf411ef6090479047bb9b9a0a623d7c7e300f91e4e025804703251e1e2f98f2f1f0258bc73f477b9e423e6412d8f7a8eef152c2a3850919551dd62a0854500d91dce78c8f7304b63db23b8d0e121e6096c7f041df85e6077c19345318a6251ca38dcea127ba096c38d475fa6fa1d7c124825b1f811d7e83f824120051d4e6b482491ae91c6e6ef8ea08d6f398c123907e8d63064c0c7803f14e1185674e86148d4f00ec0cf45ff85521a5a00ed4e1003a091c2ff46879f76385c12c905a8cfb421c8938241201918f6735912704b2403231cc13f004918566eb8dd50482376a2ffc2411c09178651994148b0b3d2cbd145839c2e38b411d8e428b0308ec71b457f849239ba1edce17048237ea00ec01d1c41007e1ed94368023007c00880b48a6314c412482411fed14c67df825b20e5056e01e804502b5149e99c920a8a3f42ac6f48e3e89ef246c9a3802689df0624af844d19f0a3eac12d8f2889730284acb8fb88963017c3bd4481ad664eb4240448d831a5f8c0c744718d02197434389050d4d0fee3ee947685ff0bfc0f143ed82520e141e692eb111a22442c59261253654e43dc43c18bc22802065c13101950e0e3ce89a2833f1b4c0cf41f3a98a07ca1b7d33720a90b9e0e782e6867b13642c04305874e4c32181c59f2d450c063928c0885fb073c25c42c986865262158c04728250abe1d393ab14d20da4a6782c90bc50a460e887210bc508860238499016907c62af932a83931fcc75841a18ad6498a0cec377033905ee35b87d482df07340f8416587ee22d4467992714b504b626a83f7025a037c06c927b2341031e46a853111aa22ec46788c107ee16749b780d3195d01762ad80c7063a4a741f681c900b904be99d97fe825b12c406a9018821f2e740548b948197032c2c285832831032e2d294ae818f4a642c2941a815b02741bb87ae813b02b404e822b0f22283c1bb868b1272219c057829d04c902760659527015a027405480cb00e21684063812f129a2a1cb84812d2e2a5afc53d886d021e0fd4052838328e22a144a1815389aa3582097c791013a1d1c191812f06ee493a097c09d0646158406380ad0b421d1c05480cb00e20e0c09783770d165aecaba412fae122bca063c0ad013a02a40658071025e5c249af877314f5027606597090fca02741c280f9018d043e8c996df019a4ce42ca810e813b1f940658071015a03e404e842909be549ca8a9709151611c496c8af72a020c74a388cc11289032e03880ad0196054c05687e5070a0dfc96b8a7d0646586a0a9c7b5077a14cc0de870b00e24bcc1dd8341250d02b63da83bd015a14cc0de86ff0e1601c408b92f32a4e411c1dd8f531f1609547bb40ad80e202b205cc5cf0396177434c8fb8815b03e405680c30fca02e45958a83025f0ddc69040b981f202b4061812f01f202b406187e514a62b4452b805d16e25014bc38ba6815b1f9407c80ad036e57d443680b915a22cac094815327f22e9a0a9c38502a6031a05cc0ad10da57d40db856301f202e45418323269622fc5778aff02a70e9cb5f97ab24e102b63f280f9036e054cb7b85af24de048c51189c910f20644394817702ca02b45f78ad126aa302a056cd3d159602b45524165ac7e2cac3a38a8315fe0c8c1b991be82a70d9c096c56301f2147c09195af0371043e1618a5e818f1e4414e92e726b22dc204ec09d09f2))) (q (ReplayFast.packedGroup 6 0x97c6768c3708f62d8421c95e70ffd17fe11a8cbc8b77312c12f8cdc8ae7336412f8c488897328412f8c42846b042c11a444984ee1dda11ac399056e08d416f834f049215ca1a7c5490a7e082c107878907320adc2818cdb19ea34941a78377054a516211ac399056e083c1058503001247c41068161089234346738c6d19b6347461e8439029608d41a78aa28893092411a4399808e072c134809504da08343bb4235841e082c281800923e215242a58cdd19da3364678820d03ee15dc61b8d8b062a328421c82f1152507b61f5803913aa581444d410b8b261644b2540098012082c00481ed0422084c0fc8ed70732042a0f6c2d90013002402785030c1a072c2a3853f0dda07b465b820f041a3b5c28385470a920f5415b826d04de1ddc31482350bc50f564998cf5049631320f6c6ed0012013c28189410396163c28485ff0bae07b4113844b0102127c04a802683db00242eb85ff07aa1bb40278503128218340e585930a0e1524afb85bb0cae195417e81ed089221cc3438095231a0dd41bb87770fda0a0c4cd94588bff1bb41ccc0090a0648642a385490bae1f44a8983990a090f5637685030012250430681cb0a0e151c2a482a50bae17fc3e8951307aa389c31445ff801220ac15285d70bfe152ca83804f0a06250430681cb0a0e142429f810b092a025401396cb010216ec32a82fd10e61a1c3d48cd118da30f4631814b027120ae152882a90e3316412f8d249057152400486ed009e140c4a081cb0b1e141c28485470bae07b4113844b0102009c04a849f2a260f541ccc6290dd60e620f6c0090bfe15242a586ed05a60c5416f86550fa221cc49e81ed0d061ea4a5980c883db07b466846ed8a0600244a085470a7e07dc0fe81fb1dae115c249810b0dda0b7c45d8c568b77002428195f705b6183428382df0fa20b5432a820f0bae0bf4343882b0b763342415c25503d9042e376810b21ad1f462a385030a7e002465b85d70c8a14122ebc503056e0ecc90c85d68bff331466e850304aa17fc90c8ce68bff33741298c4a83db002414d804f0a06250430681cb0a0e14242a4853f19ce336c1d986ed18ae125404a802703da5b2c32a81fd05fa3294631887c8b77002433d804f0a06250430681cb0a0e14242a4853f07661bb46238495012a333401381ed2d9619540fe82fd16ce21c46694573831231da004c89f0011042e62b8255188d00262a4853f00120b6416f85730a8e113c22a810b0bae0adc02585bb0a120764be981fb004617fc376892b0a091bb6376882b198d1bb6129825f19a115ce08585d7056e0024169804b0b76072c28385470a92152c29f82150c020bf422881fd23ca19547f585d7056e164c2c88549091a15cc4ae85af0fa21bb411a87768ddb175c15b85930b220a0cb2292f719923d141298cea8ae7164c0df848c8217151c29f810b001216ec0c497791cf100262dd85930b22151c2a4854b0a7e002416a82db11be1bb422a857311e632f4463820f056e0db41d98cc5198607f432b81c118620d3c18a8aad27c62a82499c249048e315a479c6ed0a7e151c22a88df041e331a376c00911e6083430585bb0396151c2a4853f042a07ec22786ed0c52141415b85d71b7e0a4a479c8df041a331c66883b304be231c62348df80120b544798933056e24fc0e58dbf038e08ec10a81fb18ce33b46788cd918be328401c83eb01e6023446f960c927f24cc15b829b0bad24ce2c988c7032124ae376862891e730642dd85470a7e115422888f3118e435c495825518ad24ae37d95ea91e714fc2a3845108aa306414d81cb11e631341d98dc3056212ca482c5930319002644f8009197a231c15b8cd5047633ea44fc5470a7e042e107820d08a90026214890513f2319466589b30072226c44f88f7104e3194086810b001203cc66182cd198a30c410a81fb199e582c64e4905997a24140e585470a7e24ac2288cef1b7e037462f492b918e011c2dd83b32882181c3768c5f01b20a4c0fd8c36920b32f446388f384760ada463c5bb2ef122ee62687a918b11a1e0b08cf5198e362c67c86d1027116ee27985ba8c43175c15b45ff98b231446258c471886315461f85f50eda0a849a845d78bae313411d8c468baf091c11e8cc68b77151c29f8451042a113a2c1c20f0f150f6e1ed82470d0d0aa64828fbf04b2231a0e0c6970552070214ac8bb29e9070614a81c10cda3d2c34c86070bf6180c2c183e1037616eca7495da8b7719b434c86070c0617ec17596bd039e08a44c88231007e009a2c1c39b0bad0a562c182952bc60a542c183dd0fd5160ea6d81c18bfe0a54a2281c105be433a0e0c1c10d2d11de3098619214607f480d41c18bfe0a54a228faf1282070447e9167006a1bfc37c86eb0b0616ec129841d20ce11dc83545bb806a4134827847720a5160e01a8247047a10748538477214514663108247047a428a0e0c2950bfe24cc8b3892b030617fc14a944505b2160c16988f30a32181c1de83d70df21bac0e08581067e1a6417785bb188e4812499c5ff1cf124ae14a90ce920b537412388c6920744f4411811a9203240412182471dd5240677a82591dd123f6719823d04a6418a479ce151c8116ee3b685bb11fa0c9a46ace330476387219fc33f1c49160671085811c990cfe71d823b1ca107060e0833f1c6117762ee8698918f) (q (ReplayFast.packedGroup 6 0x6f408b925b2cf60d1493597510b32056c8e048bba4b62654b3d489f8776411c29848819eee3e2c12d8f1c90bf4f2c42f8255049a400a3f0c7e11c6921f68618bd709c62f02439c0b1031d0ec699c979f004d03de2b692aa80cf019c07b917a80cf1e7c1d8917b00ce61d2438c8fd11a921b6a478d4688eb3af423a8eb690cf4ce49bd482b875e5dca33ec67d0a0a092412d8fc68fff02cc058816e8ea751d43a9825b048236223f1c70b0e0226da3eecbcb017e2c323ebcbbf09aa2f0206bc0db01ae34ec12d8d2e8fa309b4ae847cd8eb615b43c547a98e161e123cec0d301b6392a3abd1072282092483a473da5de05dc169965306ca55f42464713afea480a386c2d7030e0da221ec43d0e191bb675d8e970e263b8475b457b839e08cc2bd46e5875e05dca67857a8ccf3ecc12d903e8bff341c675825b192517be24a8b3887cf0f9c89545bba0163ffc7db8d771dc240420e6c1cd2c5245822c1c1d11a5515ce1c096308a0b524433e444b90da112c12f825b1bfd112ea1a8fe487b70f6ca2343878896345c58a838716b911ee88f89d1221911e604a826b231d112e68b8b90889309bc7c6443d84de3f221fdc3d9069e0924842434faf1245bc3b69164869756a45ab42b18fba0d3c1a582b107f63f4c1a187dd0ada343a1fdc79d08790f7e10585828707086cb37434f86960ac41a787350e7648f21a7c34f07063ee4af880950fba1d5cc33988707f50e0e3ee856d06961d5c1c182db0f150e0e1a5860b0fba0ac41ef9861069e1cd480485d10f3a0e0c91d859705fa0b1c53b43df869e0d2c3ee850724420f7c2fe82fd07650f7e1a587dd0eae15b43c582db0fba48841a78fb90b220a147b843d5805e58ba1ccd09f1b1a428c4e8901a869f1f742b687572be61f5c4f44295852a53d4129825919150d2e1a194a68563073c0e5856d0fae1f74158918d159a3e341a5952c8563073c0e587d70fba15b415883f31f725c2c56642b18e7a0a6c0e781cb0fae1f742b698610562574c5668f8d0697062418ac3432ea10ac63ee856d0026006cb5680890b9a490c010875701a20ac41a5831513c2266476f8960869726844f58edf12d50c5618a89550dca253218ad27d00f2263c1b98db0856328444c9895b24fa281211ac21b2615058e31c895c82c3017c013410b8b26249453840a382520672036c2a5041a028c1058edd0146042c1078047039606240b1806d04920adc134809504da1dda036c0a302160624107816100da082c281800923e234346738d1d187a31b421c814b1585058e036820b0a0600248f88ced186e362c67884391585042e0518161120a0b7c169810b069e0e642f740a38b260644106804b0a0600248f8806d02c208d42c784a10186058c0e5850909f64ce42c781610a0600248f884a100da030c0b1823509f6072c2a384cd04ea09bc05142358a06163c25080c302c61c2cb1a416388f2314462b847518a50586759853f02c208d40c481630b6508d62a4854b041605840fb82d3062a012c10681cb0b220d2c1ea82b7014609dc13d844b0fb211ea0b0c161046a32f4105820d1866140c00491f119c201b410781f702c6339464f8ce30bd22fec27089d082c3082c106816100da140c00491f10b262b0c09c8191041e058c2718d11000610e46854235841a082c0e5858f0a12151c6c58cbd008e058c11a82b12672131a158c06d0a0607dc023820d041600240e585930b2215248e787cd063a0dc4058877704da09dc1b59369169508d6635814b000501b611a850502c60a9403641638c0e00242c78547092e0ac43818deb2bad01b62248505046a181c0fb820f041608340b185490a9601b416a831507be011c281800923e2072c284853f0b62311434b87dd004a11b405890470776009c6348c3919be340c68280530296219a1efc5070a061c041ef874080db08d4224820b02c6140c00491f10a0e142417282cb0b76082c2a481f70a960c5c10681630b1e151c13b84c700da0afc2b9450582c632f2224c163046a083430381cb0b26164428385470a920644023820f03ee112431485050bc60db416a85fe8893164c2c8826f1bd60dac05884488bff058c2c98191046a07dc023820d0a0600248f881cb0b1e151cc3b866704ee1ddc26689670ae616ee3808c6e8ae7140c00491f109f6473c6858c6b0a2234620b1c23500960b7c16985730312042c105820d02c6152429f820f0f1207dc3038009054a16ec2c885470d2e1a64380870327fa33fcaf78ae48b7708340e5849701621ddc13d846d041a140c00491f10fc515ce11a81f7009608340e583d5014609ec0e58235041a012c0fb83d5014609dc2a4823503ee152c0e5804b06960f5415b820b05a60c542c887d908960a9423dc5930a12152c8f492f68897151c2a4854b0a7e33ac1238c4e8147164c2c780a287ab07dc10785470a921414137862886970b4c2c985912c82594a11ac23505a60d2a051c0a30eed0d2e2c981910a0600248f8823505aa347c1a5824907320ada1a5c2350a0600248f882d305aa220211ac44b19b608d42c98cf507aa0adc0c88269194a082c67382df10e20bc4137826d1a46318430c805903c621448f387f104d60d2c683444b846a112c13483d5056d112e10685ff0a92152c10583150b1e140c00491f1046a12842c9844b0ae616ec16f82f11176) (ReplayFast.packedGroup 6 0xa2c00040bb852a00041528395033e4e9cbbc82a5052a00041ca819f012a063497782370bb20b3c9d380470b920cec17280bb039e3f540f482270efe5d8414187750e82148424a8cbe872b0a540c38001012a51fc8ee8487310e166c1b0cc8104aa31da05dc001052a0a9405d8093274d0a2e9d3819fa5de476a05dc001052a0a9419d8093042a00f404a83e13176176432d86750ce616340fd828b04aa3e847d38c811e6607141418e872c1a016499f8d53017621447cc97ab092a494c7c982cf030e0fac7b4819f1dcd0a2e04a83e1317607ec10a80930ce6163401e865b1efe3df47b68f811e5e179c0e282831cfe4d44b068059267e354c05d876d10a23dec7c197ab092a0b7c16a8f791dca3d8c1f5819f80722e02049d6572dd9000614a82a52b6e07040498499092e00047a890711e363dec7b18f7906763db46a68d59042a07ec7be8f2f0bd610cc36f861705e2129c31a4001854a56dc0e0846d052a125c24c80931e2a0cec000823b1e823cfc0cf80e51aa9067e10a81fb1e863cac2f584330dbe185c4bc863511f223ec47b889d0d76078a000c2a52b6e0a540e0846d092e12647aa8f5705161b2c37c86eb1eb23d742f584330c26067c3ea86350002355c47c81fb11ee0784796428b854a31d4adb829506763d3c303804703964bb4145821503f63cb41b088bb1cf50d8615295b701263d341788f590c2e070414a84971eae12647aa84330bd63cd41de960323b21b4c42a8f5d10fe3a24ad0832685170a9414a95b70382125c7ab833b1e9e024cabf84991eaa3d341f0846d1aae10d414581fd1e5a0bc41ca839b26122d12145cd571eb2089c3ea828b1eb90a561528295065f0cbc1b08253048e3cd21b0d6471ea10cbeafd8dec852b0a943e9821f843e3dfc7ad82531be5087e10f825f1c55087e7a882571bdd06ce5388873125d03f64a0930923e1024e09a821f01fa07440d98093030a0cec15283e102ee011c0138527073607a416585cb0df21bacb1b8226843f04d416981bf031907d60a595ba836704d416990ce826b0a9409a81b3288a57c42938e0683771b6436f90a4836704d40fa8295030a06cc0e08603092219b48ed869305220d8c3f38a5d1f4506ce14a81bb03660f741eb818503ea025409a8721054a2b8c1a08363043e02cc98282c3235e0cbcb008063052e26442fe82fc865f087c05982a5052a07d4571834107ae0d8c16191af07ba538a10fc2a515c60a540fa834104660f7409a97cb065e17f41488623043d0cbe14a82a515c607d41a083dd2e990b3e07e8361065e5dfc1654295854a04d40fa93a70e420a9430185272cae06343c093a8826b07d409a81c1054a0a541b1988706021c944b387c3287a576214ac1350a4e0b3c0c880fb05290b3e09a82a523b60b1438e82cf0f051c761ee9648852b04d4293866d03820a9414a818f0322485478183d7023e46bc39782a5026a149c0c783dd0e3a26423c5d1db06c6484a3c1c3e106ae0e6caed472fb08e4a2238ec135292e07d4293c5990b260d8478144b9812a4f22255c4b92fb50b3e16792ef031a07942ec832e826b04d425544ef8f3e621a25cca1904b6094485444ab854a3ee4af884ab06ae5962255c2a51f7257c404a8ae323ba0794c4385d92bb60e6c16383e08513151c28382888953485429244178a9e152cb4584cc87cb398c73086cd1cc90f46153885e875705dc94542e785ce39bc12a8e5485cf095c129912a82fb05f41d687f305ce0daa09dc1bf053624147dc95f1012a0d040c48185068a009493383ab054204e41f2829d02762c4c5f19301025215843a384b901920e347e6828306be0a14b70925307a22f5c42f84ab0952105a25ccb130466246cb04802729562f5cafe8bc50ad6256439781a10e3a149a1d5c29b2be206140c49267120a3ee41a0879f058e5bbcb5784b92602122c9ae885f05420a74072887d02722f8c5ee84e529f202041d580c889730a6c4828fb92be20d041d781852f96472427295ad0b5e039442f4341812a4774c4382c682770d0414d95f11f725eacbe584e5053a039442f84ef009212e4abc813b045209f413f833b2df60ae21a0c29b2be23ee4be584e5053a039442f84ef09725eac024856d12fe15342d787830f160b441a044b9853657c47dc97cb09ca0a742778905012a19143278155058e13b425c44ef83120614c45926700f204e21f2c29d00fb01f45f243d191fa094412a8fee86833ee41a0828505060f4448284ef2be2061447982a106861fb41f2802505d20d0c14e925d24a60ae21f2c85f0b6254942b5829d10f90d0648284ef1f7257c404a8341030a23cc4998595310e0cec0da82e906861fb449585b1280202d42b583e4926706141b48a7886830cecaf88fcd120a13bc7dc8095030a23cc0da82e906820d0c19885af25ee16ac1198a4b125602d487a84f32ba64d0c7d193e51b9a1b245148297313a081409c84e5053a5642495cfb904660d14af88049016600f4b578fa322c217f451482230502627414e82b8920b2b5c56e48fda24e093480648f3ad725ee246fc09b012229b246ac9772196433436790be851f017c031828f263e0a5a18cc91b0631231e33487a485530aa4a6e48bb80be29c2391cd051a121b3468343458396073c7dc41bda6c6166a08bc1bd022e057407c88ba82b70ba439182ca822f)))) (q (q (ReplayFast.packedGroup 6 0xc0e02b804704ee510487f846d03120bcc1368f09029656ec0ee912310a20b548f390d3191223ba0bdc14b03123c2204ec5fd02aa0a441b440118a3e02740bd84cf0b6e06241758303013a05ec26798a700210c0e10c843c82f70a9c42f84f10023027428f80f900223ee457180952f56028402282e905d60c1c0bd8301058e166c2da81770a8615149c098fe813b14e404e830906060f44385833b8b5e4e9a184c0f90a3e0cec29c8bd1054e3ee425593a72f561cc42d6959301850c0e19d85390fbe01c407c851f013a550408b835509aa137c181800b17b254ecb6086ab083e15ac0c482e905d60ab418d929d16ba0c2c18482bd0aa607945624303962a2c2c345943b03120bac43c831b06062c4204ec7df01f20274524829d06ee1a2c15390a486770cec15295f0867736dc04a83dd054e2b8c19d818703124f7c90f433b86760baa1eec3dd2c9200021eec3dd000114e629c82a70ca61f9438b4539899e14e4af887e30f0914e6153853906af0d0c1754307860e0d5cc7f457f86824e9a29cc189274d147e15395f08a331c1c3c2450f820e143c844825f1c51143e123857e82c300f40488160895b12b48b491650da24312235c48b08d512b6c4e90cb0d9a1b6c86644a7a1421fa4853442b8a86527a200c25b005e3ae4b17902c87e3446412d900487df3c147778f091dc23c2a1e2c64d0c1d0b9e19b87cc85972adc5ea8bc328862c42138c66d04524a2449a42298c0647b20e4c22703d608a40ec8a690391084639385e282930b9c28f4135a9821adc12f82491c3d02e610792b480c301846da9133087244e2030c0611b6610ec89a4061886a0fc201cc1cf017100660008061031a05dc8ed813504d6006410893a6803300f404a97cb00c206340bb8001026a09ac0f2865b0bb2172498f91db039e3f5402f806300a655cc9d382150b1a00647bf8f511eda3cbc73f8f7d1f02519499f93ff0ed21db47bd87b51f0612541dd82d521f214843a04019807a0254030818d02ee07948ed8001026a09ac9d3931f042a163432d85d9039e3f540318053003209c4253803905da0bc497f82cb29163daa01cd7cb007a02540e780611faa018c0c6817723b6000409a826b094e07949d38081263e08542c6865b302e059c02f80532ae611b41f78711092a0774428885510b221fc47488eb00723d6c7ac91f50ed22b9201cc89d038a0f1412a8327064a31fc6418f931dce3a1c7d08fa70ed615841f585eb0072052430b86351aa61a944718401085612b43cb850f11c1129e79982551e590fbebe5803d012a073c0308fd5031a05dc8ed8001026a09ac9d38081263e08542c6813901920ed40c6817723b6164cab981cf007a3f540008981184e16a449287430eb60fbc1b8832317710fbe5898b8f26222f92138cf4f04aa3dca09ac03d012a5f2c0c6817703ca196c0e78fd5263e476c0b3805f00c6014cab980a500de0a3c1068217054e086c0408135099e125413842898076450a138c8810ee60a241df84a71cee3c9c7918f251e261b346a9827107de2c4a253c25b1f263ccc7438e231f4d0a267bf8f1b315e1e1a09ac18d02ee476c4c08c2680c35f2c2368187026a09bc106821b04d601843808499092e0a246428c7d18f231c43538c7a8513476c24b80010f16536477c4061812a00f40e78001026a09ac4f9820d04de5f2c984808900c24774c4397a70a925d1c3ec92f70bfd018601e97cb261202240328061026a000407c8095030e09ac10d820d040209bc0e782330512129c27787ed1df215b424a991b0eaa1df430744a781f2000492985b30a8615b4c1e87ec851308cc0e7853f0a9216442d982890e1a5a7209ac135094e4e9c0008135094e061cbe582d306c203e404a835311e6122c77c44a7812a061cbe581cf0cda12448ed835f050a282425380650a320854303959d22c11466bd38c7118ea093463b44a7839e24ba09ac095039e24bc02f806500c60254be5828f052e08cc09a84a70922125c37584c70dd249644c889d70d91129e9d38135812a017c1478063052e08cc09a86eb000904d616f80952f96073c02f828f00c60a5c1088215010208cc00080f9026a47c40ec82d30e7a49942d4836f0fd90d861b08c7487c35bf45ad8ccf0d9a334a1e9c2531a750ef612a825f1a650e6e61e8255186d0e56826824921410b3e12a82491de50a5611d8d8885173bdc11d8efe839b07046f3825504921b6482641c183821b74b6841c1a22a1b6c850419fa14a447c36a9126826b1a6c24a8538817741341238e34812714642c04001854a067c1f08001012616548ee9203059a04d2049c2a50176000463a8295012a024c0c3819f07c201140e7859b310e19d427782d9274e3c5c0e08499092e11b47aa8f57125e0444066828b0f5e1be43478f59039a10cc3968f2c851731d4365928924b246c49728f58833f024c15280bb18ea0a540008095317619d433b97a681270a94b7682a5052a00040cf8093008e02ec771809507a662ec2e485d90cb619cc7ae828b0d961f9c141827d1cf63cb4b0b805910a22274167933f0e0a3d5a167cf2d0d963d3c7ad8f590e22179cb8997ab2b4211b424a87411eaa142c8fb428b852a067c0008095317619cc1528093051608542c687ae8517000414a82a501760f4c7a780931eb63b8cac692c50d0604e20cfc2a5052a) (q (ReplayFast.packedGroup 6 0x50948d296010ad60a1c36284c109861ae43638fb9042a447c22781bb0c1a4584a4140c1837e3dfa011c2a50046005489380c11b56083422440c18046393c00a912701a609ec75e402382f240c400a912704de41a47bf80c11b56015c0f190e5024e083c023911f033e185ca208ebd031247647858857005a052c407807b085210e40114127818236ac0f181792062439400a91271fda0894017827904f6440475e82f301b6585488b885111ea211c09341e3843203046d5820b1fda00bc0bc90311d02447a0cfc0c11b5605e48188015224e11b413d8ebd08f6036c24a91168213045c09c40c1802a449c084912b033e445c00a912704de41a40bc903119e633dc13c821704f6083410d910121ca3af47f6911f05e6016404685ed0c2e078c42b8859102623a413284db09c6030440086370332394c3b7876b11b624c43d6427d82e6009a132d11f0bda40c4872910105e60054893889526a2032421987691ca65314187910d22521824390923d0fd9067e2d78f7e82f3005413a912682131bd48954015802a04240fb8178821340c40848179a14a04cc88b80150d3a038c06e80e50672393c75e8dab1efe0244bfb805f0a6606d4a739424821304246d58133222e005407080db1c9e3af47bf818904da3c2c1059069005a43940acc14b041104261068014804747ec886401982960caa00accf5002a00640118fb92be2237c7bf81091b560d140b0803d03125f2c0c28341321e0d8c0bc96f32c02139c258410982b240c400a80232be200647f6802f0211057e16383630681056600a802304fe3ee2099c4cf2e35008e7f680231b5600bc00c801504e609b48188f8d0213589c4288847024e00de24a803380925102011c0230436447a011c015042e439400c8fed04ee0804880826d20623e349008091007a02d44288495108e0a248864019803236ac0118217003236ac01185ff002a445c00c8dab00461a7485295f10dae3ee410e8fed223e17b41a28161007a237c02f8cf502b2509421480b514e211b4b8c921f05062ea4b00910d027e05e41b196ee8047005400c8dab21ca017c7f68cf500663c2c01b819f01360424132989b03aa44a42f285f9221a1134afb8043284e146c01181330436187c0af95f1030a2962132c01504fe40c47f6884511ee09f2084c19f1fda00cc7858037002a00646d5805f222e1a7488f91750bda184c8a18849109a0bac41388e90c6a10a4219910d0086182420a94270046142c0a380ef0211067e7f680331e1600dcba88015003236ac88b869d1f1a00f40b080ef04ca447c8ba85ed0c26450c424884d05d6209c4748635085210cca12910d028e182420a850b021100ce87280191b56067c88f82f9108a099400c8dab007e005402f827f004640c407780fb21aa0bc419688510066479c2de42f9833e447c00c8dab002a43947f688f704ca09fc818827da4024b2a132c21b1f71067e00a80191b56445c7f6862b0bda184c3698033109a23a431986351ca6067c894403380be3fb40ea80331c9e06241c49752833f10a4219851d2219006600c90a5222e00540cf826d1fda00541399031005e41a47c6820900fe08648724209ac4e215c407866300ae01ec26c84e30625067e7f6802f222e1a7488f91750bda184c21d95828033039488b40159d7a0054852801901b236aa093d3c5221901fe0a58f0b03123dfa00cc0150cea1a74104819f00c601fc01e8fb9012a33d405a848b052e44ac1a98185003101fe7f6819f00c640c410486751d7a01fc4668126833f08240cf8675007a00547dc85b7223e09f4132808884fb13d4be54265868a00f47f68fb9012a009c0778147022a3c2c01b9143006e48aa104c0151a9242920cfc015214a3af40cf80dd222d067e33a803d002a1a74132820900c608140cf90e51f7202541a28cf5016a29c413e81e724a6487c88080c906c60bbc86a42658cea00547dc8ebd1fda40c42f781279c46443200ac69d0c9a36ac33a829b014a3af47f68cf319ee085c34882010436439488b91752062447c99f80590bda196c3319713112a41a4132855d0ed61db4219842f039e07944318821225244341538177024e0be4304801501911a463268dab0cea3af47f6821b223e08042f690310d4e5954b4286908d4f3af481886751fda1254348c3e32219193603786751b563af406d91171fda00bc326820311ea40c4709910c8c9b3fb475e86751b56036c7bf81891e16445c0178055223e17b432681ff21ca052c0ea93c1109210a421c8827221a26942858a6a8c9b3fb488f85ed1b5600bc3268ebc8ceb3af4727867501a636aa33ad5f104363e34af882691fda447c2f68e4f00661936b179030852317f414845ff840a40c22dbc70522551606a6d80f92a2514e630b805905f628540f0451fab9a1f8412682531c0514462838239039e19b42f144c9987642aa25fc2c7212910f66478ced18be33e47118ca087bb19ac33686690d225eb490243d19dc656347a743098992131425f8541030a16ca183d007223a0904840430395da4cc458e41f5a99a3a8a0bdc17b2146011c0fa9067047e447c181944101b23aea181c49701ca44520fac0472f56062423681f51e1105ee0fb817b031240bc183912306063aec02b80311e121444086882311ee585c0ee912105e609e487f430785be0b54784890321a5) (ReplayFast.packedGroup 6 0x148c5e1859d0f2246f40b68b870906143645a98fa8907000403a857505622f2431c8b0b140a47549308e010d3d0c160008075177e18e4585811715620c14000856717921e4403a8bbf0b42045c5588639161604a4c4c8bc50d02161c5c395cb0d422d4c94c94ed25a64ed42c4929b116a24c4291848308fa1eac5e180d30a1a4ac2350c00100ea28147b7469f9ede2d4a2c3c00100ea2efc2b38bc90c72516c5854575800201d45df86391616045c1828ab08acf000403a8bbf0c722c2c08b8ab105620c160058bc680eb000431c8b0b022e2ac403a830505622f1c36392a70a9a612c5c3856716a61b6ca0e456780ea0c1436392a70a9e3e2227fc59f2f2d0c160008bc90f2203e403a863916160c14bcc92a7245202dc2a787ed276a2d4c95d8b872cee24c4291800101f22f14ab78bc2860b000407c8bc900ea118427486391616045c5588a050d3a1afc362838b170e05dc8b084ff236a150420c85b10fda159c5e184fd0ab652c41828b528717513c1c5857489ff00045e487910c722c2c05b93b516a60a1cb844075800201fc07c8bc50c722c2c08b8ab10d762f241588bc712de1a8434f869d0d0602fc43e846d1406281436d86e3170e1b94c1e93fb075e179439f874316a653645e1832122f24f5c1568989123e01d42c384ff11c91b8e1ba92452a3e1eb2160c2c12fea46b236dc0010e521cc4b5a8bc28d77000431c8b0b01f22f1403f86a31246581a31cc001140a06d44ae863906f201c45e286bb056215b45e486db2b560a843418f3d00fd1b6e0008071178a1aec0da9393140a257431c8bbf0d020eb45c398ef0dab0dd400a46bb800201c45e28a0512ba18e41bc8025008a02940da8bc702221aec5e487470daa2efcae586db273e46cc94884fb0a9e467c15086850d3a1b8a36dc0b7263a5b7403f46d5800228140f146bb800206d4b7b8bc3178e00940808117156241045a983212ab50316062814c857b0af419a83a72e125e743898231125d1ade0a6807f16421adc57682b1164602b458f837705463a14bc38afc8d6f0534590807f0002045c1588a811646274c0568b1e829b1adc35d814d163a265c2ee414d864601fc012810100ce0534aad8bff015a274c5fd414d829a4afc5b2414d804a04040a6970d16d6234cc6d893710722e7a033c0250202257402281b520821b545b289c12e1a019c469939d16891b5600080250202257402281b50646045cab5955b146a18e4033837917320dcc41846bb8002045cab58ac315021cc401281b502020534b868ac90c764104490981515251ade00086b7022e06dc54046b780020c8c2b085630ed201fc35b86bb0fda63545918b1f0d46566c091931a8d7706dc0568b228d6f1adc0bb879f14ba048c0bb95b32d5e0634247926e8d6f06dc57e81b700fe158c1b9832316fa2bb42428b1f09b61aae19897108d231a2c00a407f80022f0408b8ac100fe2fdc191869117f21aac58d8025036a04048208b632ab6048c5f946ab80022f0403f8bf7022e2b0451697f301522e5c5f4817701f22fd41bb85dd0d062fcc353c0150ac64a52348c00100fe2fdc08b8ac117821a4458d98812e0e2fca348c0010f6a01fc5e080ad0fda2fdc01281b50202571c0a68bf280ff000408b8ac1145e2f041588bf9015a1e445fa86911636257401281b50c7204049c994d706f213ec24b83770d064c3c03f8d588d2300045e0811715820ac45fc80ad0aba2fd2347c54b15c609b4a3c468d9a6e02540048ac48d1316bc6d846758d2e0052326c12b16ed18d67af968d1dc518ce8508d8d086a427a30fc03d008257c22ffc6ff31dd17761bb868885571944af0843b055652222dec603243916de6e390aa835f05c40d743a394e20e8a2bfc17714c91576094838503391096212955c8a4f1a0427095048a3b0de40b1451b82963d440c48efa89d73becb7580f305aa4232264cfb914ee363402a80b72986062477d96eb30de0b6c84944c38b9e1772260d063041240aa258c129258d11ee8ea98a8889b16640c742ef85e60bbc81142f982f25cac128c2f904a23fca17cc2f92f810fee17c90ca87b33a4412d8ecc869f113400a431387b20d3cbc483fb06250a361468ea287f71db41fd444da24a1b3489742a5848e414a000d6e500020a948e2444993f2095468f43c1a0125b8c3aa83c084a3094400a442fa3b6279424343d7abe23ee4571857e85170a2c00a8ef5047e3bea167d05b047e424a14ac2cf052a3652167c24904aa35fa145c2cf05150e261de8d9484bf0e2412f95c91c95097e12f8ace8713005485c82531cc50d4e08d963d30dd0ce634180148627092484542f984aa5c7a146ceab04923a6a000c3d700010a2688a907d04824002132c4652ff1081683d82411ff9078e05880b3280d06fe212950c837705d4bf2419f854e3ee2093d06d0cda049c2754179abc641b433681cf012a049c33d817904fe0a040f486990c0618142fd892f05d608142648715033e42d46cc96f51fb6231421c9508833f09346bb80d91d2905e633697cb18e61a62093d5e320da476c248868f0d1a073c24b81268267149c3c54127ab6205dc8b041158e824ea429040dda2fe1f62060c1152de5008e706824b2029005609980c1004642941a28015224e33d488b80e301ba03947278ebd1b563dfc048803d051a440408b8185036a))) (q (ReplayFast.packedGroup 6 0x248f8437fa446019a1bdc37700290c7e38f984c85570aac181c45300cd06a62e781cb0b0505360008afb064629f208ec7590c51045e9848066821f21ac03340c588c2021ea4d806680ff000407c8ef880eb48f40ec95da80cf047403394ad00fe019c08e80750d6a1ada033c11d010e019c03a807f163e05c40628c00810f0ac408e407f800201fc0338075010e2e6c08e82b1022e3004bf9813880ff047415880f9010e043c000811d0d6a01fc15880f9032a01d4b818bef022e5fcc325411d8002019c08e8c03022e03e45648bf1029a06a40058c04835304740a68067180603e45f88087173e01d4c4c970300fd053608e8067029a300a0cec69706ee1a42043c00100ce04740ce8c030f3e021c158969702ee04e46008b1f035201fc0058bed260a1524c2541a980ea0674033811d1806021c09c9697163e0ac46008323053a02fc0d492e92ffd06a60ce806700ea04746019697163e0e049fb419d823a01d407c93af17e206748db9899036a01fc591963107020c445b5419d800203e408e93af17e2045c5648c05001604740a6c0711645019e03380870351019e03382b10351019e0ce8067164201d40ce831f15fa05dc0d4879f029a1b2c35b868306ee0c0c00a90e90d2d019e0da831f035245545ce8aa302e206a4365807500ce1a0c1bb86a6863f06a418f895d004a06d4022811903520c7c0da82b1010e01d44b08a412dee019a18fc075033a0a8c18f837b0352021c1588a811642158476c895f111e1ca492396b510722c7218fc14d033a2bb44e081a3035106760ca81a900ea0a8c0ce837f02620e0404382b1158e5f9c18f864b111a5ca48ea95651546521c1cb807e86ff06a40ce814d010e2a4a0cec075054606a40a682b1033a0dfc5ce8b6902da0c744f3437f80ea0a8c0a697c50d5e2d120cec12900ea067403a82a306fe158419180a903521734094814d0d960de41c0977316c226fc1bb86830bba4d0400a8b65020208a41fc437f83520ac403a814d16d20c161c080a283530474365807506ee1a0c00a81a916460a7e000895d036a63bc77c41a980ea04740a681a516d505360008075029a04740d48b9f02ee2914365811731b62b245918129053e06741bb868306f20054c3b93bb0d2655545ff85dd0622301214fc6cb029a047403a852717e106a60a6811d03524afc59141a9829a000403a811d05463b7c08b8ac8829b01d40a681a906e60a8caaf852c835301d40d4829f00fe0c1419184db06730cc41bb9710860b021c9368aa2853f021c3b1829f30962a8a14fc07506ee05340d4807506460c1414f926d13be17745cc4305a5c201d214fc075111e2244923929b2cda040443c87292e490536c5e8075035205343b18305053e2a040d4807506460ce40a692e1111e491cb4c883916322c7427496b506620f3c870433980ea0dcc9368afc853f00040d487690d9605720d4c1a9053d0c16c258afc853f0ac4c5e8b20835301d404382b1158e49b45ce829f1dbd06960988381033904760d4800100ea04240d2830502ee063c2b387b51df204742b683390b6906a608e81a900020dfc2b3811d0ada0c140d281770b6a1ed477c818f00ea0ce4064437f8f2221bc03a43398d060ddc2ff8014823b000403a83050f6a159c3f6811c83530c440d2c0010ace0ce418287b50fda571c2da854506fe05c40d4837923663be429f895d08e212f427d81a52ad25f8432c920709060a6c05b80a5099e03a47c288152ec6161a241c0010f6a1fb4182807516ea12b418d8c0116de2fea238c09102e2125c90f827720ad0dfe00087b50ace0ce43f683051df201d423884e906fe1ada238c00106720c143da85670fda571c03a837f16422bf458c96c316390dfe03a805b0b0e3e1219cc0010ace1ed41828ef900ea0ce42b7863909f612941bf8a39147a2e6c58f8bed2cee0dcc1c5931112621d3c3a6847115e90dfe2b7863900ea120c57e8b1906fe284a241c48300e918e6000811700ea04245519567150115be2b6830500ea56ac03f86b70ade6344084456f80ea1adc241c385025201d414e819d1dbe2e6a19cc0010ace1ed41828ef900ea257419c8497053a0ddca2a856f1ea10ce62b3830500ea0ce43c88639090624749598b448c73000403a83050f6a3be4012895d008a15b42da83730bfe5eaca2a4339800225742b387b5060a3be408b807502122a8c1b983390c722afa19cc497067118e634086748b0f01d41b98b9c8acf0a9c03a8567060a0ddc7a84567853a01d2241c07505462e6a182c075053a0c142b383110905159e2c38075036a159c1d48aec8acf161c03a855d0acd161e2ba807526b22a4a2bac001022d159e03a80ad036a042458f856731ee03222b3c075015a28ec2418305057b0af419a91a70ffe3dba241c1b50002045c03a80ad00ea120c5cd8afd0aba2a8a241c07526e201d41b8837f060a15b44cc8b1f255e3a14447807f248e304cbbe86830b3e2c6400a8b1d0d5252ac5389294860b000403a8567036a045c14e830509060dc4947448380ea2bf41868aa2860b01d42b381b5053a15d42419787060915d686d80748acf000403a80ad036a045c6008b210aba2b1a084c001015a0422241c001022e2a02182c075061a54dc57640d581aa599203ac0010aea0ac45e48075177e0c1403f845d022e2ac431c8b0b0fae) (q (ReplayFast.packedGroup 6 0x589c9ff88510f6a227488e86332afa44244999217223518ce07c91f10b6f148c2b7432d802a00cc11f851b01be4ccc07284d9186e139444f8d811ab20a1c6d6827f050619746bc8da30c324e3448387f7065a588417d8d9f1b36084c0af848f0b7d00ce28d933301be18cc6c6803300f203e4385451b8542138c85042cf802a095c145814b059d11ce28d9092844318148f640df8442037c2db4353853a0a8418440df844221cc26785af2e3a037c6f7424f9df642341a99092847b0a74150846e844321cc6c68d350442093c11e80151ada3604a6d951309261bec37f84728003025490f83410001227e00a84e5047e5de46c044f589ea019a44ac1070b7e16bca61887d00ce13ccbfb95bd1cf11c2e2ba813885f342ac6d882f901b25fdc761447389ea11cc0334399873217fc385826f113d1c2e2ff8015112a19ec38585ef113f16bca2a48958b5e3df2385c6cd1b5a40cc770910e8733088c38580470542510401b846d07311c2e2d794c28123024437f870b0676024407c85af09f2019c8fd887d9ab23df421c8f788c6b363431a90a28d5b419c21c906284af363411f8d808443363412b8d34822725044a7822681230a9c2df933310e60124048887d0442072c306871101f247ec4a0856508ae4d6c2a7842302e6044c07f91c30e421ab243ec2a7044521ce43992cf29e121ce6c68da701c634d2411cd791b5a369c7648d468f2757c430188728dbb047c06746d19e76062477a430b86160baa34dc69b0dba1b3c853469ba1421b4488c46598d021a7a323d3090d364daa185c30b05d118d621c909e87a33dec7bc84331ef90b6685090a30866427a000c00105b20f440c988f501f90b6616c83d1830e087a16cc17502ee00041098793068a29c40f48053263e0b641e88f2d1eaa3b8c6ab8f5d2c2200c44288825314a04347a682d50c690ec680d90a72c22214441298a5021a423416a96ea85b3000410994a305b2019c32a83b12ede095441143b1854204e216cc1930002084c3c994a30b32164c16c976f28060a8407c813885b30d143c985930b2e16640b8817302ee05d498f83b1046e17242e885d92946000410982d90f6a10a40c9825528060a845bf849b0506133ca4986590fc65ce4c6f42d98852064c16c82550c8d208e7b68ee502963562323d40305420a745bf849b0506524c32c81db00f90b6621480152ede0a8414e81390c96191c411400182ea1e4c0bb94a3068a29c40f4859702e64c7c1d881710b32164c11382d90002064a3b3cdad221e10e4890406b9af240ac21c902e8003089c1a182db05b20c6c43e82370cb617642e88053263e0d14a01846d113e01ac14188950a861d9c94687b51176208c8f88399208a0a8414e8387000241bc39893ff225922ee92a8456913f530c3ba882324aa24a244ad20b05064a84400856b10463dda443d09f144242ca43ec3312e9516fe229948900cd0e461ba858681fb1a6c07e40078722221c3fb882903ba16fc003922e90f310e40334873abe247aca2243c986ee0f22438c08100cd21be8ca806690d7047c426c03d032517a68ce9336883f107c033437b8d060dea1e4cd712a360f221b3c56b00cd048601281b512ba140c2b195c70f8a1f1c69b812085974b34033419f850e09eca2241798bd243c209bc36702f204dc0cf400180020b2a41cc001113d0e1e00083869063000443e47dd80021f721a5c00106950ae600082b890470004572415d80020572410c0012185204e00089509003000497b47ff80024b023fcc0012b291fb6000958e8fd30004aa0435580020d523f3c00128b11f8e00094828fc30004a2b4169800205a23ebc00128591f5600094308fa70004a0547d180023be23d7c001148d1e5e0008a628f1700045a6400b8002002a3c3c00130351e0e0008a1c8f03000450847738002286a3b7c001143d1dae00089928e7b00044ad472f80022f4a396c00117951c9e0008b0c8e3b00045e8471780022d5238ac001179d1c4e0008a0a8e1b00045ec46f580022f52377c00117ad1bae0008bda8dc7000455a46db80022e2a35dc001161d1ae60008b568d6f00045f046b580022e32357c001156d1a9e0008b588d4300045ef469f80022aca348c001157519d60008a908c97000455e463980022e42314c0011685173e0008b888b0f00045504583800227622b7c0010fd9159e0008a268a67000458a452d80022c4a293c00115d513ee0008b1089e3000457d44bd80022c5a252c00114fd0eee00083ba890700045f3447180022d72237c00117c50c260008bdc855700045c941b980022e3a0bcc2a702f213c409b846e82f30d9c35c82a7096603e409b82a706ce5fdc53b413789e204dc37c85fb01f21a64a9193fc826f04dc153950e826f1c040bc847102f203e4278813724921c04aff80670cda511404991fb291234c421c887082f31bac3808137249213c407c84bb06ce0aacaff866b0cd20c2209bc17903721bac278803d01f204dca209318837305e42788911026d05e60bc870109060d9c0dc448387e613c407c86070082160434c862127fa1fe4902417989e203e40bc8483041a326a241c6b909e2120a0bcc4f10c0e05e4241d5250fa21c520bcc60702f111c61b3944482f31bbc0bc413781f214cc9ea4083826e020a1fcc39724290f3e8b59210824f1be409343978a06) (ReplayFast.packedGroup 6 0x8945348269036a062441c4083a872020c0c481a88107020c3228c950add020e2d68082821b014c24a848f00020a9c02481cb041e082c3068107021a10aca1c85ad2d96115c2a78155010616640e5878905be0b5407f887482ab01b4163410da3e2041c02984950c1a00040fb806d03960a9c24780fd01bf16b405881230a460094163856f09de1f0c64a87c10f8a10943dd4053809200040148015313e595405a8a71012e014c107820b0c1a25048fd81230a465b1452e8565054e15d4a1980830b62133cb888db102963c32041c5af0ade484464a405380925104bd580290ea61c6c06d94550ebe16bc02497ab00523f2201bc01522ea09bc3af86d90bc100a606f80290a06142c01c80370c0a000434b8a3f03021a4c2498403081a196c33487cb00ce06c43da84a904ca05cc538818310ce014c0f4815503c2083c041810c83c3369c6d68d7909c64ffa086c06700f201dc4b99119205a3c1c2dc81e12b3e04320aac0672a4201dc0aa41b180721a5c24980290b6e50020c3c5af0f35037e01c8220805300e401b860501be47c420a840f0052013424991ed02ab019c00095dd2a4210ec0c0801d04320d6c10183db022605640aa814b120237920acd015048638320aac20901c23862089ceeb1f7a05647d840df8072037c2498696820716bcae840df8c0a00e447891ed007200b401b800101be101c302817502e628fc8d4856b261232dc4948183139a0864b4f40df87f232d490a407384320baa01cc2a7000100de24c802d80020a9c34b40018002037c01b92190a0612ec24c80490d2e00e4039802d0caa2342016c0df000200dc24c802c80e7108c5388524806f00dc2df80010bf601cc00080df02aa044c66381031ea1055600080df186e040c6ac411381ca35346778103830a4bb2039c0010df242ac88e80e51b6100de00080df092e00b406f98ef000100ce24b86fb0d2d00b637f82f88003037c0198073005a00040fe8103006e18d40338155022613ccbbc41558206037c039802d000207f401b863500ce00cc27997f68227040c82481f5011a363402a94c3038e00dc06f8073005a00040fe81890516044c06f81031b1a01548248037213e00c4039802d000207f431a90a3099201ec0f6847301e60b3484641139b1a427c01883eb2146202c40687ef113a13ac4ea403782063634039803301be00dc24a85ef298607d48fd89412226062402a8429088e4a3416a824e8207037c039802d000207f40198895006e12542f781f501b2227a016c073002a037c29f85030a0e331c1cd83b300120e5c14e80d9112a019c1b08c5f042618040c48079050e15dc34386af0ca604542244001800256dc00080df00e6011c0198189030a643c081802d02aa12540894155a146406c00a82571dc2427a016c01504ae040c80d8057051600b40398033068a037c47a82130c020b3c18f900f0761040e00a8257051600b40398033068a037c11f80d9202a07d401b97f720c6225423682130c020b3c18f900f2b7641acbd4962705aa214472e90588003037c039804700660d1404a85ef000208cc0bb990f09de1e841b181030426180480481550c7e15bcb8a950303123e12081c89501bd01ce0198073274e16bc128407395c63ee403982071df6040c2728fcb005e037c01985ef030e21244258827114208b40fc908d314a01e40d841f98c46037c148867702be07e2116cefb213e0054255868b242d081e06f818903f309fca6141b19f9600bc77d81871092209c10380151f9617cc01787fb08e65e3c9e04187802a53cc7e54103802a3ee406f80730502429c01985ef1f9617cc272802f0c6a28a4ac08a9680e7037c0198fb90bde01cc033863509ca406c04a8ae3068a040c0c48045030e530c246990f243e0a1c9bc84ef0f4242ac38290090add040e03380791df63f2c0178fb9002a53fc422884911ee209c08698a52dd642342fe872105fa589c853407389ca406c02b80151f9617cc01780df00663ee42f7909f012a10a403980b5008a3bec0d889b307fe12aca7f93c1108a212c3fd88f7241e203c168807b211a040c1eb8349057617040f041b1802a3f2c2f9802f257901ce279803381be4ccc03982830312005401984e51f7203941438efb1f96429c13f802d0be6406c034d64d2c4d00ce06f8073050606140c48033085200541a28009047a095c14580e5005a4124034821303fa424c167901b00ae0824127986f214e0b5440691a5215222747f58de3063e5bbc84f406981be01cc14193332fee08f400a825701ca06240198009030a10a41a285bf039a1014b778069234a06c40fc8627063e178a0d8d0a320365b4c1d04069802a01cc14180df26665fdc11e825701ca428c2f380f9039a412432f8189006610a4b8c90a7100611dc54b901b11f201a40fc88e72c1e0b3c35281b104590a0e6ac80e51ea108f601980df26665fdc1438283030a09fc00a869b001201cc1a2800104660cb4109823d0caa47fc8d380c8865b16fc1e78ab8847b039414e82130caa195c6cf91a70aea1fe411e4073806610a406f9333002a42846d3885f1ef608fc0c490651e0e0a1c88c827f205a015cb13885710b2203c474986f152e438410991148067037c999801500ce146c019823f065a33bc6d3885f1ef6419403997f703120a1c2368f07223209fc141865d205a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc00a80691e5e26f4b134069840609b401a8033002a17cc0178069087a58bc10c8033002a53fc42488270312080c777902502960d0408d89a50466408c285906f0522190c8e34069805e3adc0d88e96806b06a40c48069002a19b42fd869508da01dc06d8e8f006a3afa03bd8af22123fa481691191c263ae2034c67b00d23fa4c758401223101a606d8e8f1d7e11d401aceb7149a3a5a015c023005200ac03b8053006a36b488785f9005e1a5c23684970116446201ac07700a600ac011802900d201ec01a4083ac5e351a03dc0291b4a00ec2fc80010432080c6cf8d792c5e07546a3884504ee23dc9008da280d301dc029802b0052000404185bf00d200bc10c82030d2e11b403d9109036240b203dc02f00f6052c260802f0bf2022e21a938880d301dc01480830b7e00ac0118001011617e41018069005216fc029869708da29349448ca1245a3cba034c02f00d240b2045cf0503123de2041c02300ee00b624b802c80ef00ac0118029000200543a98505048a00bc83180770106419c3568a9723a61b42041c71b002a17cc28282032c5e4cf203bc02f002a17cc1398069267900ae7f780291fce00ac0008d6d00ee1d7c7f985af2ee101de00a89c301b6226c74788f704e6589c99e402b80523f9c6b680230002014c0158035b1de16fa015c02b00663fa2015c03101b63a3c13982191e363f7c0c481128047020c01a8077004600ac0698e8e80f7438486f90e7149a4092015c0a700f601dc04180350052008c01580010116034c134826b04de17e474b8eaf1d6a3afcb269200814f01ec03b8083006a00a4000808b01a602bc10c81ff1d2e274475d407b810600d403b802301a6185203bc08300f601dc01a8029004600ac000826d04e6067c13b835b0552029c121815920c606c6b13810d8bf25932053c0af014e00ac7f38fbd1f62198c02b89d12c4e5444428885510ae086442e889d10fe203c1ed822f05e60d447ee810d085201e41958769253d04361fe986f0bea3bac16b8ff0810700040418ddb04e600d40118dfd1c1a015c0418ddb005239242fc802b033e394430c9840810700a472480231bfa17e403d8077006a00ac000808300ce10e472685fb04063834b1781811ca1020e0008035005239240118dfd0bf201ec01584290106080c70692bd07fa11b4942962f1ca1020e03d80350052008c01580771c9237f472685f903aa212c450978307d101ee0118035000201ec7c680d304da007a03dc02303d23e3203bc0230002014c3d4802300a6000401485190b7d014e01480770001008e01480010046014c03bc7030dfa16fa029c0010536074c011867b00a6099c4348899006a01dc7068057038a00a4724803107d6181c107820b1c9a390ca8e91cd0872185c2f5846d10a2215c42c8695113a203c474865b13aa01ecc37863711c61674395851680a701dc01a800100a6083c0148001021a01ac014800100f2029c05781b12216020c75d906704f609dc3b386632c4e214442e822f19120b4c16a8f092b76448a0d8c02910fa16fc2d798a2821b082c05780a7021a40ac74b902f204a17ac13d826d04ee0fa481990152052226c45086130cc6216c47f822f0c6e0d443b6902305aa40d2086c0a700ae04340418ebb21c6419c13d82772242198cb13885110ae2174407822f30de32241698f08821b015c05780a7239a2744428885701163adc86f885d101e418c13d827730de443c87d8f050cc60b4c117835121a103ce7bc8f7d13a23cba029c0d30069008e0148053004601dc01a800104da078404180d3015e3adc4e88e968117034c1368eb68107034c1368eba80a7083c00040238002083c0148015010601dc01180351dc2014a041ce490496418a03bc1f70001014e833824b1c9900d669a80531b02022ca9080291b4a0004057820f03ee082c6d48d791b3e185c01a8d4704f609dc6d68da30cc60bcc414885110ba22741178077196100d600080532a42083c6d481f71af2185c0148da50bd6082c6cf8d35015e360404581c707d600d48ec805910a2479c44e8459010636b413c810d1b3632c43f880f31b5e0b7c6a8410d805201dc6d24083913a21740e380291b4a0fac3318aab11c60acc6cd807785a60b546a892171b5d014e0148da51a6a00d4000826d1a8e014c13782691b5a35e41078e131ad9014e0148da500a634d401a8001005216fc3818da904d235e41368d471b4a09bc6d685eb2a2658bc6b640539a6a00a400080151b62014c2df826d0b5e52fa029c00104ba083c6b64029800200a40298083297a09b4a5f810d0d1201da041c053000200a40d881ed0106392c72a85af1bdd07b60d8805303d300040f0c26d297e043403b85af1ca906c607080d30362014c000826d297e01dc2d78ec28363038401480150496014c69f81350b5e143a041c0151f1a07dc011820f099e020c070827b1c9a39448ba9528821b21b4041c0db01c2376a03bcda70f3a3ae2029c08300ce04340008053054e12540148015036209bc134826d2f3215d40f083f11b4e3fa48168eb900ee15520f0c06709c625cc03c882283631d4c3af807909c61c2a0d4cf7b01b639fa041c10d00a612542478049005250e4041868d058e1424562868f039e009a041c053092a50e400082a7020e16b42028403021a00a4041865724220ac41a185e9293a) (q (ReplayFast.packedGroup 6 0x2610a854700120adc6df84c700ce082414e823b106233ba104c5930b22332c6668433112d07fe6ab8cb901c237b2011c45300ce07fc10480231b210826219843b1b1d07fe22981ff00cd081e2198439038507fe85b8d93086a42c20bdc17b000107e61268f1e83ef3c8c1268f5883eb3c841268f5683db1944af0843305b246ac7e741e9977630ac59f918300f90566229815900cd077e7228e571c06383c733876d077e077a0f0c5ed07a9076e1df82f306950756c688a7c83a7000414484530386019c21c8d8504823fe20e4d15908724522034c0690001071e2d79752836345946e88439229d06ae83e9153049244520acc001035605641238d84835706ac88a41a9835244520d5ce61048e41f20d4d00104b23982030c00100c206a421a8ffb048241e20d4c3470001018660d800080a7083c106800100a620d40308435049241e20d0c3710001067e137965082fb1aec1c686ea82f70e241de83d282b3396c69c8e6102ab114c43c413b872a5a5208dc4ed00cd044e0379322820f157c079d2330a2903ae05f94bb288604bc46583c3103e03aa078c1370fbe1f9461240a786f24604400409d9fa61d5410840978fb2076c2a1854d0c8e604a048d63714e1022e7dc86690cd617442e485110b3502267dc94450cd219ac2e885c90a2212fa041c75b0add01ee0b880950166475c1d6817d23d204fc1b180fe80234e9c7dc95f115c60d04119807b0002020c008808b011204dc07c97ab25f601243d097150e8217f460382810445022609d80888117004403d8fb92be202545718341046606141a283af1f2a5ae404e82d103910046041807b09ca00047dc95f115c60d041198185031215d41a2801105d204ec16283632dde5bc40448f950bc6183c327806700f210d40d586832e6502262b783fa810757c40c4835700f63ee4af88ae3068208cc1a28fd30e6a4024b40407b9f7257c4571834104660d1403d80831fa61cd480483432c59020e0c4835680f73ee4af897cb01f202545718341046606140c48345027601ec17582e9058a057c161803503420874247885f00ce28a421996f080f73ee4af897cb01f204ec30f8ae3068206242ba834500f643d48c68fa300ce02248dd917d24d25e1cb788a2905a210ccb5c885f268616ac492407baf9603e404a8341046606142ba856f09de0ebc7ca96b90fe602741688991004d01de16182e080d705dc1b640699b0a09244ed914480c3372c21a914a80a710ec2198dbb0492360a01cc3f122b500b60308302805725fc0334029925e2db2011d0af087242da00cd51322cd000601c81070056008c0008029041e16fc0fb8019005a133c0e980a50536014c115826110d2207403b80ec80a700ac02980690aea04e401680010052083c2df820b0b5e55c2029c02b05be014a034c02d0032000401580230052083c2df81f707320d3a029c02300560b4c034818900a501a60168015003200040158029041e07dc1058da51b5a367c6bc8da91b5e366c1f585f10b72197436681c50eda4f0a029c02b00a611b40008029041e07dc07940538056014c16f82d300d1014e0118001005200ac10785bf0032011c2ba81cb2caa29c4016801503ee082c0c685af1b62014c1f7814b069e04e2034c0010056008c01680472f56082ca3082e4805b008c00080290056083c01685be803300a400080230056083c2df86f70032181c24b945e80330004014802b041e09e413d826f03ee082c00a86ed003236946c08d9f1af236a432f808d00b25834428885d113a08bc65882d505a636bc6a8876d242e1a148fa4019800200ac0118029041e16fc0fb86f704de005413c90450066082ca2a805302aa0064392830f05de431a00cc001004600ac014820f0b7e09bca2a8069006605543378279039648f400c82d506ca1e92019c09708d50066014802300560004107826f03ee0054a2a820b00a600cc0148001004600ac107820b03ee0054137827b0dda515402a8279208a0064156818905c900660148001004600ac107820b03ee005402980191136228c47b8811239a01ac811986f05a63bba029c05321c5006600c8033a21605ec8914019802a00cc815911121a24734179876d05a621541f7887f003101a60ec802a80a7437c770902480673b844ea902305a641ba015c001005609d40198001005609bc37980530ea609ec38d80db0ebe51542d78fc880a717ec0c040338002008c01580290b7e1bdcc778029000200ac13780150ea6178499e8ee11fce0914831402b800200ac029826d0065014e0008269005500ce0118029006616fc015806900a663bc03bc053000200a42df826b208a005408381cf0b5e15d40b185a900ee04e403c806709e61154246854d0b3205dc3ec87e280ef00a434280f280a700a4029809107cd01a66bc8d471ada00a46d2803b0bf258bc6d640358916057c0c64033805600a40008203006636946b68dad1af200ec2fc826d010500ce0008203043200ac0118029054e09ac1368035006601a47f7910f1d7e45c48739033220600bc02a82f32c9a0772034c219040609b401a8033002a09ac11580a5053619740348fe7191a32441308e8f1fbe3ec47f283eb006217c443280550c32589c1798f1b10a2215442b82ff0312209443f880f1dd6052cc37842d086e0cac3a280f10a7901a6101826d006a) (ReplayFast.packedGroup 6 0x17415882b900fa05b4237856109d2118436393e1098a02dc593841e859f1e54ae24037806e07020bcc17906050b062ac84fe81af035c00041658b42059204dc09b0bb507de0fb8f7c83eb07d47bd40c78aae031a15dd2df06050ade1ec8eb8818305cc06041cd8cf607320d9c11f03650ace333902c851f09bc23c4017802e0a3a0adc30b02b50aa67398e54833b11b40ce4295852a000214ec5d319dd0a462e686e4825b1674096428ba75628aa0ddc0b103750a263da8786811f023c39742838852105213fc4290821019e22b806684eb113c033427388a2019a133c40900cd0986273806684af100c0334251880e019a11ac65500cd0216042806684231914033416f880a019a0a9c64f00cd051632080668227108c03340df8842019a06cc57100cd0266abb858681030174040926d010215d402e82b100fa03241088381075e0ddc082829d21ba085c84e40818aea0174158807d01020324108924b070215d409c8bb927725f9c04c93d722f20364a2e408180fa15d409c805d056202041be8bb913ee27d4005805b174a037c2ee8bb281bf140c2b181232e2a602c35480f712ce1af40b7848f01bd020603e8575027204a402e82b101022ee41918099079103de091873f0581026639487312d6a2eca040c07d00ba05b41b987952e5a4a0418d888280fb14b402e82b1167a15d409c807d042203240828113081501f603e9083027101f64d4807d00ce01743b18081166e15e4594819d0a590206296805d05622cf44d385dc80fb01743b1807d166e14b421481472bd2041203ec0790a5a01749368b050a760ac459e405d8aea04e40a9855b00fa095c02e89a70102019c03c80f7019202642ee8b3c81ef0c74128409980fa0a74040806700ba15d407b8099028a2cc426c856d00fa054c2cf83110fc62c141bb966b046a5c720a2c4e902890266082807c8103017403e8257135203dc2ba813902a6156c8c6856f013203249cd8377020a488c04080850e52009c3a4810112cd026607b918d0ade13cc12b807d0aea04e40a9855b09fa0c74128941b00de10644e6405d84ae03dc03e85750272054c2ad805d019209842b5918d0ade0cd43c8838502520ddc082809900de224429a929b0e52053c080861a84c3054c2ba813900fa095c02e80c90f22167c2ad80f7070a04a40338261066a1d6c13393f906ee041404c94f7111a223c29a91d5118218ec394890b0ad223b47ec8bac84cf15d4133426180ce03dc03e857504c2099e2748145020909862ba813900f2054c03e825731020e148e88c2109b20a74420425780fa15d409c8153167e095c0948a750ab64fe414e8105177601bc15e80c9063a0e042e2425794e6177461540f780fa03dc0f4c06f020b0ddc00040f780fa07a42ba813901ee04a403e8105063a03241918791070a4fe49738a4f174a3dbc60a40f781ee01f211ac7290469041603e829d02090946b58812b27d1041603e810503d3067460b410580fa15d409c83ed01ef067459440bd866a03dc3e6407d80fa1e4429681530aea04e405e8257231a15bc08280c9276a02dc05f91970ddd041623684290f22167c3b9855b24460944394874f0e9a07a446789310a26145c3d585f1020a19fc47241e98f0659dc0f44257817a01f429681530572195c38a87910b3e15d409c878304ae01bc92486ef017e46f40b681b9057a5ada12bc6570e2a15d409c81290f06156c28582570e521cec9c2939902021bbc05f84d5237a059c0b681910372029415e80e7019220541c6847a84af195c2b5812926160324a7693b5253602fc0a786ef02020b249cc40f7a70e03da05ec0670aea054c2cf81390a5a04a405e87d7020e040438a87af00fa156c15c82530192094429b92772c5622aa129d29925a6059c2c488b52332064205ec07d0f2214b42ba813902a6156c05e80c9276a032c05b80bf083246d437740bd8aea04e4296807d02a604a4033807909fa156c05e846f0f22167c3b9876f05da094429b874f0e9a094c0dc87e3071659dca3388a9105a19849638443064e20848f9887a84a71e0c15e42518f064c440f4c2bd037102f648480bd277a06e20a9c15300fa15d409c852d061207a40dc89090a4611ba0f4c1530612148c12e82b882a7054c0f48c290aea04e4a028bb30f220d4c48e93bc83d315d409c812904ae148cb8a96b50ade0fd4394940104a6133c940883b107a491c9a68251231a019c03c855f03d210fc29b931084a309444b68c1484af095c12ec52302465afc2b790f484af09742ba82570272148cb8a96b52d7e54542b783f50e520294a0089111a7a133c61091d1182a4e2c22e85a12f1509760bb85230ac615bc615940101521ef404742578ac615d409c83850a4615bc61583230152023c8c695d300ce510c6114153966e148c2ba8b3f167a04e419188bf160a05dc3a3856f2802158c09197152d6a602cb5f983f07ea513439480a516522444c3f85a11662054c4904253977634f45dc42518152023c9bf8ba4839307246e4424f8b2a165c050836a849b151cbf7424b8cae019a122c4f900cd090e2798066833f15442a7819e8383070400a423f8f2e5664584800b177901ee03d8340847b379c00a90a3047e419a116c02704ca29c4903422188ca00a205dc41d0176094c11d8e1e8423032409c831d064211ba104c2a111ad))) (q (ReplayFast.packedGroup 6 0x16c5a7831d027204dc5d794430349069e02e83050131016e09c805b0337121402e405b80b604e20a0c6390272066c02d814100b9066e31c81390c52069c27880a90b9e03e402e85a701320c840d983670486066a0d9c0f900ba569404c419b823e066c08786b4834f0264190874b0b06009406681012a661ad20d2c7df02cf091416541478246064209cc1670272017404c814700e203e4056823e82cf04e402e8639028301c407c84f10152173a09cc6cb0ade04e40a082ab0c7202640da84f10152173c0b584af0365050609c86cb0ade05040b381b50132051c584823f100e05ae12182ca82cf050409c86cb0ade02643a383230546249c18681b506ce16c4121811b15fe2e8c580414182722ef40da8b070aba026209cc6cb0ade3e141bb80990d9615bc31c82ab0272173c7c78117095e1b6a09cc6cb08da07ba02dc13900b6059c04c8141174e201c0db814d09b62e820a6c41f023657520a0c1670d96067209cc1670d96016c0a080c880b7059c0a087630132051c02d898f160e053434182a302d6060c4b381910b2e05cc0d2863100f2138c3738139122d06961b38243093a069c1288026830702640a3814d037105ae4c6898f013202c41bb81050bba2f345818367034a46e47e1405b82ce05ac02d82a3013204a408b8079030506e6080939502462c0a0dbc16701320c8c19c416b813204a40b382a302d601e44038183938e27f45d7416b86ce090c0b581010312060c0db81bb024606e20ddc49d0b1e4f6c0dd876304e626e42a941bba7b6044c49741b782d6040412b804d02de069c0dc81b70a8e037c64a8265125d06e604c89f11bea27ec18d9394836f1b2c0db8465093e4bb42a585070b2246420dbc76309ed069e0b787630286044cc8d85530a0e46420b5c167034a1b2c1bb81050d060054c798871057d059e0a080990b0618e427885610152173c0cd896702ce06dc1b3824302d6069441d86b50fce18ec2cf82c10a2602cc1fa939b034e009a0dbc0992bfa06ca0b3c09902520a840b38079138e06ce4fe86da82cf059c34181910b16026431c85610b060d9c12181a50d6a1f9c09283f52736229c0d3c11310e209ca0d2c2570a41066e0808123013204a431c85610d6a1f9c2cf970d270a233c03c91d502d6162c341944882d7026409497c703361b6c05b841f236905063da82ed02820edc0b1408188c2020209cc5c311620cca092c59f2895010e021827e823f1cc427e874b22f24f5c4c4891f00de4e3c1fa852f083209ca028d593024a24b4ada826700a102662ba8098823303e402e4099813201742c38071021203e453e8aaf154a0ac4b3940998b0e1b2c04c819d1549026609c811f01322abc365811909d205ac556856f0c625004b538aa882d702642c382a3155e05ac9ac8a8e82d7047c4aa8587273605ac45389cb020905ae2918139023e13a42308587093a4dcc30282830086041209cc11f0b0e0264557841f04c24e5c34e81193192608208fcaa7023e0264365813906ce090c2b785b082730264557858704864e4c0da81d4823f026455786a30b0e135c08c89c48133047c365868302722a3c3b1939b0b0e0ddc00a810514fa2554158809902d60694281873f0ac624b48dc8a7125d90696556858706ee005455498f30e6244c43d685af12762264160416b955a161c1bb810512aa058424c88a72e2a272c55498f3154e1cc405f8ec08273161c0d28a7c823f25542c382b102c603345568379076e2aa439893e306ee0f1a08cc9550b0e0de41c2816314f903de20c9377083d039e153805c81b3037c13a40c9833a2bfa03dc24b01b2107c033405d8e1601ec02e80c902e206d4012895d31aa2eac08080a50a8a0d9c26781a700f202dc073881925364f1cab140c980ba06d4012895d0202011407b92bf0242032408f81190add047e03d805d03a2073c53789f702a232b441683b924c25aac53a40f780ba0ac4012810101ee4afc064811f024305ac1d693aa823f01ec18e811f0ab65514416929b24c2224409092f517750486b58807a823f01ec6148bb30f2a493207bc1b700b90336090816281370d9cc6a407b80ba05c43c1807b0a9614240da80250dba069a03dc07b01ee06e434b87d50da901ee02e817100f6033402e8783013606ec067c1b52521026e02e8783019e0444012407b80ba03dc3c1895d02e201ec05880b301364a4207bc78302d60172066c11f2601020620f84c680fb06cc7ea405d81020ae402e82b108de0334064807d01ee04e40dc878b0e161d2cb21883d11ba4a6c258836725a239f4184413981ee1e0c02e82b108de01f406680c902621e7c1d78f950aea5dcca6c813904661fcc16285e30e7e0c24398859f246a0404ad988a729561bbc19e8367048605bc089827304ea180410e91c681ef0174158846f019a15d43fc40cd85b20c6c040805d056211bc03e80cd0dde0ae42ba81392bfa49b412181b9248a20ec31d939b0f060ac42378763076a47f445382c101ee0c2215cc05d05620ae2066c05d0562020415c846109d20174158808105b20c6c9cd926d03721e54066846109d21e0c23788a71bf2127433d860505de259c08081232cfa0c22177c029125e075c206969e85b3017404082d924da06e216cc07d00ba0ac4040846f0aea04e42b0816d05b21bbc05f918500de0b961ba800085b3) (q (ReplayFast.packedGroup 6 0x43158219040623d4384805d0222001c65190271f6a329c81e8241005e405c9e2826d04d621244258e99031240e443f880f00aa3bc41df814b30de0c94216843705ee0bd446d8968800f080c47a87090222133c000812f040a086400084cf11ea1c241018111025e303c02b81c507d600c4003827904ee19f438d961110a2215442b884710ba21fc04693c51f8902360008241011a2aac3fe8349034203bc0c496d91dda0bb40a58324800f00c41f58219025e303c02b81c500ba080c31580a50a620bcc1df81dd10a2215442b812710ba21fc444834d000e00541c78365055a03a434e827b0dc21c6c486808d032e066493087fd045e03d4332814b27ea0ca2074c299016e2464074412f843208ac137826b031204bc09c8031024d04e602b962703ba43dc179913e825f44dc7fe90ef1e1e0bcc1df814b0861049e3158851108e017405293c504c6218c487895682231d4c6ba8dbb1afa09b413785f90076352cb178dce8147087c09381110145049e3f5821f2a260cba088c6ff1acd0396256870f00b9028e04c80a301ca07fa081c5450a9e09d2071c113124a019a04cc09901c61efa04cc0e31e823dec04c85df048e08346f8820f0206126425a869682073e5c6af81551f21038e07180fd00ba0a9c04c40e381c6294207ec6cb01c626bca898f9881c702641368e83013209a41378f9b18f63cc406c866d23b60a9c13583490d2e4a241148f8702663e5c7ce8f670e3214e206ccf990ef6083c7cb86cd01cd026604c8f5681ab08d402e40998192026406a80e3212a4e9c33686970d32192406c40e38132035407e821f01c6011c0ec841281fb026406a94db0c0e0cbc023841301fa08ec08140fd9e7e10cc21a8f43042a355206acf7b03ea095411d8f9929b63d0204cc0991ef607d412a823b1f3216047a040998132035407e80e381c60954081c3d1042a0002071cfa91f26085421a8d6281ab026407c860700ba47b41ce86d71f0208ec7a34099a12a1fac9d3866d0932026406a40d98c0a03560fb83d1086607e2064c3670b65028e6968d5701c6357a04cc1272511016e1c9871100b900ce6568365002900860a280d8802b016c019990d00ba016c019833700420264158856d002a173c3c3868301461b6c4fe84e90496107c13a893507ea095c39486b50ab60492051c05b05620aac341858305423cf41d28379017e058c278401580b615b4158805d054200cc19b875b06ee04143418015147e1a5c2e588c704e2028c1e5837923fa079c18b854b027a3174976822d114e43240eb810310d5028e3418337111e224c92389130f5a1ca449a862b2cfe092a019c0c900b60264314837700660174341801505620a7c5748801014500ce06481830043032402d846d00260084314819d015a1f6c5a8402183ce016c19b846d013264344c286970a460084037807904960dfc173822505be2504bb785af06050086236805b321a261434b805d0542138405780990042477401997272f963652019d90d0d2e017415881e7066e1d6c135826d1c7a09bc01991810a96153c18091cb099a07cc06a949d038633f412540d58ada086c1c197cb10d616bc1f2402180b6643402e84e108da1a5c4c2856d03ce0cdc3ad8099004200cc3af8753038e0e0a019c56d066e1d6c10683df041e070c2d7893505be5dba010d39b0542138402d856d05621d6c23680132e4e004466890b9052a058401e82150526042c49a8033234a166c39a87a48027008400981cb039e130c05a8f8c8193032403880d50b06032402d87db01aa13c4176880101aa032402d80990fca03e409b81670b9e1b6c05f812e81ab032402d8099063a02b415887e500e204dc0b38b0928862ec2064c05b0a46016c06a82b10192017404c82a307522c245db8025020202642ad811111b22024aa241118b3e02642ad805b05620c7401281012a8a06b428b882d25361e9c930889124be0f344ff851c81ab032402e805b0132160c2788163056225740da802506f20aac9c9810128e2133c4a189470c76244c29181110d6a078c2ad859f0a2a173c1fb87b302361f4a064c05d01320654176805b0562200418282ab25a612dc45a890d0db6032408d841f05124a649da857d0b1202dc8da84cb0b9e1a7406a958681930264182819505da016c1588801055612dc36d92d3105a0eec095855f09c64a9406591ef02021064c7282890d6a4a649da8589016e05948da85ce80b702640a080c900b604e4182805c8273026402d80c90346002c09c80f9026e069419e8ba080b703240d1805b02a202a40c1c0f9168d054602d89b5019202640a081a300ba002c5a3880702a2043c2ee8b4a819302640a081a3064604e406481830e9601c407c8137034a2bfc5808c8700f22c0c9eb872903e1060e064805b00e22ba2064c05b01922ba401281518132050402d81a3064604049ca81231695032602e81a30282026415195a506ce05440c180990282068c02e82a32b4a0d9c0a881390192069c27084db15fe2c04230841f28d1069e0d1814101320a8cad2836702a226342ee8b0326a6043c9468521117224dc6e28afe8193017404c814103465694151836702a2090c0644151864625740da8025014a16cc08084cf02a220cc94d881b112203a4c5a83cc834704e44fd81a703462c1a0d3c14100b62d3c0d381410132) (ReplayFast.packedGroup 6 0x1d6c400888082bf04dc055826f039e0a9c119815f0ade16bcad1849502c204743be83c482c308cc05582a704de09ac0af856f039e15d42d785a902c21e84804859102ee062c1218269027e0d0c112416182ee0634ad1920324a6152416b931682bf05dc11884ef307a16bc2a492532b4504de0558497026e16bcad141378b5e10ba055c26904de09b415380ab002a057c24b91ed0bca0dd40b040ab82be0594134826f04da0a9c2498497091247b42f28167015604dc8978ec31fe658bc81b41378452096409b821715360b8a0b3ce711c22378472f83e31c15059664c8cff04b60964693849718b5058672a912f1d863fcc4d5903682bf1e1400384d082bb29dc24a82a10476095402e907b09ea10e482b8705047905563cf82c682a347b4aee4145a5124a0c1814143854a0cfa0a0c51f2a2602ea09fc925243504f6ad98014827305dc8e440838286154c3b18082826f3a546bb80d31c1504be45682a901a63b6a017c211005d038e07184a70dbe1b5c89040a1814205dc1ae91c8824f11042948444823b1d54680856e82230a9ca89410f8afe0052085c24500b9041601f810a806725740828189027e07440194105839e058a07ac231002903a60e58a3f1f19038e25388af2229037e136827b06b6007436995dc81bb138c13940b98c620e1a053cecf1d961b34766408d8b5e039203bc3af002901cebc3801480d30ebc1454061826e017202cc03f2435015e9b287aa80a7091418140378b6602642718366806b0d9c03881a5015a16c459a80a901e100c607c872d015a0694606400780a608341538021000e00d4006803100ba15bc2d7882b00aa00da029c00d0062001c02382a7105615ba023c055000100d60068031000e086c38380010ade20ac02a4021801a00c40c487010d2e1264b5798f30042083c0394021801a00c438081890d2e1264b5798f30bfe00d40108302806b0034018870103121a5c24c96af31e6001c2b7882b002a057402e85ff09c6008400081a1038601e41c84021841a085c175400d806206140c480070b5e16b43f281b5056201741a1852305920034175806d041a083c02392ed0f12153401a8066801b0b2402e877f0efa0084976869700da0032010c2c90a460c54010806d041a011c16a8053006b138c141803480a7011c07180670606153c4a080b1074500862918343062a1d7c2f08ac5006e303c27184db0da6038c33e91a504f209ec96185310e36037c0df8021077e05f42a99157069604f4453403580d206aa018c03130f2001c0c48185036a00d415398ef062a3f242b683431a1e3044158820f05aa0b9c53283bb014e1d5a01ac031183e00c405c9879000e63bc7e440318aea06140c4800700a600d4018805d1f921a5cc77816b09c60c1a018c0f905d63f2410b82191d6614943818030806b0a9c106820b041e01b40ec92ed062600d4082869080a706d40c28189000e0164036820d04160b543058061006a01dc87a80572a06014c18f925280ef15d40828354806b5e240008a37049200d478840618b7a03e4976405980b23f2434b8eb30b79016607c90f531e63f22029c0532ee9015e0c4849501f2123cbba805d058e138c38f810f2a0501561ba801480a7083c1068053060500d60a58dd08063074c0308302805f037c033400d80ba15242a38ac518ba1264349827509c60f72003c00d0b5e001a006c03506860864017802d054e01740c4826b04de015c1a0800d2d72480c174856f0f4216c4a00874106ce182427181c8801b09bc153826b006a0d0c02b834100aa061410c802f005a02540c4826d04d20b440af8595058601642b79525001a00c40de40598fb215eca68860f009246ba02bc53f0a9216442d887d90add0156017802d012a06241368269054e073c34b822900aa02cc174877702bd01562488696800f00d410c802f000200b413482a7053663bc2f7800704b616ea01ac269005a00bc112809503120a9c13782eb05c217f401a8c2f0efe15bc27793cd0af64fccbdc4035812a062401682e1051e0c04175872104d200bc112826b04da0a9c13781cf030a003401880b500925abc8e39009049661e433b8cfd049a0b1a018c095039e02cc45387770fe60d02006c095039e00343ba80b50eee00d42d8402f805a0a9c02e818904d609b4134826f039e5f2c10d8217030a058c018828f02d6138c17582e104520c0401797d924a500bebcc85b123c600ba018c26f04da5f2cbcc826b039e058c10b821b007a00b4153805d012a062413485af0b5a00c42b781f300aa138c43880270a1201dc1a0405580ba00bc16491ec805f00bc01b4031830a025427793cd0fb203742a68a09091e00dc13a84e3005f1dc489d82b703b60aca016c26904d6082c04a804700da09bc153826d03120834107802d0b2a057c2779887030a02d4a8981cf005e16ac2d7983f03b20254c4387a100da073c534819f266a540a017c7a10b2a126c306825d14d2540c14180df023900b604a8047030a073c0d780b50002017498282c70916123c181802d09c6000c0bc82bb00f20efc2ba86e3017e1292003c5ef04de001c134826d005e00c46ba8dbb1a9600ec02c808c806300c47fe914b229a07847634031806216bc80840318062015c9e2808d108a015476a408d8bf24f14b17884522c6015647b960a805f16bc8214007899e)))) (q (q (ReplayFast.packedGroup 6 0x7843368605028a4f6cb12803f009a01fe03281fe809b0fcc0144021809a008410d82e4809b01fc08c804d0bf6025c0c581810966022203fc119009a025c0dd807f002e14fc2a385d70c420a746df80dc80ff013408c85fb03e606ec0c08021002e060c132817302e201fc062939709c6109c453814080ff034402f82e4809b008404f81188043046401084e300fe036404b801701c20a1c339808102ae004430082fd009a06e2070c097002e0044300824b03ae012c46a40d980fe073c27180f904d608440a985e3023a01340ee40ab8542005caf8817b073e03841438e390d9e38ea03fc07f01d202ac2fd81a70362036431081f081b3138c03f824b041e076c08a40ab9f1a083c53b407f89c601fc05583b3068a3ee43008211021e01340f840ab841e02aa03fc4e300fe022e003811680ff17ec0dd81b1023a062c248849909c6005c02a810f0392022c6b281e5042a151c1394021802e0a840108ccd00fe194409d81cb0c02069c0d881f080ff01fc04bc5fb03c101fe1508017004200e634190b88043008400b820f01f209bc0c58039136e001c06c40218436083c00b875f2bba17ec01081b10dd207cc03f8077012d07fe1b3827480371b2c00d40198d9600620fec6cb2af50456365811482a31b2c0a841458d9605120a0c6cb028104e63658624802b04e400a40a18142005202ec6cb19f900263658008806b00d402e41a5834a0172074c6cb01d107ee127801480d301a400a41f98d964a0a029c05300b900c6018805c813b027400a41f7857a00520abc6cb02ad07d6365879281e303c402e41f38d9623c2090c121002907c61d5801483df2a6c00a40978d96025a03ac34900e907ae188801483cb0d6400a41e38d9608a20f0c6cb23d90776901801483b720ac00a41d785220052056c0ad00b90756b84801483a70abc00a407180e201720e8c6cb07390016365800483933e7c00a41c786924c7a0e2c34903c906f6233801483031b2c0c041bb8d9628fa0dcd6b9002906de3f9801483674c5c00a41b18d9649620d7c349102506b61a487fe83570d243f641a78d96172a0d1c6cb0fa9067e3659306833b1b2c9764199ab4600520cbc6cb0fa10646365976483171b2c94441878692121a0c2c6cb2a25060e365991682ff643402e417da35e00520bcc01526ce01720bbd6bf002905ae977801482cf0174aa5801482cb01749d7801482c31b2c8d8415f8d96599a0aec17f0029056e936801482ab4d1400a4149a766017209bc34923b504be4278014823b29a400a40f984660052072c79f0029033e3f2805c81671f7c02e408d86d60052041c369002901ae1b6801480ab05dc00a404d858a0052025c6cb0add011e1d380148037006c08e8924801f017c90d800f01a100660688dcd0036047200bc04b002e0064af88a77048601342cb817502ee4c0c913931f008e18341418215011a5a92026c04b002e00640c785af0291006607c804b002e0fcc00c85af031e568c0238175085e1ac4a3d839d2c6d006600c95e2802f01340238575048602cc058804b092e0d1490d805f019e013402585750166090c90d801700ca125c05884e901f201740358495026e0eec1eb821500aa2494041876501ca16d4bac91b080d715d4023921b00d60f5c00b82150f9e1f1c072406b8aea486c1eb821500aa24942d5858d263e56da02ac3b3263e0f82026c0b30096125c0bb804d00aa03e412184e90aea486c0fd806b00ba15d409b812e80d7017c025854900d61894b1b835f052d04be150812f027d04de02e82a10b5216ac7b0412f8d063342035c54924a5015602584970021013624b804b0002013407c805d05420cec1fd404d809a062402a8497009601ac2e385c9011a04bc05980b10096125c1a2848b050e0a043bb815509d203e4364412f8002125c24a804b052a08f40ae88870872090a035c18900aa05dc0258497068a122c24a812f00d61acc0f586c300ba089c15083430ade408486290cb216a3b846cc412f8096125c046405582ee012c24b8345091618040fe821300aa0174150812f26f20a441e0856f20ae3c048108cd72136366454d8903212104be1a2861d00d7458433983b3234901360bb804b092e0d14245818d05be0134300821305a60154274806b24ca18740ab867314c901ae02e82a1068a4de414883c10ade3d8202ac6f10c7e4de48b0404d892a012c07c824300ba0a84aa3404b809a0834023804d0096001c0bb818d05be01b492987a30f3e090c1538497092a0834107820b00ba1a0c0d8856f0b5207641b7404b854e0134025951304da083400080472b4656cc2d782df025d012e026820d0002015402682a702ee0644025813703b20b4c0a3806b28560a0c12141378396181c92c82d314c904562b795d0809b045424b804d2ba2045424b804d030d045602680b99f1a02ae0039752813f1a0c36a404d82be04dc055826b04de0a9c02691dd039e017412185af02c60ac42d4809f279a1f642a4875d0ec2472c11b85c92bca045422580b91cd104562a4859b02e61254bd3811502b5027e2c885992f721132026c15f23ba04dc055826904d6073c153856f0b5e058c0b081650942112c0c781931002027c026891b066e0c5a0b2c1cf04d60a9c0b1856f23ba09bc02e809501660794c4385d906864da4aed8f7510021dfc39197a682c3) (q (ReplayFast.packedGroup 6 0x1e457894f9003a2cba002c01f0042006405680610252005c158817f000a2dea00bc01f015a006401080a901e2018461281792e5a0c7400b40218002006400f80ad0aea01c40308c0d15962c9405982b118165fcc0bc40198002007c056810b0aea01c400c802115062cb403c80b305622cac01180c30a7653e40978aee8047007c00e810a8043006400f810b0aea01c401080231516593c00e8a868047008400c801f015a01c401180270646066c5a040278046009c1bb801e804f133c3554023821601e400f8021003202b40388023004e2bdc00e964f15e500762b197150246602cbf4801c804f042c00f864d063a4a6c44892f502c9008e5a08af9064604ac9eb88370e520fd41fb96891675008600c801f015a042c2ba807105622a3403c817f15f20c74095883707ee148c59d40198216106c00f80ad0aea02fc00c847f015203ac465884330ba521c01082b102fe2a7a010c57515ce059c54e40198002007c056810b0aea00843cb80230032066c54a40238002007c05680210f2e042ca2195fd063a066c5b840218002007c056810b0aea0ac4067856d15a6510c93e831d16e5007e000810b0aea01c4030801f0e4e1cb434f841b0abe510cafe936106361c7431582b1019e1cbc3e680cb0e2d007e08584cf0aea01c4030801f0d761b8c054807902521c3415880cf0dd6008437a859d07ee041c08080bd04a61ae2010c061003e01c435d80a90a461c3200fc10b0aea01c400f94bb094a157c03c8027003600844598022804f0004085801f297601c40738575094a01e4067852309f604b41fb8d99176a42d2010c0710216007ca5d8809004212f43c880e70aea129403c855f290a1a7465780b70a66006c280852727060de49e88945269a008e6bd9320804301c42ba84a500f20ac40cd85330a02149a00fc8c3116e175200ec0010ac604f4290980b29f6068200dc0010e4e13ec2ce83f7018e05a428940198002106c19e8381026218b4568401783362de2002c381063a5ff2001c0010176147ca6d825e800300140738001002e001c00c81bb000621c4042807c802f00140738019037600040018871010a083400b801b2bba054413586050e6600740ae817d010603ec09e401d802e006400280e70006083400d81510c0a57749ed81868037005c000800500060834073802101be020400c81a7037606c44388085042e006c00e86d306b6060442981fd0c0a01a4081972100e9006e00b8001000a000c0738019037621c404281e10c0a12e40144019800a000c10680e70042005c00c89b71cd23e34137863c80330014000808a80070004002808b000a039c000801700420c0c0b7801903c209b400189b701ae007a00cc0030002005c010830302de0fd400280e7003202e424c8181003a1b4c1ad4003800200140458017000200841818251000a01b40e5816f01ce0d9c03381130006088424f4003839629c40ce4001800a039c010801709c6006c1068003000209b41378111014e034c01183e480030014073801b041a00042718021002e009c09a81590c0e013c141837502ed008e01680fc8037001407384e30042005c00d81a9000e3e5a00dc00501ce138c00b801b0046577200dc005002e006c103820101ce18bc271826d04de00e47f4902d1d720f8c88c4039800a005c00d82070402085c1fa80e70c62138c011800504d609b407380170946078c0ef82591d223f847d98ff52c1a0bcc1df85f68037001407384e30032006c002826f01ce008400b9109007245d200dc00501ce138c00c80170036009c4db80398cda07e2013c00501ce138c00b8023800e026200dc005003209a4135826d01ce005c7fc8d0b1d8a44cc81d825b04b258348a28e5b10a219b40f181c50266479c8a390d905f6588a00cc0172bba1d7c24c8ff920ee09048844005800a0462004c041007a147a002c0170542001400484e3007100263418019002e0084002805b007e02540e38009009201541438081050a0a04247834503820a8485c8cd1203e42b40f7859b09b6423c09c82fb06320ddc35c4019807e02c401f80170042001402d800907660a840e690cb00460d147dc802720a205bc02a81db241a46940b0804b02720d9c09086110c4e0d0cb7381b30036006480f909705aa229c146908f01de4764178885123ce0ad2013c16f00aa4834362811c8047001404f4009802e0084002805b054255f4c8380231f72073486580090a82153404f8021011a01ac3e482d5059a1e240254023800a005c150802100465024abe805b068a00fc04a81c7050a00ec0db80268077005c010807f0045001601f82a10042005c24c8023009a01940ff80170542008401f849900460134031805f000a061427182091fa242bc753901d00760434b06404d807e005c15080210932008c01e8005012a06ec0138509009a486c09980c0809b00fc24c8021002e040c2848005026e015409981b901fe06240cb4005807e005c15080210932008c01e81bb0362001483681ed04721944af087b10012044c20f81fd0f8634dc13e92128013008400b81fe800b00fc00b82a100421264011803d092206ec00281d100120244231403f8542008400b804d028200fca22809303a21b4c0a180e2807f005c01f804d87e6005c12f849f2be2128c53b84e308ca013c0558871005100fe0a084e30042) (ReplayFast.packedGroup 6 0xde402681b500ea00e42ba801b025651c44a289472536244c963811b011600d2004c04d00721e442ba801b0012004c34e803f006a005401492d3276a20b405b84b110dd00562ba801b009a00e4027944f0f22002400a802703ed013e02680390f22002400a884312964aa403180288027004c02680390aea006c1c587910012005401392a903ee00a2009c013128e244c02740158aea006c0098039005a00643a3806b06ce16c408d8035007e01a403292c92e81002602680390aea06543c8801500be00240394063804e014c00181f680bf013401c8791002a017cb3b81ea80bf017c291803080bf24c4013859f00c607da00ac5750036004c0ca802906424e4496993b5005a205441680a70a4600c42ad80150202052c09e80a5008203b200ac129029e4a9400a404d80260ac401680b30aea006c0268071005e017c02a815b00521d2c97e8101027a06340298041007a001cb994071856200b40138025019a62f408080312ab600a202fc02d016615d400d941d00520cc41ba9710809b013402f857500360ac40168321005262f4017815b02da1d8c0a683b5014e232441d924701425ad4038800280bf15d400d82b1005a0c8401498bd005e04a40ad816d0636158400e807930f600d448a97210d8e16542cc9769082e20fc05b881b00f901362ba801b056200b42b0805f064200a4c5e802f0252013400e807930f659c401a404d8aea006c158802d00be0c8401498bd005e04bc3b183670b62046c01a873912620284c05804d0005028604a806280bf0ac401680b30aea006c02f83670b62005c05040b38e521cc4b5a803081430ac401685750036056c0148047023602cc00896b500621cc469480a0816733a4050c0a103b5027e01d80530082507c86580071f5501b62ab803b00420fdca5c8125014a1e540cc4059924a04fc02c884c80230b6c00880b3042e0b74172813c80230b7416d80530022001c10b82e502d5016e301805b0a0601b2043c11b010d012602480b4802f014c00140158236005a001c09f0005000600080148143000405040b9ab0e000a02ec0030002017205ac001016900de01b80028167000c00081f48163000432c8002815b221400140ab8902000a053c0010fb902664f68002812f4a8c001409580021fd2049c78d000502463db8002811f2014001408d80021fa2045d56d000502260008354810b00043f080028107000c00081a28103254c001407f800600040cf407d90ee000a03dc45f000501d60cb800280e3000c000819080db0674001406b924e000a034d40d0005019e4f7800280cb25940014063a30e000a030c97b0005017ea07800280b700042c2405380025ebc0014051a482000a027c7b300050136001800102bd012ea4a8002808f56940014043aa9e000a020c2a1000500fe3518002807b1a0c001403b8d02000a01cc0010e5d00d6000872c80630004061402f80021c9a016c0010e3900a60008716804f0004389402389a6000a010c4dd0005007e2708002803b18c4001401b80021a7a00cc04b0005005e037807900f5004e00780010006005c27080132f5e138c2678367013e16c4025801903ee1c5a00cc003000213842ba869f002e138c1b384cf0b62012cbd785230186156c06481b50e4e04a404f872f09b61cb40098cb325a602dc06d882d037a053c36286bf02020b2404e40178006000427097af09c6136c267800f0e5a15d406483670562027c34f81b50e3a0154072872702aa169c38b8321023e030c0288a5d028e11a405a400f8002000cbd7837a8013000434f872712121c72002c69d2559000e00080710aea00140a4801700060d540849599034a02cc26c801c8007003c00281490032005c00d80a9003e02b400185731709000e00c801b003e005c07584d5059e02fc0018008803f00140a48019002e006c26a82cf0152003c05f8483196611c400181c300f2002200dc001001e00140a48019002e02fc3cb80ad19661c7438b877900e5002602a836701ce001401781e701aa074c111860d00a5000e00080e7000a006c75c8ea70006002411d80b501ea3a7a00dc07100c2017c06880f503a9003e00b8019017e00142ba807100c2069405984d900f237240078ed28033000400b8005029201c400c8727165602b404781a50166136403c9401223a030c1b994f902ce2bba00cc005029201c400c85330ac2006c2d880b3003e12f200dc017000a052403883670ac6006a00fc019003e005c26a87910b42117434580af00ad007e002814900e25aec0b4401983d202b400c8071000a05245a089b1003e177459d401f815a0064038800502922d0419196bb27ae2be400f896d127624dc2e188dd10c1007e000805500c2011c0fd8a5d0f1e2a6200cc01709aa0014059801c802f0004002807100c2005c00c86bb164a02b401a8b3509be01e405994011b922cbc02196d480330004002814900c200643868c0b015a00d40788c2509be007688e837302f10066000801700c202a4018872d00f202b48c18165011d005e0008005029215d40388061150a59d456540058aea01c4030801f015a00640108005150a2b6c05482b115b1001600c801f015a042c2ba807100c201e40028b3501660ac45998017025e1d8c29d8373165e33fc6d88563125a04fa00bc01f00c200640028071015a2cd41588b330216))) (q (q (ReplayFast.packedGroup 5 0x16c03f800b02d2346c08f4011801215d401184a50a660c840008027003e046c1b380851a2a43cc08f80112d6a13ea013c023000a14cc2ba84a502b6011c2934005801215d40118533094a00142b1836700ce002a011c575000200944ae81b5317a040405280130246002401186a1007602aa011c0090046019c3574023801201e402886a706421d2c0474005801214cc2ba84a50ac21dac00080850b421e54002800b02d2019c3d581250236107c49c83f504ea244c3158060800b00242d0969b30165ad439b83f50e521b0400f87ab127624dc45e804b004e11f2000c009002a00a4046802b006200b40178033010a001427d85032aae0002002c0090b42117401185a309fa1cc400287952cfa1eac02b810112620294c2740058012000403d854b0a92151c0024033801202a4018c0290a661c340498008805f00241b38563005200bc03384fa805f02a4004402d801202a435d402b805a0024014802b2aae1aea015c009005215d40158088805b00540148077011900ae05482cf0e1900a60128033077206d403a801900ba026a013c45b010d00562ba8009004e005401481b528b61292014c0090aea005401586af004e00b40128101256606ac4a1863b2d6600a2016c0090aea005401586af004e1e640d680890ada02c4014806d01321ca4455894303561ee419a89350a6e18ac040402b824606340c9817500925aba014c015002600a43714027802a009c2ba873d005607dc33a402b8012048400a8575094a007c94c92d30b121432013c015024215d4044401580a6005401385af0106001e004801f00825ccc00480070121009e04f800880371d6432181be802b005400b8120802b1ed400a87690032006a00ac7b5002a009c1b385b5003200a43c086bb00560294016967725a607ac35c402d80121e442d0803b116a24c405c87ab0b121ca494c837f0d7100ae00487910b4200ec00f8193031e066408093112cee1d0c295882d121a24c4082932f0f56222c051831b0536025a014c0090b4202b2013c0150f6a017403a4015802a14cc004801300f2157c010856d010a148c27d83f700da026439488ab1286587c07b81270a6e18ac9d19411261606bc34e819902d6262c02280b4802b0054009401b80a6020c7d54015801204a400a8101254a20b4419967710360664052804111490056004818d28b60152005c0090d42002c27d401382360322004c00f009a002401781b5004a0404013816306f205c401c85a50aea006c95f802902561d44a38801312862514190863b25365b1401692a50062025412584fd0ab6145429e814f07ea1064037802a80270024017802702c6) (ReplayFast.packedGroup 3 0x59c42d780790ec624542c885a900b235743508599007601fc6b14007801200dc01d800680070024002819500061ca400580210aea022403c8041102d002e0008013023600f400340038012000401d80030026046c003c053000d000e0048005032a15d4044847102620084b5a800b07ee0044001962b105d000e00080150906001436384b106360bac0ec80530006075a008c00907ee00140ca85750112157c2d0810101e500160048001002a15d4002808d0906192c01281b50202004c00e807900861adc00c95c6800b008c002801102b6149a008c0090002009c00f811b06ce008c002853300aa15d425283210022)) (q (ReplayFast.packedGroup 2 0xec02980af024212f404986eb000604f404881010156046a001c0090002005401d80530a461adc09084bd015e024c375801b0082159c02a800302d60b24006811d013a33442cd80f90ce219e2001c0090202062405580128003002400080a9000900060048005032a15d40448001000e046c00a84830006) (ReplayFast.packedGroup 0 0x1e005c00082b10012000429180150d6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41944 : (runProg 6 (evenMask 217) (s41944,get4 s41944 0) p41944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h84 h87 h90 h94 h112 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7474,(R u1 Z3 1)⟩,⟨(R u84 Z1021 84),Z4552,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z5811,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6939,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3586,(R Z7622 u64 64),(R u84 Z177 84)⟩,⟨(R u87 Z1187 87),Z4928,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1966,(R Z6278 u16 16),Z1966,Z1966⟩,⟨(R u62 Z2748 62),(R Z7060 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z459,Z3800,(R Z7772 u94 94),Z459⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6599 u64 64) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2881,(R Z7237 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z664 109),Z4117,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z5702,Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R Z6809 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3091,(R (R Z7367 u16 16) u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3401,(R Z7511 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1037 84),Z4576,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1818 107),Z5847,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6966,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R Z7654 u94 94),(R u65 Z239 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5002,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z1994 u110 110),(R Z6366 u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2793,Z7103,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z503 78),Z3859,(R Z7788 u94 94),(R u78 Z503 78)⟩,⟨Z1423,Z5282,Z1423,Z1423⟩,⟨(R Z2203 u110 110),Z6682,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2928 113),(R Z7301 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4226,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),Z5725,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6842,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u109 Z3150 109),(R Z7388 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7557,(R u65 Z64 65)⟩,⟨(R u22 Z1100 22),Z4610,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1860,Z6042,Z1860,Z1860⟩,⟨Z2662,(R Z6983 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R Z326 u23 23),Z3680,Z7678,(R Z326 u23 23)⟩,⟨(R u90 Z1284 90),Z5022,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2038,(R Z6446 u64 64),Z2038,Z2038⟩,⟨Z2830,(R Z7143 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z557 107),Z3881,(R Z7814 u64 64),(R u107 Z557 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5311,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2228 107),Z6733,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2993 u126 126),(R Z7326 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u112 Z822 112),Z4478,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1627,Z5754,Z1627,Z1627⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3238,Z7417,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R Z7597 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1116 22),Z4664,(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R u109 Z1918 109),Z6154,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2693 49),Z7022,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3722,(R Z7735 u94 94),(R u8 Z366 8)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5046,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2065 8),Z6542,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2863,(R Z7175 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z615,Z4086,(R Z7842 u64 64),Z615⟩,⟨Z1509,Z5672,Z1509,Z1509⟩,⟨(R u43 Z2252 43),(R Z6774 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),(R (R Z7342 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4518,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1672 u94 94),Z5778,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2519 113),(R Z6900 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3299,Z7447,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z7479,(R u1 Z9 1)⟩,⟨(R u84 Z1025 84),Z4556,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1772,Z5819,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6943,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3610,(R Z7629 u64 64),(R Z189 u72 72)⟩,⟨(R u87 Z1191 87),Z4933,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z7065 u16 16),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R Z483 u26 26),Z3823,(R Z7776 u94 94),(R Z483 u26 26)⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6618,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R Z7260 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z708 78),Z4206,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1585,Z5709,Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z6814,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,(R Z7372 u16 16),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R Z7531 u94 94),Z35⟩,⟨(R u84 Z1041 84),Z4588,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1837,Z5859,Z1837,Z1837⟩,⟨Z2626,(R Z6970 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3652,(R Z7658 u94 94),(R u8 Z251 8)⟩,⟨(R u87 Z1236 87),Z5006,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2002,Z6394,Z2002,Z2002⟩,⟨Z2815,Z7113,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z519 43),Z3863,(R Z7792 u94 94),(R u43 Z519 43)⟩,⟨(R Z1436 u26 26),Z5288,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2212 43),(R Z6710 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R (R Z7306 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z773 u111 111),Z4238,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1610,Z5731,Z1610,Z1610⟩,⟨(R u112 Z2478 112),(R Z6851 u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u62 Z3176 62),(R Z7393 u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R Z7569 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z1104 22),Z4624,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1875,Z6058,Z1875,Z1875⟩,⟨(R u84 Z2667 84),(R Z7002 u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u87 Z343 87),Z3686,Z7683,(R u87 Z343 87)⟩,⟨Z1293,Z5028,Z1293,Z1293⟩,⟨(R Z2046 u111 111),Z6462,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2834,(R Z7157 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z568,Z3885,(R Z7822 u64 64),Z568⟩,⟨Z1466,Z5656,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6742,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3007 43),(R Z7330 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5760,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6873 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3246,(R Z7422 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R Z7601 u94 94),(R u65 Z126 65)⟩,⟨(R u87 Z1175 87),Z4684,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1931 109),Z6202,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z7027,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3739,(R (R Z7740 u64 64) u94 94),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5247,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u112 Z2077 112),(R Z6566 u64 64),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2867,Z7189,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z631 45),Z4093,(R Z7847 u64 64),(R u45 Z631 45)⟩,⟨(R Z1515 u94 94),Z5677,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2272 107),Z6780,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,(R Z7349 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4524,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1677 u94 94),Z5789,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2524 49),(R Z6917 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u112 Z3309 112),(R Z7455 u94 94),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7485 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1029 84),Z4562,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1779,Z5825,Z1779,Z1779⟩,⟨Z2575,(R Z6958 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R Z7642 u64 64),(R u65 Z221 65)⟩,⟨(R u87 Z1196 87),Z4992,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1979,(R Z6315 u94 94),Z1979,Z1979⟩,⟨(R Z2781 u126 126),Z7076,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3828,(R Z7780 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,Z5271,Z1408,Z1408⟩,⟨Z2175,Z6654,Z2175,Z2175⟩,⟨Z2889,(R Z7289 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4212,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R Z1594 u23 23),Z5714,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2323 109),Z6823,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7377 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R Z7535 u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z4595,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1847,Z5982,Z1847,Z1847⟩,⟨Z2645,Z6974,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z282 78),Z3658,Z7668,(R u78 Z282 78)⟩,⟨Z1267,Z5012,Z1267,Z1267⟩,⟨Z2018,(R Z6414 u94 94),Z2018,Z2018⟩,⟨Z2819,Z7133,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z531 43),Z3873,(R (R Z7796 u64 64) u94 94),(R u43 Z531 43)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5294,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2217 43),Z6718,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 Z2958 62),(R Z7314 u16 16),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u78 Z804 78),Z4249,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1614,Z5737,Z1614,Z1614⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R Z6855 u64 64) u94 94),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7402 u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z7574,Z87⟩,⟨(R u22 Z1108 22),Z4636,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1885,Z6074,Z1885,Z1885⟩,⟨Z2671,(R Z7006 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R Z348 u72 72),Z3708,(R Z7698 u94 94),(R Z348 u72 72)⟩,⟨(R u90 Z1337 90),Z5033,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2050,Z6478,Z2050,Z2050⟩,⟨Z2844,Z7161,Z2844,Z2844⟩⟩,⟨⟨(R Z588 u16 16),Z4076,(R Z7832 u64 64),(R Z588 u16 16)⟩,⟨Z1477,Z5662,Z1477,Z1477⟩,⟨(R u107 Z2240 107),(R Z6755 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),(R (R Z7334 u16 16) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4500,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1657,Z5765,Z1657,Z1657⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u111 111),Z7428,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3559,Z7607,(R u8 Z146 8)⟩,⟨(R u87 Z1179 87),Z4712,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1949,(R Z6234 u16 16),Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R Z7035 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,Z7754,(R u1 Z408 1)⟩,⟨Z1362,Z5251,Z1362,Z1362⟩,⟨(R u112 Z2083 112),(R Z6582 u94 94),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2872,Z7211,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4098,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1521 22),Z5684,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2276 107),Z6787,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),(R Z7356 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4530,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5795,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6926 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R Z7459 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,Z7501,(R u65 Z25 65)⟩,⟨(R u84 Z1033 84),Z4568,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1784,Z5836,Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R Z6962 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,Z7648,(R u65 Z231 65)⟩,⟨(R u87 Z1200 87),Z4996,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1988,(R Z6346 u64 64),Z1988,Z1988⟩,⟨(R (R Z2785 u86 86) u126 126),Z7091,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z3832,(R Z7784 u94 94),(R u78 Z498 78)⟩,⟨Z1412,Z5277,Z1412,Z1412⟩,⟨Z2179,Z6666,Z2179,Z2179⟩,⟨(R u49 Z2902 49),(R Z7297 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z741,Z4218,Z741,Z741⟩,⟨Z1602,Z5719,Z1602,Z1602⟩,⟨(R u109 Z2327 109),(R Z6828 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3121 45),(R Z7384 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,Z7542,(R u1 Z44 1)⟩,⟨(R u22 Z1096 22),Z4605,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1853,Z5998,Z1853,Z1853⟩,⟨(R Z2653 u20 20),Z6978,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z302 8),Z3674,Z7674,(R u8 Z302 8)⟩,⟨(R Z1278 u26 26),Z5017,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2025,Z6430,Z2025,Z2025⟩,⟨(R u87 Z2823 87),(R Z7139 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z548 107),Z3877,Z7803,(R u107 Z548 107)⟩,⟨Z1449,Z5300,Z1449,Z1449⟩,⟨(R u43 Z2223 43),Z6725,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2986,(R Z7322 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u112 Z813 112),Z4472,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u87 Z1618 87),Z5747,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u112 (R Z2486 u111 111) 112),Z6863,(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,⟨(R Z3234 u64 64),Z7411,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R Z7579 u94 94),(R u1 Z100 1)⟩,⟨(R u22 Z1112 22),Z4640,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1889,Z6094,Z1889,Z1889⟩,⟨Z2675,Z7012,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z359 8),Z3715,Z7712,(R u8 Z359 8)⟩,⟨(R u90 Z1347 90),Z5039,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2056 8),(R Z6498 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2852,Z7165,Z2852,Z2852⟩⟩,⟨⟨Z608,Z4080,(R Z7836 u64 64),Z608⟩,⟨Z1504,Z5666,Z1504,Z1504⟩,⟨(R u43 Z2245 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),(R Z7338 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4514,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1668,Z5771,Z1668,Z1668⟩,⟨(R u113 Z2515 113),Z6889,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3263 u111 111),Z7432,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3578,Z7613,(R u8 Z159 8)⟩,⟨(R u87 Z1183 87),Z4728,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1959,(R Z6266 u16 16),Z1959,Z1959⟩,⟨Z2731,(R Z7055 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7765 u64 64),(R u65 Z437 65)⟩,⟨Z1368,Z5257,Z1368,Z1368⟩,⟨(R u112 Z2092 112),(R Z6590 u94 94),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2877,(R Z7226 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z657 109),Z4107,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5690,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z6797 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3077 u64 64),(R (R Z7363 u16 16) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4540,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1746,Z5801,Z1746,Z1746⟩,⟨(R u49 Z2532 49),Z6934,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,Z7468,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z7475,(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),Z4553,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1768,Z5813,Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z6940,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3591,Z7623,(R u84 Z181 84)⟩,⟨(R u87 Z1188 87),Z4929,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1967,(R Z6279 u16 16),Z1967,Z1967⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7062 u16 16),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z463,Z3818,(R Z7773 u94 94),Z463⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6602,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,Z7253,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z698 78),Z4118,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1579,Z5704,Z1579,Z1579⟩,⟨(R u45 Z2307 45),Z6811,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3099,(R (R Z7368 u16 16) u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R Z7513 u94 94),(R u65 Z30 65)⟩,⟨(R u84 Z1038 84),Z4578,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1819 107),Z5849,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6967,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z3641,(R Z7655 u94 94),Z244⟩,⟨(R u8 Z1221 8),Z5003,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1995 u110 110),Z6385,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2795,(R Z7109 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3860,(R Z7789 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1432,Z5284,Z1432,Z1432⟩,⟨(R Z2204 u110 110),Z6690,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2934 113),(R Z7302 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,Z4228,Z750,Z750⟩,⟨(R u87 Z1607 87),Z5726,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7389 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R Z7563 u64 64),(R u65 Z65 65)⟩,⟨(R u22 Z1101 22),Z4612,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1862,Z6046,Z1862,Z1862⟩,⟨(R u84 Z2663 84),(R Z6992 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u87 Z340 87),Z3682,Z7679,(R u87 Z340 87)⟩,⟨(R u90 Z1286 90),Z5023,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2041,Z6450,Z2041,Z2041⟩,⟨(R u87 Z2831 87),(R (R Z7144 u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z558 107),Z3882,(R Z7816 u64 64),(R u107 Z558 107)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5653,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2229 107),Z6735,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R Z7327 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4480,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,Z5755,Z1630,Z1630⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3239,Z7418,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R Z7598 u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1118 22),Z4672,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u109 Z1924 109),Z6182,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z7023,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3733,(R Z7736 u94 94),(R u8 Z369 8)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5051,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2068 8),Z6546,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2864 u64 64),(R Z7176 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z616,Z4087,Z7843,Z616⟩,⟨Z1510,Z5673,Z1510,Z1510⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6775 u16 16),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u107 Z3044 107),(R (R Z7344 u16 16) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z960 u20 20),Z4519,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1673 u94 94),Z5783,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2521 113),Z6905,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u112 Z3300 112),Z7449,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1026 84),Z4558,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1774,Z5820,Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R Z6945 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R Z7632 u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1192 87),Z4934,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1973,Z6302,Z1973,Z1973⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7069,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3825,(R Z7777 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1390,Z5268,Z1390,Z1390⟩,⟨Z2155,Z6630,Z2155,Z2155⟩,⟨Z2886,(R Z7261 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4208,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1588,Z5710,Z1588,Z1588⟩,⟨(R u45 Z2311 45),(R Z6817 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3103,(R Z7373 u16 16),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R Z7532 u94 94),(R u1 Z36 1)⟩,⟨Z1042,Z4592,Z1042,Z1042⟩,⟨Z1840,Z5870,Z1840,Z1840⟩,⟨Z2628,Z6971,Z2628,Z2628⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),Z3653,(R (R Z7659 u64 64) u94 94),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u84 Z1245 84),Z5008,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2006,Z6402,Z2006,Z2006⟩,⟨Z2816,Z7114,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),Z3864,(R (R Z7793 u64 64) u94 94),(R u43 Z522 43)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5289,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2213 43),Z6713,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2949,(R Z7307 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z774 u111 111),Z4240,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1611,Z5732,Z1611,Z1611⟩,⟨(R u112 Z2479 112),(R Z6852 u94 94),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7394 u16 16) u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7571,(R u65 Z69 65)⟩,⟨(R u22 Z1105 22),Z4626,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1876,Z6062,Z1876,Z1876⟩,⟨Z2668,(R Z7003 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z344,Z3688,(R Z7684 u64 64),Z344⟩,⟨Z1306,Z5029,Z1306,Z1306⟩,⟨(R Z2047 u111 111),Z6466,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2840,Z7158,Z2840,Z2840⟩⟩,⟨⟨Z579,Z3886,Z7823,Z579⟩,⟨Z1467,Z5657,Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6744,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3009 43),(R (R Z7331 u16 16) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4497,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5761,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3248,(R Z7425 u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R Z7602 u94 94),(R u65 Z127 65)⟩,⟨(R u87 Z1176 87),Z4690,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,Z6210,Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z7031,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3741,Z7742,(R (R u8 Z378 8) u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5248,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2078,(R Z6570 u94 94),Z2078,Z2078⟩,⟨Z2868,(R Z7193 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z633 45),Z4094,(R Z7848 u64 64),(R u45 Z633 45)⟩,⟨(R Z1516 u94 94),Z5679,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6781,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3061,(R Z7350 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4526,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5790,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6919 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u112 Z3310 112),(R Z7456 u94 94),(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,Z7489,(R u65 Z22 65)⟩,⟨(R u84 Z1030 84),Z4563,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1780,Z5827,Z1780,Z1780⟩,⟨(R u49 Z2576 49),Z6959,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R Z7643 u94 94),(R u65 Z225 65)⟩,⟨(R u87 Z1197 87),Z4993,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1981,Z6318,Z1981,Z1981⟩,⟨(R (R Z2782 u86 86) u126 126),Z7078,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z3829,(R (R Z7781 u64 64) u94 94),(R u78 Z492 78)⟩,⟨Z1409,Z5273,Z1409,Z1409⟩,⟨Z2176,Z6658,Z2176,Z2176⟩,⟨Z2890,(R Z7293 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4214,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1599,Z5716,Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6824,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7379 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,(R Z7536 u94 94),(R u1 Z41 1)⟩,⟨(R u87 Z1083 87),Z4596,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1849,Z5990,Z1849,Z1849⟩,⟨(R Z2650 u20 20),Z6975,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z291 78),Z3660,Z7669,(R u78 Z291 78)⟩,⟨Z1273,Z5013,Z1273,Z1273⟩,⟨Z2020,Z6418,Z2020,Z2020⟩,⟨(R u87 Z2820 87),Z7135,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z542 107),Z3874,Z7797,(R u107 Z542 107)⟩,⟨(R u90 Z1442 90),Z5295,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2218 43),Z6719,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2963 62),(R Z7316 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u78 Z806 78),Z4252,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1615 87),Z5739,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z6856,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7405,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7575,Z88⟩,⟨(R u22 Z1109 22),Z4637,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1886,Z6078,Z1886,Z1886⟩,⟨(R u84 Z2672 84),(R Z7007 u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3710,(R Z7700 u94 94),(R u8 Z354 8)⟩,⟨(R u90 Z1341 90),Z5035,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2052,Z6482,Z2052,Z2052⟩,⟨Z2846,(R Z7162 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z589,Z4077,Z7833,Z589⟩,⟨Z1489,Z5663,Z1489,Z1489⟩,⟨(R (R u107 Z2241 107) u111 111),Z6758,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u43 Z3019 43),(R Z7335 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨Z1658,Z5767,Z1658,Z1658⟩,⟨(R u113 Z2512 113),(R Z6883 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u111 111),Z7429,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3560,Z7608,(R u8 Z148 8)⟩,⟨(R u87 Z1180 87),Z4717,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1950,(R Z6242 u16 16),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z7036 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,Z7755,(R u1 Z414 1)⟩,⟨Z1365,Z5252,Z1365,Z1365⟩,⟨(R u112 Z2086 112),(R Z6585 u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2873,Z7215,Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4100,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1523 62),Z5686,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2277 107),Z6788,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3074 u64 64),(R Z7358 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z4532,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5796,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6928 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,(R (R Z7460 u64 64) u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R Z7503 u94 94),(R u65 Z26 65)⟩,⟨(R u84 Z1034 84),Z4573,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z1789 43),Z5839,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),Z6963,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R Z7651 u64 64),(R u65 Z232 65)⟩,⟨Z1201,Z4998,Z1201,Z1201⟩,⟨(R Z1990 u110 110),Z6350,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R (R Z2786 u86 86) u126 126),Z7095,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u90 Z499 90),Z3833,(R Z7785 u94 94),(R u90 Z499 90)⟩,⟨Z1413,Z5278,Z1413,Z1413⟩,⟨Z2195,Z6667,Z2195,Z2195⟩,⟨Z2916,(R (R Z7298 u16 16) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R Z746 u16 16),Z4220,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1603 87),Z5721,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6830 u94 94),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u109 Z3143 109),(R Z7385 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,Z7546,(R u1 Z45 1)⟩,⟨(R u22 Z1097 22),Z4606,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1856,Z6006,Z1856,Z1856⟩,⟨(R Z2654 u20 20),Z6979,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u8 Z304 8),Z3675,Z7675,(R u8 Z304 8)⟩,⟨(R Z1279 u26 26),Z5018,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2026,Z6434,Z2026,Z2026⟩,⟨Z2827,(R Z7140 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z551 107),Z3878,Z7804,(R u107 Z551 107)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5302,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2224 43),Z6727,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2987 90),(R (R Z7323 u16 16) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z815 78),Z4474,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1621,Z5749,Z1621,Z1621⟩,⟨(R u49 Z2490 49),Z6865,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3235 u64 64),Z7413,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R Z7588 u94 94),(R u1 Z101 1)⟩,⟨(R u22 Z1113 22),Z4648,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1890,(R Z6098 u64 64),Z1890,Z1890⟩,⟨Z2681,Z7016,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z360 8),Z3716,Z7723,(R u8 Z360 8)⟩,⟨(R u90 Z1348 90),Z5041,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2059 8),Z6518,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,(R Z7169 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z612,Z4082,Z7837,Z612⟩,⟨Z1505,Z5668,Z1505,Z1505⟩,⟨(R u43 Z2246 43),(R Z6771 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3035 107),(R Z7339 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z936,Z4515,Z936,Z936⟩,⟨Z1669,Z5773,Z1669,Z1669⟩,⟨(R u113 Z2516 113),(R Z6892 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3295,(R Z7433 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3581,Z7614,(R Z165 u20 20)⟩,⟨(R u87 Z1184 87),Z4925,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1962,(R Z6270 u16 16),Z1962,Z1962⟩,⟨Z2734,(R Z7056 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R Z7769 u94 94),(R u65 Z440 65)⟩,⟨Z1371,Z5258,Z1371,Z1371⟩,⟨(R Z2098 u72 72),(R Z6594 u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2878,(R Z7229 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z659 109),Z4108,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z5692,Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z6800,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3078 u64 64),(R (R Z7364 u16 16) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4542,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1748,Z5803,Z1748,Z1748⟩,⟨(R u113 Z2549 113),Z6936,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3324,Z7469,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,Z7476,(R u1 Z6 1)⟩,⟨(R u84 Z1023 84),Z4554,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1769,Z5815,Z1769,Z1769⟩,⟨(R u113 Z2554 113),Z6941,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3608,(R Z7626 u64 64),(R u84 Z183 84)⟩,⟨(R u87 Z1189 87),Z4930,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1968,(R Z6282 u16 16),Z1968,Z1968⟩,⟨(R u22 Z2750 22),(R Z7063 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z474,Z3820,(R Z7774 u94 94),Z474⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6610,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,(R Z7258 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z699 78),Z4119,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1582,Z5706,Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z6812,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3100,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R Z7522 u94 94),(R u65 Z32 65)⟩,⟨(R u84 Z1039 84),Z4580,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1827 107),Z5851,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),Z6968,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3649,(R Z7656 u94 94),Z247⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5004,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1996,Z6386,Z1996,Z1996⟩,⟨(R Z2809 u23 23),Z7111,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u90 Z505 90),Z3861,(R (R Z7790 u64 64) u94 94),(R u90 Z505 90)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5285,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R Z2206 u110 110),Z6694,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2937 113),(R Z7303 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z764,Z4232,Z764,Z764⟩,⟨Z1608,Z5728,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6849 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3153 u126 126),(R (R Z7391 u16 16) u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7567,(R u65 Z66 65)⟩,⟨(R u22 Z1102 22),Z4617,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1863,Z6050,Z1863,Z1863⟩,⟨(R u84 Z2664 84),Z6995,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z341,Z3683,(R Z7681 u64 64),Z341⟩,⟨(R u90 Z1287 90),Z5025,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2043 u111 111),Z6454,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u87 Z2832 87),Z7152,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z559,Z3883,Z7819,Z559⟩,⟨(R u90 Z1455 90),Z5654,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2230 107),Z6736,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3002 43),(R Z7328 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1636,Z5757,Z1636,Z1636⟩,⟨(R u49 Z2505 49),Z6871,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3241,Z7419,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3530,(R Z7599 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1119 22),Z4680,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u109 Z1925 109),Z6186,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2699 49),Z7024,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3735,(R Z7737 u94 94),(R u8 Z372 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5053,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2070 u48 48),Z6550,(R Z2070 u48 48),(R Z2070 u48 48)⟩,⟨(R Z2865 u64 64),(R (R Z7179 u16 16) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z617,Z4088,(R Z7845 u64 64),Z617⟩,⟨(R Z1513 u94 94),Z5674,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6776 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7345 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z962 u23 23),Z4520,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1674 u94 94),Z5785,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2522,(R Z6908 u94 94),Z2522,Z2522⟩,⟨(R u112 Z3307 112),(R Z7453 u94 94),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7483,(R u65 Z19 65)⟩,⟨(R u84 Z1027 84),Z4560,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1775,Z5822,Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z6950 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R Z7634 u94 94),(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),Z4936,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1975,(R Z6313 u94 94),Z1975,Z1975⟩,⟨Z2763,Z7070,Z2763,Z2763⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3826,(R Z7778 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1397,Z5269,Z1397,Z1397⟩,⟨Z2169,Z6638,Z2169,Z2169⟩,⟨Z2887,(R (R Z7264 u64 64) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4209,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1591,Z5711,Z1591,Z1591⟩,⟨(R u45 Z2312 45),(R Z6820 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3104,(R Z7374 u16 16),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7533 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z1050 22),Z4593,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1841,(R Z5966 u16 16),Z1841,Z1841⟩,⟨Z2639,Z6972,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z260 8),Z3654,Z7663,(R u8 Z260 8)⟩,⟨Z1254,Z5009,Z1254,Z1254⟩,⟨Z2012,Z6406,Z2012,Z2012⟩,⟨(R u87 Z2817 87),Z7116,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z525 43),Z3866,(R Z7794 u94 94),(R u43 Z525 43)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5291,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2214 43),(R Z6715 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2952 62),(R Z7308 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z775 u111 111),Z4242,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u87 Z1612 87),Z5734,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u112 Z2480 112),(R Z6853 u94 94),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7395 u16 16),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7572,(R u65 Z70 65)⟩,⟨(R u22 Z1106 22),Z4628,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1879,(R Z6066 u94 94),Z1879,Z1879⟩,⟨(R u84 Z2669 84),(R Z7004 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u87 Z345 87),Z3690,(R Z7686 u64 64),(R u87 Z345 87)⟩,⟨(R u90 Z1335 90),Z5030,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2048 u111 111),Z6470,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2841,Z7159,Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),Z4054,Z7827,(R Z586 u16 16)⟩,⟨Z1468,Z5659,Z1468,Z1468⟩,⟨(R u107 Z2238 107),(R Z6747 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),(R Z7332 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4498,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5762,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6876,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,Z7426,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R Z7603 u94 94),Z139⟩,⟨(R u87 Z1177 87),Z4692,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,Z6218,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z7032,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3756,Z7748,(R (R u8 Z379 8) u16 16)⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨(R u112 Z2080 112),(R Z6574 u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2869,Z7198,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),Z4095,(R Z7850 u64 64),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z5681,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6784 u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3067,(R (R Z7353 u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z970 84),Z4528,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5792,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6920 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3312 u126 126),(R Z7457 u94 94),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R Z7492 u94 94),(R u65 Z23 65)⟩,⟨(R u84 Z1031 84),Z4564,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1781,Z5832,Z1781,Z1781⟩,⟨(R u49 Z2578 49),Z6960,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,Z7646,(R u65 Z226 65)⟩,⟨(R u87 Z1198 87),Z4994,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1982,Z6326,Z1982,Z1982⟩,⟨(R Z2783 u86 86),(R Z7081 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z496 78),Z3830,(R Z7782 u94 94),(R u78 Z496 78)⟩,⟨Z1410,Z5274,Z1410,Z1410⟩,⟨Z2177,Z6659,Z2177,Z2177⟩,⟨Z2891,(R Z7294 u16 16),Z2891,Z2891⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨(R u87 Z1600 87),Z5717,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),Z6825,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7380 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R Z7537 u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1084 87),Z4598,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1850,(R Z5993 u94 94),Z1850,Z1850⟩,⟨(R Z2651 u20 20),Z6976,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3671,(R Z7672 u64 64),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1275 u26 26),Z5014,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨Z2821,(R Z7137 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z545 107),Z3875,Z7798,(R u107 Z545 107)⟩,⟨(R u90 Z1443 90),Z5297,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2221 43),(R Z6722 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2976 90),(R Z7320 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z4469,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R u87 Z1616 87),Z5740,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),Z6857,(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩,⟨Z3211,Z7407,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,Z7576,(R u1 Z89 1)⟩,⟨(R u22 Z1110 22),Z4638,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1887,Z6082,Z1887,Z1887⟩,⟨(R u84 Z2673 84),(R (R Z7008 u64 64) u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3712,(R Z7701 u94 94),(R u8 Z356 8)⟩,⟨(R u90 Z1342 90),Z5036,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2053 8),Z6486,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2847,Z7163,Z2847,Z2847⟩⟩,⟨⟨(R Z590 u16 16),Z4078,Z7834,(R Z590 u16 16)⟩,⟨Z1490,Z5664,Z1490,Z1490⟩,⟨Z2242,(R Z6766 u16 16),Z2242,Z2242⟩,⟨(R u107 Z3028 107),(R Z7336 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4512,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1660,Z5768,Z1660,Z1660⟩,⟨(R u113 Z2513 113),Z6886,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u111 111),Z7430,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3572,(R Z7611 u64 64),(R u8 Z152 8)⟩,⟨(R u87 Z1181 87),Z4718,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1955,(R Z6246 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z7041,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z429,Z3773,Z7759,Z429⟩,⟨Z1366,Z5254,Z1366,Z1366⟩,⟨Z2087,(R Z6586 u94 94),Z2087,Z2087⟩,⟨Z2875,(R Z7218 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4105,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5687,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u107 Z2278 107),Z6789,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3075 u64 64),(R (R Z7361 u16 16) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),Z4537,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,Z5798,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,Z7462,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,Z7506,(R u65 Z27 65)⟩,⟨(R u84 Z1035 84),Z4574,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1807,Z5840,Z1807,Z1807⟩,⟨(R u113 Z2602 113),Z6964,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R Z7652 u94 94),(R u65 Z233 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z4999,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R Z1991 u110 110),Z6354,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2787,(R Z7098 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z501 90),Z3854,(R (R Z7786 u64 64) u94 94),(R u90 Z501 90)⟩,⟨Z1419,Z5279,Z1419,Z1419⟩,⟨Z2201,Z6674,Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R Z7299 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4222,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z5722,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),(R Z7386 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7548,(R u65 Z62 65)⟩,⟨(R u22 Z1098 22),Z4607,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1858,Z6014,Z1858,Z1858⟩,⟨Z2659,Z6980,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z305 8),Z3677,Z7676,(R u8 Z305 8)⟩,⟨(R u90 Z1281 90),Z5020,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2032,Z6438,Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R Z7141 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z554 107),Z3879,Z7805,(R u107 Z554 107)⟩,⟨(R u90 Z1451 90),Z5307,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2225 43),(R Z6730 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2988 90),(R Z7324 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),Z4476,(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1625,Z5751,Z1625,Z1625⟩,⟨(R u49 Z2492 49),Z6867,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3236 u64 64),(R Z7414 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,Z7593,(R u1 Z104 1)⟩,⟨(R u22 Z1114 22),Z4652,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 Z1892 45),Z6118,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z7018,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3718,(R Z7733 u94 94),(R u8 Z363 8)⟩,⟨(R u90 Z1349 90),Z5043,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2061,(R Z6534 u94 94),Z2061,Z2061⟩,⟨Z2856,(R Z7171 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z613,Z4084,(R Z7839 u64 64),Z613⟩,⟨Z1506,Z5669,Z1506,Z1506⟩,⟨(R u43 Z2250 43),(R Z6772 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R Z7340 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4516,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1670,Z5775,Z1670,Z1670⟩,⟨(R u113 Z2517 113),Z6895,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u112 Z3296 112),(R Z7435 u94 94),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3582,Z7618,(R u84 Z175 84)⟩,⟨(R u87 Z1185 87),Z4926,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1964,(R Z6274 u16 16),Z1964,Z1964⟩,⟨(R u62 Z2742 62),(R Z7058 u16 16),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z449 65),Z3797,(R Z7770 u94 94),(R u65 Z449 65)⟩,⟨Z1381,Z5259,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6597 u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,Z7232,Z2879,Z2879⟩⟩,⟨⟨(R u109 Z660 109),Z4110,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,Z5694,Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6802,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3079,(R (R Z7365 u16 16) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1019 84),Z4544,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1754,Z5804,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6937 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,Z7470,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7478 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),Z4555,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1770,Z5817,Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z6942,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3609,Z7627,(R u84 Z187 84)⟩,⟨(R u87 Z1190 87),Z4931,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,(R (R Z6290 u16 16) u64 64),Z1969,Z1969⟩,⟨(R u62 Z2751 62),(R Z7064 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3821,(R (R Z7775 u64 64) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1387,Z5265,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6614,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2884,(R Z7259 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z702 78),Z4120,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1584,Z5708,Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6813,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3101,(R Z7371 u16 16),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7527,(R u65 Z34 65)⟩,⟨(R u84 Z1040 84),Z4586,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1828 107),Z5857,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6969,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3651,(R Z7657 u94 94),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5005,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z1999,Z6387,Z1999,Z1999⟩,⟨(R Z2810 u23 23),Z7112,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z512,Z3862,(R Z7791 u94 94),Z512⟩,⟨(R (R Z1435 u20 20) u26 26),Z5286,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2211 43),(R Z6698 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2942,(R Z7304 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z772 u111 111),Z4237,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u87 Z1609 87),Z5729,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u62 Z3165 62),(R Z7392 u16 16),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z7568,(R u65 Z67 65)⟩,⟨(R u22 Z1103 22),Z4620,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1874,Z6054,Z1874,Z1874⟩,⟨Z2665,(R Z7001 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u87 Z342 87),Z3684,Z7682,(R u87 Z342 87)⟩,⟨Z1292,Z5026,Z1292,Z1292⟩,⟨(R Z2044 u111 111),(R Z6458 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u87 Z2833 87),Z7154,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z565,Z3884,Z7821,Z565⟩,⟨(R u84 Z1457 84),Z5655,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2232 107),(R Z6739 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3005 43),(R Z7329 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1647 u64 64),Z5758,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2506 113),Z6872,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3244,Z7420,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7600 u94 94),(R u65 Z125 65)⟩,⟨(R u22 Z1121 22),Z4682,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u109 Z1930 109),(R Z6198 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z7025,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3737,(R Z7738 u94 94),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1357 90),Z5055,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2076,Z6554,Z2076,Z2076⟩,⟨(R Z2866 u64 64),(R Z7184 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z618,Z4092,Z7846,Z618⟩,⟨(R Z1514 u94 94),Z5676,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2271 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,(R Z7347 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z4522,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1675 u94 94),Z5787,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2523 49),Z6913,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3308,(R Z7454 u94 94),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7484,(R u65 Z20 65)⟩,⟨(R u84 Z1028 84),Z4561,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1778,Z5824,Z1778,Z1778⟩,⟨Z2574,Z6953,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z207 1),Z3615,Z7639,(R u1 Z207 1)⟩,⟨(R u87 Z1195 87),Z4991,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1976,(R Z6314 u94 94),Z1976,Z1976⟩,⟨Z2772,(R Z7073 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z486 78),Z3827,(R Z7779 u94 94),(R u78 Z486 78)⟩,⟨Z1407,Z5270,Z1407,Z1407⟩,⟨Z2173,(R Z6650 u64 64),Z2173,Z2173⟩,⟨Z2888,Z7274,Z2888,Z2888⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4210,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R Z1593 u23 23),Z5713,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2322 109),Z6822,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R (R Z7376 u16 16) u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R Z7534 u94 94),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z4594,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1843,Z5978,Z1843,Z1843⟩,⟨Z2640,(R Z6973 u94 94),Z2640,Z2640⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3656,Z7667,(R u22 (R u8 Z263 8) 22)⟩,⟨Z1266,Z5011,Z1266,Z1266⟩,⟨Z2017,Z6410,Z2017,Z2017⟩,⟨Z2818,(R Z7128 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z530 43),Z3868,(R (R Z7795 u64 64) u94 94),(R u43 Z530 43)⟩,⟨(R u90 Z1440 90),Z5292,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2216 43),Z6716,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z2957 62),(R (R Z7311 u16 16) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z776 u111 111),Z4244,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u87 Z1613 87),Z5735,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u112 Z2481 112),(R Z6854 u94 94),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7397 u16 16) u64 64),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7573,(R u65 Z71 65)⟩,⟨(R u22 Z1107 22),Z4634,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1884,Z6070,Z1884,Z1884⟩,⟨(R u84 Z2670 84),(R Z7005 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u87 Z346 87),Z3707,(R Z7687 u64 64),(R u87 Z346 87)⟩,⟨(R u90 Z1336 90),Z5032,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2049,Z6474,Z2049,Z2049⟩,⟨Z2843,Z7160,Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),Z4056,(R Z7829 u64 64),(R Z587 u16 16)⟩,⟨Z1471,Z5660,Z1471,Z1471⟩,⟨(R u107 Z2239 107),Z6752,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),(R Z7333 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4499,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5764,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6878,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3255,Z7427,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R (R Z7604 u64 64) u94 94),Z141⟩,⟨(R u87 Z1178 87),Z4710,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1944,(R Z6230 u64 64),Z1944,Z1944⟩,⟨(R u113 Z2718 113),(R Z7033 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z406,Z3763,Z7750,Z406⟩,⟨Z1361,Z5250,Z1361,Z1361⟩,⟨Z2081,(R Z6578 u94 94),Z2081,Z2081⟩,⟨Z2870,(R Z7206 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u45 Z638 45),Z4096,(R Z7851 u64 64),(R u45 Z638 45)⟩,⟨Z1518,Z5683,Z1518,Z1518⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6786,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3072,(R Z7354 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u84 Z971 84),Z4529,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5793,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6923 u16 16) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R Z7458 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,Z7497,(R u65 Z24 65)⟩,⟨(R u84 Z1032 84),Z4566,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1782,Z5834,Z1782,Z1782⟩,⟨(R u49 Z2579 49),Z6961,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,Z7647,(R u65 Z227 65)⟩,⟨(R u87 Z1199 87),Z4995,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1985,Z6334,Z1985,Z1985⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7086 u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3831,(R Z7783 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,Z5276,Z1411,Z1411⟩,⟨Z2178,Z6662,Z2178,Z2178⟩,⟨Z2892,(R Z7295 u16 16),Z2892,Z2892⟩⟩,⟨⟨Z738,Z4217,Z738,Z738⟩,⟨Z1601,Z5718,Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6827,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3117 45),(R Z7383 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R (R Z7538 u64 64) u94 94),(R u1 Z43 1)⟩,⟨(R Z1093 u86 86),Z4600,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1852,(R Z5994 u94 94),Z1852,Z1852⟩,⟨(R Z2652 u20 20),Z6977,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z300,Z3672,Z7673,Z300⟩,⟨(R Z1276 u26 26),Z5015,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2022,Z6426,Z2022,Z2022⟩,⟨(R u87 Z2822 87),(R Z7138 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z547 107),Z3876,Z7799,(R u107 Z547 107)⟩,⟨(R u84 Z1448 84),Z5299,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2222 43),Z6724,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2982 90),(R Z7321 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u112 Z810 112),Z4470,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1617,Z5742,Z1617,Z1617⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),Z6858,(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩,⟨(R Z3232 u64 64),(R Z7410 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R Z7577 u64 64),(R u1 Z91 1)⟩,⟨(R u22 Z1111 22),Z4639,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1888,Z6086,Z1888,Z1888⟩,⟨(R u84 Z2674 84),Z7010,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u8 Z357 8),Z3713,(R (R Z7704 u64 64) u94 94),(R u8 Z357 8)⟩,⟨(R u90 Z1343 90),Z5038,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2055,(R Z6490 u64 64),Z2055,Z2055⟩,⟨Z2850,Z7164,Z2850,Z2850⟩⟩,⟨⟨(R Z591 u16 16),Z4079,Z7835,(R Z591 u16 16)⟩,⟨Z1503,Z5665,Z1503,Z1503⟩,⟨(R u43 Z2244 43),(R Z6767 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3031 107),(R Z7337 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4513,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1661,Z5770,Z1661,Z1661⟩,⟨(R u113 Z2514 113),Z6888,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3262 u111 111),Z7431,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3575,Z7612,(R u8 Z154 8)⟩,⟨(R u87 Z1182 87),Z4720,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1956,(R (R Z6258 u16 16) u94 94),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z7053 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7763,(R u65 Z434 65)⟩,⟨Z1367,Z5255,Z1367,Z1367⟩,⟨(R u112 Z2089 112),(R Z6587 u94 94),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2876,Z7223,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4106,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5689,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u45 Z2297 45),(R Z6792 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3076,(R (R Z7362 u16 16) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u84 Z1016 84),Z4538,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1742,Z5799,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6933,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3322,Z7464,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,Z7508,(R u65 Z28 65)⟩,⟨(R u84 Z1036 84),Z4575,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u107 Z1815 107),Z5842,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z6965,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R Z7653 u94 94),(R u65 Z237 65)⟩,⟨(R u22 Z1216 22),Z5001,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z1993 u110 110),Z6362,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2790,Z7101,Z2790,Z2790⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3858,(R Z7787 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1420,Z5281,Z1420,Z1420⟩,⟨(R Z2202 u110 110),Z6678,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2924 113),(R Z7300 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4224,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,Z5724,Z1605,Z1605⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6839 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 Z3147 109),(R (R Z7387 u16 16) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z7553,(R u65 Z63 65)⟩,⟨(R u22 Z1099 22),Z4608,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1859,Z6030,Z1859,Z1859⟩,⟨(R u84 Z2661 84),(R Z6981 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z309 8),Z3679,(R Z7677 u64 64),(R u8 Z309 8)⟩,⟨(R u90 Z1283 90),Z5021,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2035,Z6442,Z2035,Z2035⟩,⟨(R u87 Z2829 87),(R Z7142 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z556 107),Z3880,Z7812,(R u107 Z556 107)⟩,⟨(R u90 Z1452 90),Z5309,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2226 107),(R Z6732 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2992 90),(R Z7325 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z4477,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨Z1626,Z5753,Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R Z6868 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,Z7415,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R Z7596 u64 64),(R u65 Z115 65)⟩,⟨(R u22 Z1115 22),Z4660,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 Z1898 45),(R Z6134 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),(R Z7021 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3719,(R Z7734 u94 94),(R u8 Z365 8)⟩,⟨(R u90 Z1353 90),Z5044,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2062 8),Z6538,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2859,(R Z7172 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z614,Z4085,(R Z7841 u64 64),Z614⟩,⟨Z1507,Z5671,Z1507,Z1507⟩,⟨(R u43 Z2251 43),(R Z6773 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),(R Z7341 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4517,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1671,Z5776,Z1671,Z1671⟩,⟨(R u113 Z2518 113),Z6897,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u112 Z3298 112),(R Z7444 u94 94),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨Z176,Z3585,Z7619,Z176⟩,⟨(R u87 Z1186 87),Z4927,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1965,(R Z6277 u16 16),Z1965,Z1965⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R Z7059 u16 16) u94 94),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨Z455,Z3799,(R Z7771 u94 94),Z455⟩,⟨Z1382,Z5260,Z1382,Z1382⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6598 u64 64) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2880,Z7234,Z2880,Z2880⟩⟩,⟨⟨(R u109 Z663 109),Z4112,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z5697,Z1576,Z1576⟩,⟨(R u45 Z2304 45),Z6806,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3089,(R (R Z7366 u16 16) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1020 84),Z4550,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,Z5806,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6938,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3326,(R Z7473 u64 64),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41944 ok41944)
