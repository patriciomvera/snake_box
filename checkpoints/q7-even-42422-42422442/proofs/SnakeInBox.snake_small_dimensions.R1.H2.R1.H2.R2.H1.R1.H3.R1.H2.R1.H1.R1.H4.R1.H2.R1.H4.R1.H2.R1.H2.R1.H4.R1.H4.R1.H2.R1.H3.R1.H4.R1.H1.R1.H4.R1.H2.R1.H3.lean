import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s35005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 8707664934791293583398) (lf 57349)) (node (lf 33538124898341) (lf 123156241842228) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613893) (lf 954858784151683116) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1153044112770859068) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198828687) (lf 3408201) (lf 9003074050948594499626) (lf 113811198828687)) (node (lf 11216124826914795126824) (lf 756688303235072024) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644900102929465414) (lf 1008901980485484590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090799) (lf 7231970428395444469768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671579283) (lf 3416479) (lf 8560136028093227171896) (lf 10671579283)) (node (lf 93696104730989123407757334) (lf 1080947481775046680) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 954863182198439990) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014896) (lf 6567806583544469602324) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8486285992611741450374) (lf 878304193193394216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 33539064504365) (lf 1144001175227432990) (lf 33539064504365) (lf 33539064504365)) (node (lf 2089183) (lf 1004393987374891044) (lf 2089183) (lf 2089183)) (node (lf 70926889558077) (lf 7010555471708161441828) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 9002857875967457067046) (lf 4630585349)) (node (lf 61026184060967) (lf 1080971125167358006) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503843527) (lf 900819985864507436) (lf 15503843527) (lf 15503843527)) (node (lf 15638241481) (lf 6936642379230459625480) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3424597) (lf 9445561724836340236336) (lf 12013707411)) (node (lf 63225878454323) (lf 837753097467297816) (lf 63225878454323) (lf 63225878454323)) (node (lf 62127843434569) (lf 9371783754641110941742) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762097385646) (lf 9445795890026731372552) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014031999119) (lf 107212584615960) (lf 9003074058645175894072) (lf 105014031999119)) (node (lf 9076653868811560468630) (lf 837756396002181150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 9371954898024021098554) (lf 6510288921) (lf 6510288921)) (node (lf 13724904574675183108148) (lf 7674647256766074994708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 57727649128485) (lf 107214597963820) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705567) (lf 783718699239850024) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 1153037514090479652) (lf 942187) (lf 942187)) (node (lf 141304358887615) (lf 6936804524210208047140) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 7674638261661448142890) (lf 13356032135)) (node (lf 105015240155307) (lf 1080973874818842696) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485861384) (lf 109956263641132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 6272640657369000624136) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691192343) (lf 3514795) (lf 8707908134668730171440) (lf 3691192343)) (node (lf 31339638579237) (lf 783709906368053272) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898670280) (lf 9372026949020989390894) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084186193) (lf 8707655914397899292686) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1400995) (lf 107212585271320) (lf 8781695117560772362300) (lf 1400995)) (node (lf 12416639129) (lf 9371729702649489375262) (lf 12416639129) (lf 12416639129)) (node (lf 1007643) (lf 1080980466318344268) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 8707718968091217477652) (lf 16577781943) (lf 16577781943))) (node (node (lf 128105521160359) (lf 139648916504620) (lf 128105521160359) (lf 128105521160359)) (node (lf 17114325167) (lf 6863008542915004121128) (lf 17114325167) (lf 17114325167)) (node (lf 1597603) (lf 1044951123436044330) (lf 1597603) (lf 1597603)) (node (lf 17249067233) (lf 8560145024297365651492) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13490266249) (lf 3506491) (lf 9002839863767970807850) (lf 13490266249)) (node (lf 131404458746023) (lf 116561319788628) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443753096) (lf 1144027563506122796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16108069098) (lf 9002776794681489833992) (lf 16108069098) (lf 16108069098))) (node (node (lf 31337759285257) (lf 3285391) (lf 8781496953679609561138) (lf 31337759285257)) (node (lf 64325524299813) (lf 8264979098121896673304) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 8322121780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 6272631656766815633428) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30239724216359) (lf 1008893184392585246) (lf 9445795923012080205892) (lf 30239724216359)) (node (lf 138001528627387) (lf 8264979101420431556638) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321749) (lf 950373879711924232) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913526968) (lf 8707610890496253411364) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1400875) (lf 95668451377198) (lf 1400875) (lf 1400875)) (node (lf 17248542905) (lf 8265069178910537269288) (lf 17248542905) (lf 17248542905)) (node (lf 16443613413) (lf 1004407182454145074) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 6936741474914936373286) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 7674674288259443916838) (lf 155655)) (node (lf 59926672416805) (lf 131954482479156) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 1144009971319816236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1153044112905076798) (lf 1908841) (lf 1908841))) (node (node (lf 1712271) (lf 3391821) (lf 6936777509209513541680) (lf 1712271)) (node (lf 11879702697) (lf 6862945483724127797272) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 6863008546213539004462) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 8781496930589865377800) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12684845205) (lf 3539325) (lf 9445579743632896262200) (lf 12684845205)) (node (lf 135802102669491) (lf 6420223629252828135454) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827015) (lf 1008906380411404342) (lf 1827015) (lf 1827015)) (node (lf 9445818463007429755056) (lf 8707628896098669903892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 26940786663461) (lf 1008898686447255592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1423171021246464044) (lf 837761893560320040) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8657838169) (lf 1004399484933111844) (lf 8657838169) (lf 8657838169)) (node (lf 114852675792889672658419772) (lf 8707655926492527198244) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8781505954281794551846) (lf 1105927)) (node (lf 34637770743847) (lf 1144021519950659638) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259987013) (lf 1008906378532012076) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 3424599) (lf 8560136023695180660784) (lf 1220629)) (node (lf 92487031319406406334308386) (lf 954846689523761176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62128917192781) (lf 954858784151928878) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202605) (lf 6493992582353198022670) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 999903581552427150) (lf 107212584681496) (lf 8781505966376422457404) (lf 999903581552427150)) (node (lf 31339772715033) (lf 954849988058644510) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777877) (lf 1008916274136842312) (lf 1777877) (lf 1777877)) (node (lf 16443547861) (lf 6936804515414115024916) (lf 16443547861) (lf 16443547861))) (node (node (lf 31339370061833) (lf 109964249595948) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216607263) (lf 783718702461075496) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 1004403883113906214) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 8707691955289546227748) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143286557491204) (lf 3408183) (lf 9445525692740786323498) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 116561319460940) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 109959484866604) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7010510420318724866056) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3309923) (lf 9445795912016963928112) (lf 10268893319)) (node (lf 33538661834773) (lf 900803493190074392) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990867) (lf 100063880069172) (lf 1990867) (lf 1990867)) (node (lf 70926084153393) (lf 8781478919489890746382) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 55528894308389) (lf 89620801224734) (lf 9003074060844199149628) (lf 55528894308389)) (node (lf 1531963) (lf 86866519293982) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 123153624596556) (lf 1810635) (lf 1810635)) (node (lf 17249001657) (lf 9002947938064399990804) (lf 17249001657) (lf 17249001657))) (node (node (lf 101716168319113) (lf 819750800632234030) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551866551) (lf 8264979106917989695528) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852597349) (lf 1062972119015325738) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 9445588739837034741796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 43432789794827) (lf 3244349) (lf 8560136020396645777450) (lf 43432789794827)) (node (lf 8781505959783715651750) (lf 1144037463741677664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128656686538946) (lf 1144030862041055276) (lf 128656686538946) (lf 128656686538946)) (node (lf 69826572574799) (lf 7674638242969750470664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715094446217) (lf 3457393) (lf 8707718984583891894322) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 8265042148516679974936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 729159) (lf 116556554731572) (lf 729159) (lf 729159)) (node (lf 141303419363505) (lf 6936714443421567451156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88859811084653856798556166) (lf 107212987924510) (lf 9003074071839315427408) (lf 88859811084653856798556166)) (node (lf 138001394393259) (lf 954849988058906654) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 1004392886386851854) (lf 8389369941) (lf 8389369941)) (node (lf 1153055660596461752) (lf 6789167521225479897124) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 90068884478223274941366282) (lf 100066497314868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 17248526513) (lf 8855446054063609479208) (lf 17248526513) (lf 17248526513)) (node (lf 16443547813) (lf 1044957721445335096) (lf 16443547813) (lf 16443547813)) (node (lf 3293455) (lf 6567833615037838524454) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 9002839861568947552294) (lf 1204359)) (node (lf 11068532865974057410596) (lf 139651063988276) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 125357748953282) (lf 5100699692) (lf 125357748953282) (lf 125357748953282)) (node (lf 13282128667113555558440) (lf 1153051261945249900) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1450121) (lf 3359055) (lf 9445534703238575964208) (lf 1450121)) (node (lf 16174686383) (lf 7822176175558769311768) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 8855256906177794457646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 8560145008904202862600) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832607381) (lf 3441023) (lf 9002866893062316474424) (lf 14832607381)) (node (lf 105015642841255) (lf 7822176178857304195102) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 1144014369366966326) (lf 1630359) (lf 1630359)) (node (lf 16846332147) (lf 6789194534027151147028) (lf 16846332147) (lf 16846332147))) (node (node (lf 31339370061863) (lf 107213659013160) (lf 31339370061863) (lf 31339370061863)) (node (lf 1423205656064065580) (lf 954855485616783400) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1153045214564942040) (lf 1004403882979688484) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 114852675792886373586534460) (lf 6789203550022498926628) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9597689991) (lf 3260721) (lf 8781713119864653971494) (lf 9597689991)) (node (lf 61027123585067) (lf 1008913531397734458) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535120437257) (lf 900822184887795756) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 6789140484234552836104) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 3391835) (lf 9445579739234849751088) (lf 10182981059645083369476)) (node (lf 133603213631667) (lf 1143997876691894296) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 8855364992568851546158) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 6936723447322287325198) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 19328139294) (lf 900827138058944536) (lf 8560172059089269456956) (lf 19328139294)) (node (lf 11511025036863824265240) (lf 1144001175226777630) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777865) (lf 8855392028460266979400) (lf 1777865) (lf 1777865)) (node (lf 2023667) (lf 9002839851673342902292) (lf 2023667) (lf 2023667))) (node (node (lf 97318121824421) (lf 116559171977260) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325111) (lf 900812289283096616) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 950357389318963242) (lf 1990887) (lf 1990887)) (node (lf 70927023841393) (lf 7010609514903689986084) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740205152083657170948) (lf 3178809) (lf 7674647268860702900266) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 139651063988300) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 123151745384492) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 9445480638052814864392) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671546503) (lf 3260777) (lf 7674674294856513683506) (lf 10671546503)) (node (lf 64324987412501) (lf 1008889885857579032) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 102262903357492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991999184944) (lf 8707709957593427836942) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 88255274414891845003001860) (lf 107212987334686) (lf 9445777905315035807806) (lf 88255274414891845003001860)) (node (lf 34638576115755) (lf 1080950779504132126) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 1080987064193646688) (lf 1826971) (lf 1826971)) (node (lf 16443580633) (lf 9445831925420820168724) (lf 16443580633) (lf 16443580633))) (node (node (lf 128105521225897) (lf 900815593925050414) (lf 128105521225897) (lf 128105521225897)) (node (lf 105015642808479) (lf 900812289551695912) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315693605) (lf 1004403883784994864) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 8707908128071660404772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9961593105863866925062) (lf 3350935) (lf 7231979454286396899370) (lf 9961593105863866925062)) (node (lf 8781505959233624260750) (lf 6198817661073102192664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 131949717749804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 9445525674049088651272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7969822186296669536392) (lf 3277173) (lf 8707800049377184710706) (lf 7969822186296669536392)) (node (lf 31339772796967) (lf 954846689524023320) (lf 31339772796967) (lf 31339772796967)) (node (lf 974931) (lf 1144037459110920244) (lf 974931) (lf 974931)) (node (lf 141303419347153) (lf 8560027921910960783380) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96218610196615) (lf 783718705078321192) (lf 9445804952201567518828) (lf 96218610196615)) (node (lf 102816351084699) (lf 8265069173412979130398) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 1071979316391034894) (lf 1810645) (lf 1810645)) (node (lf 8523833403) (lf 8560054952304818077732) (lf 8523833403) (lf 8523833403))) (node (node (lf 102266259726498) (lf 109964249595956) (lf 102266259726498) (lf 102266259726498)) (node (lf 140750240579768) (lf 9372026945722454507560) (lf 140750240579768) (lf 140750240579768)) (node (lf 7449944167) (lf 1062952873400885308) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 7674638259462424887334) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 7674692302657953431590) (lf 1597587)) (node (lf 26941189349391) (lf 927848737836482614) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 131948911951916) (lf 5302198343) (lf 5302198343)) (node (lf 15638257865) (lf 7010402333927667777544) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3293521) (lf 8560118009296671146032) (lf 1204243)) (node (lf 16174686377) (lf 9371702677753190219800) (lf 16174686377) (lf 16174686377)) (node (lf 44535523156041) (lf 7600896323561772761134) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 8707800026287440527368) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080595983) (lf 878288798956634136) (lf 8707800052675719594040) (lf 2080595983)) (node (lf 9076653869361651925158) (lf 9371702681051725103134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 102262903504954) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 9445525680646158417940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57728185999399) (lf 107214061027372) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638576148511) (lf 1144006672784916520) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 1062965521542905892) (lf 876645) (lf 876645)) (node (lf 115457138711704186634616894) (lf 8707664933691781955620) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3195187) (lf 6567833617236861780010) (lf 10134610055)) (node (lf 61026049777679) (lf 1144021520219095098) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 1008908577555300396) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 8560027915313891016712) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 3408225) (lf 8707746005082144538672) (lf 14295441557)) (node (lf 1089971177395601554) (lf 7379481339386699038744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16174948559) (lf 8855446057362144362542) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 6936741461720796839950) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 352291) (lf 1008913529116033048) (lf 8707800054874742849596) (lf 352291)) (node (lf 12416639129) (lf 7600842271570151194654) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 954876376337989708) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 8560136008302017871892) (lf 17114783987) (lf 17114783987))) (node (node (lf 101716705222823) (lf 131952334995500) (lf 101716705222823) (lf 101716705222823)) (node (lf 12819292335) (lf 1008898681950601256) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1004406082405629994) (lf 1925315) (lf 1925315)) (node (lf 17249067249) (lf 8707709969688055742500) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 110511187370119) (lf 3359035) (lf 6936804527508742930474) (lf 110511187370119)) (node (lf 105015105904783) (lf 113262784905294) (lf 105015105904783) (lf 105015105904783)) (node (lf 7969930299079227113608) (lf 954876376337989676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016382146554406048989228) (lf 7010528434717234380808) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1253401) (lf 3309933) (lf 9445561725935851864114) (lf 1253401)) (node (lf 31339638464533) (lf 7379517368183718068248) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 113254932774964) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 8781713106670514438158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125355601207458) (lf 900827138461597726) (lf 9445804926912800079934) (lf 125355601207458)) (node (lf 94905178124558541550600218) (lf 8855256897381701435422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 950352988990685192) (lf 2056395) (lf 2056395)) (node (lf 17248886969) (lf 6936723459416915230756) (lf 17248886969) (lf 17248886969))) (node (node (lf 8560118009301034123428) (lf 927848737299611694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819341497) (lf 900812292772921384) (lf 12819341497) (lf 12819341497)) (node (lf 15906709733) (lf 1062946276331118640) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 9445804912619148918820) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13892706439) (lf 3260741) (lf 8707746001783609655338) (lf 13892706439)) (node (lf 62125695688745) (lf 7379409281792660979736) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124504285802504260) (lf 837765192095268910) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110620845065368920025317422) (lf 7674674271766769500168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3959676955) (lf 3187075) (lf 9445831941913494585394) (lf 3959676955)) (node (lf 34638307680295) (lf 8855392002071987912728) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 8264979114614571089974) (lf 1777875) (lf 1777875)) (node (lf 141303419314353) (lf 6789149498030877360148) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 127005338427527) (lf 107213658423336) (lf 127005338427527) (lf 127005338427527)) (node (lf 9224227824150620029082) (lf 1008893186271871006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1040479) (lf 1004399483859370004) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 9445498667844487168036) (lf 16846315707) (lf 16846315707))) (node (node (lf 1053944579064422562) (lf 113262784528436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 565315) (lf 837765192095219756) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1071972722408276028) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 9445525690541763067942) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3293473) (lf 9445534697741017825318) (lf 155653)) (node (lf 59926403964965) (lf 123151745310772) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734412161093) (lf 1008901980485435436) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1062965523287736382) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310790) (lf 3424585) (lf 9445795908718429044778) (lf 927837191354310790)) (node (lf 1369155862660497452) (lf 6420223625954293252120) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 100948774286038799349235726) (lf 1080959575597154350) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 7674692286165279014920) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550660251) (lf 3441021) (lf 8707709980683172020280) (lf 12550660251)) (node (lf 105015777091763) (lf 9372026936926361485336) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 1080963973643862070) (lf 1728711) (lf 1728711)) (node (lf 8892402629997261095088) (lf 6789167512429386874900) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8486322021408760414342) (lf 107213658619944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68723570860085) (lf 783718697226567720) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826975) (lf 950352990869733412) (lf 1826975) (lf 1826975)) (node (lf 70926889492541) (lf 7231916400593078714404) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 9445579733737291612198) (lf 2483200005)) (node (lf 34637904994319) (lf 100066497888310) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165191) (lf 100060658843692) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 7674512142180183867400) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 3490133) (lf 7010609521500759752752) (lf 12013723795)) (node (lf 32439284424723) (lf 900803493190008856) (lf 32439284424723) (lf 32439284424723)) (node (lf 62128917192783) (lf 7600959373956556062766) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372022478413690945710) (lf 8707529813608332689422) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 999886538786652302) (lf 783715955561054232) (lf 9445795916415010439224) (lf 999886538786652302)) (node (lf 1515577) (lf 900806791724892190) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 1080966173472718906) (lf 5973286937) (lf 5973286937)) (node (lf 112434676543674628493180980) (lf 8707664924895688933396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 31338833158153) (lf 102265520603180) (lf 31338833158153) (lf 31338833158153)) (node (lf 34638307647519) (lf 7600842277067709333544) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 1153044111160246308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 7010591500505180471332) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1122313) (lf 3506485) (lf 8560081977201117233194) (lf 1122313)) (node (lf 97318524510351) (lf 109964250021960) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614661) (lf 927851479636181036) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 6494001586253917896712) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 3162467) (lf 8781695110963702595632) (lf 3691241495)) (node (lf 31339638579221) (lf 9371729699350954491928) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 1144009971320455214) (lf 696403) (lf 696403)) (node (lf 70926084186161) (lf 8781451897892126474254) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1466531) (lf 1144021517937393688) (lf 9003056046445689634876) (lf 1466531)) (node (lf 1515689) (lf 819741997224329246) (lf 1515689) (lf 1515689)) (node (lf 104576584825608356753915930) (lf 116556554731596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 9002866873271107174420) (lf 16577896681) (lf 16577896681))) (node (node (lf 128104447402121) (lf 139651063988268) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114325151) (lf 8264961092519480180776) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1062942977796235306) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 8707718976887310499876) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 900812294652502150) (lf 3522875) (lf 7010609518202224869418) (lf 900812294652502150)) (node (lf 131403384938639) (lf 1080987068958376032) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 1008922871206674476) (lf 1663051) (lf 1663051)) (node (lf 15906717924) (lf 6789194527430081380360) (lf 15906717924) (lf 15906717924))) (node (node (lf 3825410057) (lf 3342703) (lf 9002857882564526833714) (lf 3825410057)) (node (lf 64325524299797) (lf 8855274908481676066840) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 139646433067060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 6493992585651732906004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 56628540153895) (lf 1008913529518686238) (lf 8707908152260916215888) (lf 56628540153895)) (node (lf 103916399648939) (lf 8855274911780210950174) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 936823495659749384) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913395896) (lf 9445480653445977653284) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 32438747504683) (lf 107214061666350) (lf 32438747504683) (lf 32438747504683)) (node (lf 17248542897) (lf 8855364989270316662824) (lf 17248542897) (lf 17248542897)) (node (lf 15906676933) (lf 1062965522482430002) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 7010528451209908797478) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 8560118003799113007142) (lf 548875)) (node (lf 59927477755949) (lf 10939760692) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115941660810297348) (lf 100059182432300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 1071986468652433516) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11879440521) (lf 3457357) (lf 7010564485504485965872) (lf 11879440521)) (node (lf 11879702697) (lf 7379454317788934766616) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 819750794793762862) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 9002857859474782650376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1548443) (lf 3359103) (lf 8560145035292481929272) (lf 1548443)) (node (lf 105015777091751) (lf 756691602306826270) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 9371954895824997842998) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 8781415872393642328084) (lf 1990771) (lf 1990771))) (node (node (lf 31338833174565) (lf 1008913530189774888) (lf 31338833174565) (lf 31338833174565)) (node (lf 11658900734477227950124) (lf 900812289283031080) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8657838161) (lf 950357388916310052) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658288700) (lf 8781442902787499622436) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 9002866883166711824422) (lf 1006706695)) (node (lf 25841409253391) (lf 900827140340645946) (lf 25841409253391) (lf 25841409253391)) (node (lf 40136939708425) (lf 1080963973643681836) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638012073) (lf 6272631650169745866760) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801155093) (lf 3473751) (lf 8707709976285125509168) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 1008889885857513496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 1008901980485681198) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 6936714440123032567822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140077751713934) (lf 878301993096364056) (lf 9002866895261339729980) (lf 8191210140077751713934)) (node (lf 31339638497305) (lf 1008893184392396830) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 1080973869248512072) (lf 14564368537) (lf 14564368537)) (node (lf 134706416615636) (lf 7010591491709087449108) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57728186064937) (lf 10939367468) (lf 57728186064937) (lf 57728186064937)) (node (lf 11732412989545260630046) (lf 9371729708147047514152) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876163) (lf 950362886608748582) (lf 1876163) (lf 1876163)) (node (lf 9445881518900173848766) (lf 8781478931584518651940) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152082650513412) (lf 3424567) (lf 6789203553321033809962) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 123158389325900) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 1144024264971190316) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 7674593206973476683784) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282175639) (lf 3178857) (lf 9445831940813982957616) (lf 12282175639)) (node (lf 64325524299827) (lf 83567984410648) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728659) (lf 1144014369366392884) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 7231970431693979353102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88253503491431971867082756) (lf 107212987269150) (lf 9445795918614033694780) (lf 88253503491431971867082756)) (node (lf 34638710399027) (lf 927828389891833886) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 8855446074954330406990) (lf 2056413) (lf 2056413)) (node (lf 16577798329) (lf 8707908119275567382548) (lf 16577798329) (lf 16577798329))) (node (node (lf 128105521160357) (lf 878301994572759086) (lf 128105521160357) (lf 128105521160357)) (node (lf 105015911243935) (lf 8855274917277769089064) (lf 105015911243935) (lf 105015911243935)) (node (lf 7047258181) (lf 1071972721200316458) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 8707745998485074772004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43432789794823) (lf 3277117) (lf 8707709972986590625834) (lf 43432789794823)) (node (lf 8781442908838841073806) (lf 131954482577520) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 1080987063388209196) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 8560081958509419560968) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 828746454143238280) (lf 3482023) (lf 8781505960878864318514) (lf 828746454143238280)) (node (lf 93091568025198314593222676) (lf 8855337958876459368472) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 974937) (lf 1144030862041055284) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 7010501419716539875348) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88859811120682653817520134) (lf 1144021518340046878) (lf 9445795929609149972560) (lf 88859811120682653817520134)) (node (lf 105015911276715) (lf 1008893184392658974) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 950352989393338382) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 6936741473815424745508) (lf 2056315) (lf 2056315))) (node (node (lf 90068884532266470469812234) (lf 102265520603188) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 17248493745) (lf 1008898683830009896) (lf 17248493745) (lf 17248493745)) (node (lf 15369543845) (lf 1062965522885083192) (lf 15369543845) (lf 15369543845)) (node (lf 3195157) (lf 6789194543922755797030) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 9445561719338782097446) (lf 1335431)) (node (lf 1433647) (lf 837769597188259894) (lf 1433647) (lf 1433647)) (node (lf 1026937276696404162) (lf 113254932578348) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282160193960348811304) (lf 6272532570977943535624) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1712265) (lf 3408207) (lf 6936804530807277813808) (lf 1712265)) (node (lf 16174686383) (lf 8264898033328603856920) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 819750798014988334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 7674728314962298044424) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1810621) (lf 3473791) (lf 9445588750832151019576) (lf 1810621)) (node (lf 100617327796375) (lf 8264898036627138740254) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023575) (lf 8265042167208377647162) (lf 2023575) (lf 2023575)) (node (lf 16443662515) (lf 6936768486617095995412) (lf 16443662515) (lf 16443662515))) (node (node (lf 26940786663433) (lf 1144006675268616232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548475) (lf 1008898681950535720) (lf 1548475) (lf 1548475)) (node (lf 1153045214564942032) (lf 950362886474530852) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 6936777502612443775012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 9445795906519405789222) (lf 10134560903)) (node (lf 61026049810447) (lf 1080971125435793466) (lf 61026049810447) (lf 61026049810447)) (node (lf 57730333745221) (lf 102259682132012) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 6936714436824497684488) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3490139) (lf 8707718983484380266544) (lf 10268876947)) (node (lf 133603213598867) (lf 783709901536215064) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595529) (lf 8265096203806836424750) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 7010510423617259749390) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 19328139288) (lf 107212584878104) (lf 8707746011679214305340) (lf 19328139288)) (node (lf 1405154423445192728) (lf 783713200071098398) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564270233) (lf 8855446071655795523656) (lf 14564270233) (lf 14564270233)) (node (lf 2089207) (lf 9445561709443177447444) (lf 2089207) (lf 2089207))) (node (node (lf 101716168335525) (lf 116561319460908) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819325103) (lf 92364077432872) (lf 12819325103) (lf 12819325103)) (node (lf 1892547) (lf 950360687853895722) (lf 1892547) (lf 1892547)) (node (lf 70927023841377) (lf 7231970443788607258660) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10268778631) (lf 3211577) (lf 8707664936990316838954) (lf 10268778631)) (node (lf 105015105904807) (lf 954876383787122766) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595131529) (lf 131948912148524) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 6494019600652427411464) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282224791) (lf 3309929) (lf 8707691962986127622194) (lf 12282224791)) (node (lf 33538930286629) (lf 1080947480969248792) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762089264516544363790356) (lf 1144016568389681204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991998988336) (lf 8781496933888400261134) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 88255274414894044026257412) (lf 819744752982736926) (lf 8781713133058793504830) (lf 88255274414894044026257412)) (node (lf 94902964506261946789871642) (lf 86869740519454) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728715) (lf 9372026976508780085344) (lf 1728715) (lf 1728715)) (node (lf 16443580601) (lf 6272640672762163413028) (lf 16443580601) (lf 16443580601))) (node (node (lf 128104984289417) (lf 900827139535339566) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551833775) (lf 7822320299542938452008) (lf 140200551833775) (lf 140200551833775)) (node (lf 7852564549) (lf 950362887279837232) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8781713118765142343716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961593105864873598982) (lf 3547567) (lf 8707718980185845383210) (lf 9961593105864873598982)) (node (lf 1450033) (lf 711652306961285144) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458500) (lf 1144046255204073516) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 61029808201775) (lf 7674647250169005228040) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 972878684850667656) (lf 3309941) (lf 9002947954557074407474) (lf 972878684850667656)) (node (lf 34638441930791) (lf 1080947480969445400) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 131949717749812) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 8707601874500905631764) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 100616656707719) (lf 878297596123529256) (lf 9445831973799331790956) (lf 100616656707719)) (node (lf 138001260109995) (lf 8855364983772758523934) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 950349691261059092) (lf 1826911) (lf 1826911)) (node (lf 17114816755) (lf 8707628904894762926116) (lf 17114816755) (lf 17114816755))) (node (node (lf 1053944579064422562) (lf 10939367476) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 140750240579760) (lf 1144006672785571880) (lf 140750240579760) (lf 140750240579760)) (node (lf 7047274535) (lf 1062965523153518652) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 8560081975002093977638) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 106663500726406) (lf 3326247) (lf 8560136018197622521894) (lf 106663500726406)) (node (lf 61026184060971) (lf 1008906383028650038) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893181639) (lf 8321925164) (lf 13893181639) (lf 13893181639)) (node (lf 15638257833) (lf 7674485120582419595272) (lf 15638257833) (lf 15638257833))) (node (node (lf 3422724115) (lf 3342673) (lf 8707691961886615994416) (lf 3422724115)) (node (lf 1974449) (lf 783709901133545496) (lf 1974449) (lf 1974449)) (node (lf 53331750412365) (lf 7822257252446690033710) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017710) (lf 8781587002582412951560) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080563215) (lf 756694357796782104) (lf 9002947957855609290808) (lf 2080563215)) (node (lf 9076653869361651925142) (lf 783713199668428830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 8855392020763685584954) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 6789203541226405904404) (lf 2007157) (lf 2007157))) (node (node (lf 57727112241161) (lf 10939170860) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705591) (lf 783718697629237288) (lf 69823216705591) (lf 69823216705591)) (node (lf 942181) (lf 1062972118612672548) (lf 942181) (lf 942181)) (node (lf 115457138711704186097745982) (lf 8781451909986754379812) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 6789194546121779052586) (lf 11208351879)) (node (lf 61027123585039) (lf 109964249628744) (lf 61027123585039) (lf 61027123585039)) (node (lf 57730333745161) (lf 1080966172666970156) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 8707601867903835865096) (lf 15906726091) (lf 15906726091))) (node (node (lf 116558434312338) (lf 3440993) (lf 8560226095687728234544) (lf 116558434312338)) (node (lf 1089973376418857106) (lf 783709903146827800) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101206729) (lf 1008901982364893230) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186217) (lf 8707628892800135020558) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 417827) (lf 1080953530968047640) (lf 8781587031169715273788) (lf 417827)) (node (lf 1515703) (lf 8264925058224903012382) (lf 1515703) (lf 1515703)) (node (lf 761883) (lf 1008919572671742028) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 8707709960891962720276) (lf 16577880247) (lf 16577880247))) (node (node (lf 97318121824393) (lf 131954482479148) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819292319) (lf 1080956277062271016) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 950363986388828202) (lf 1925283) (lf 1925283)) (node (lf 17249067233) (lf 8781496945983028166692) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 110512261111943) (lf 3391803) (lf 7231952432688632627242) (lf 110512261111943)) (node (lf 131404458746027) (lf 1144027568137027662) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560226109437932765320) (lf 1008919572671741996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957302051044) (lf 7231889363602151653384) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1677910025) (lf 3162479) (lf 7010609522600271380530) (lf 1677910025)) (node (lf 64325255864357) (lf 8264961083723387158552) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 116553870311476) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 9003074035555431710734) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 125355601207458) (lf 107212987531294) (lf 9445831948510564352062) (lf 125355601207458)) (node (lf 94905178124557991190806554) (lf 9371765731446508404766) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 1004399483054063624) (lf 1663131) (lf 1663131)) (node (lf 17248755897) (lf 7010510435711887654948) (lf 17248755897) (lf 17248755897))) (node (node (lf 8560081976655523119240) (lf 1008901984982138926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819341489) (lf 9371846801737359360040) (lf 12819341489) (lf 12819341489)) (node (lf 16443580645) (lf 1062965522348212272) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 9445831934216913190948) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11745353871) (lf 3293509) (lf 8707800044979138199594) (lf 11745353871)) (node (lf 62125695672361) (lf 8264852997332330070040) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 900815587817979950) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 8560117987306438590472) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302683) (lf 3219847) (lf 7010609525898806263864) (lf 1302683)) (node (lf 93694038668630720082395158) (lf 8855446045267516456984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827033) (lf 8855274924974350483510) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 6936723450620822208532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 127005875298439) (lf 819747502097350696) (lf 127005875298439) (lf 127005875298439)) (node (lf 9224227824150619963546) (lf 9371954882630858309662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778271) (lf 1062965520469164052) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 6567833613938326896676) (lf 16846250171) (lf 16846250171))) (node (node (lf 26941055131685) (lf 116559171977268) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 900815587817930796) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1153024867290472508) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 6789203551122010554406) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 6936804525309719674918) (lf 548869)) (node (lf 59927477723179) (lf 123158389325876) (lf 59927477723179) (lf 59927477723179)) (node (lf 55530505183301) (lf 1080959575597105196) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781927) (lf 1062972120357503038) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171593) (lf 3490121) (lf 9445831937515448074282) (lf 1171593)) (node (lf 1369155862660497448) (lf 756688303771942936) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 100949364644900102929465358) (lf 95665833541678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 8560136001704948105224) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 3473789) (lf 8781496956978144444472) (lf 12550627475)) (node (lf 101717107957927) (lf 1143997876692549656) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 8855364996966898057270) (lf 2023635) (lf 2023635)) (node (lf 9445818464107209818288) (lf 6936741465019331723284) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8486322024707295297670) (lf 927848736896958504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68723570860077) (lf 92362466754600) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1004396186398179364) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 7674638258362913259556) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 8560145025396877279270) (lf 4630683653)) (node (lf 61027123601455) (lf 107214598537270) (lf 61027123601455) (lf 61027123601455)) (node (lf 8486430125394151096454) (lf 927841584031383596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145161) (lf 8707529810309797806088) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013756563) (lf 3539285) (lf 7231970450385677025328) (lf 12013756563)) (node (lf 63225878470707) (lf 83567984345112) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750395977) (lf 8265042160611307880494) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 8781316789903305113614) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459926) (lf 878297595049787416) (lf 9445831945212029468728) (lf 999903581552459926)) (node (lf 31339772813353) (lf 86866519228446) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272277) (lf 927851479636213832) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101521842143284) (lf 9002812830075578630164) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 57728185999397) (lf 107214866432044) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216672815) (lf 8264925063722461151272) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 950352991003951142) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 7674674287159932289060) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 8707655929791062081578) (lf 40134926082057)) (node (lf 131403519221931) (lf 113262784528460) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 1008916274136809516) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 6789149491433807593480) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 3195235) (lf 8781713125362212110384) (lf 10268893331)) (node (lf 64325255864371) (lf 819738698689445912) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 837769590141796404) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 7674674275065304383502) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351717) (lf 756694358199435294) (lf 9445777904215524180028) (lf 1351717)) (node (lf 1515673) (lf 837756396002246686) (lf 1515673) (lf 1515673)) (node (lf 1827037) (lf 1144030862041055308) (lf 1827037) (lf 1827037)) (node (lf 16577896633) (lf 8707745989688981749780) (lf 16577896633) (lf 16577896633))) (node (node (lf 101716705222821) (lf 95668450787374) (lf 101716705222821) (lf 101716705222821)) (node (lf 105015911309487) (lf 9371765736944066543656) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 1062965521945559082) (lf 1876069) (lf 1876069)) (node (lf 2105585) (lf 8781505953182282924068) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2885804043) (lf 3178813) (lf 7231970447087142141994) (lf 2885804043)) (node (lf 131404458745999) (lf 123156242071648) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302231115) (lf 1080980466318344236) (lf 5302231115) (lf 5302231115)) (node (lf 16108069092) (lf 6936768480020026228744) (lf 16108069092) (lf 16108069092))) (node (node (lf 84628054252196339615170568) (lf 3375473) (lf 9445579740334361378866) (lf 84628054252196339615170568)) (node (lf 64324987297813) (lf 837753101896597528) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1008919572671742004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 6567779561946705330196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88858040197222780681601030) (lf 1080971123556745246) (lf 8781695128555888640080) (lf 88858040197222780681601030)) (node (lf 103916399648923) (lf 837756400431480862) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402717) (lf 1004417075240370184) (lf 8389402717) (lf 8389402717)) (node (lf 1108019664322756792) (lf 6494019616045590200356) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 90067113590792198824411146) (lf 1144009973803499566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12685090993) (lf 927833890537193512) (lf 12685090993) (lf 12685090993)) (node (lf 15906676901) (lf 1062972119552196658) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 8707628905994274553894) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 8707691956389057855526) (lf 548883)) (node (lf 59927477723173) (lf 13087244340) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681115943859833552900) (lf 102258474123308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 1099008066416705644) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14026924169) (lf 3490125) (lf 8707664940288851722288) (lf 14026924169)) (node (lf 132503030849705) (lf 756688305382555672) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125297862) (lf 7600878309163263246382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 9445579717244617195528) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1548437) (lf 3383707) (lf 8707718987882426777656) (lf 1548437)) (node (lf 101717107859607) (lf 6715371534432717832222) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 1080963974449463350) (lf 1826967) (lf 1826967)) (node (lf 8255348851) (lf 9002776801278559600660) (lf 8255348851) (lf 8255348851))) (node (node (lf 22542605918217) (lf 1080956280485314600) (lf 22542605918217) (lf 22542605918217)) (node (lf 1423205656064114732) (lf 92364077367336) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 106390194929471084095537232) (lf 1004400584444756004) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672121417788) (lf 9002803831672416895012) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 9445588740936546369574) (lf 2617319431)) (node (lf 61026049810471) (lf 107214866579514) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 100063880069164) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 6493992579054663139336) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981044251920580612) (lf 3490135) (lf 8781496952580097933360) (lf 10182981044251920580612)) (node (lf 92487031319405306755432466) (lf 1080947480969183256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396716465226540220488) (lf 1144009971320061998) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946225) (lf 7674584203072756809742) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6509813785) (lf 837759151089598488) (lf 9445588753031174275132) (lf 6509813785)) (node (lf 11511025036863824265240) (lf 1080950779504066590) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843417) (lf 8265069196502723313736) (lf 1843417) (lf 1843417)) (node (lf 2023543) (lf 7674674278363839266836) (lf 2023543) (lf 2023543))) (node (node (lf 57727649128457) (lf 13086851116) (lf 57727649128457) (lf 57727649128457)) (node (lf 11732696719070832541742) (lf 819747494782468136) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1876131) (lf 950356289807319082) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 9002839860469435924516) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 6936777505910978658346) (lf 79791760605869319544422404)) (node (lf 105015240155279) (lf 131954482479180) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 113254932774956) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546515) (lf 3211625) (lf 6936804531906789441586) (lf 10671546515)) (node (lf 29140480991253) (lf 927825091356950552) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1008908577555300404) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 7674692289463813898254) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88255274414894044227608610) (lf 878297595452440606) (lf 9445804925813288452156) (lf 88255274414894044227608610)) (node (lf 34638710399019) (lf 954849988058710046) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 9371954909019137376334) (lf 1810587) (lf 1810587)) (node (lf 17248985321) (lf 9003074038853966594068) (lf 17248985321) (lf 17248985321))) (node (node (lf 128104447385737) (lf 837765199141748782) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551866543) (lf 837761897989619752) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047258149) (lf 1098994318964588586) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 8707800041680603316260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43433863667727) (lf 3162431) (lf 8781496949281563050026) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 1144046259834699888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 123153624596524) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856700463) (lf 8707655911099364409352) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 972861642219094152) (lf 3178869) (lf 9002866889763781591090) (lf 972861642219094152)) (node (lf 1499191) (lf 9371846792941266337816) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 1080987063388209204) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 7231862348601457147924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120685952352403462) (lf 92369915838504) (lf 8781713156148537688168) (lf 88859811120685952352403462)) (node (lf 105015911211163) (lf 1080950779504328734) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 1004403881503293454) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 7010528450110397169700) (lf 8523849851) (lf 8523849851))) (node (node (lf 90068884532267569981440010) (lf 107214866432052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 104466222612656) (lf 9371954888128416448552) (lf 104466222612656) (lf 104466222612656)) (node (lf 9003074085041038983332) (lf 1062972119954849848) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277077) (lf 6936768496512700645414) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 7010609516003201613862) (lf 1597575)) (node (lf 26941189349415) (lf 900827140072210486) (lf 26941189349415) (lf 26941189349415)) (node (lf 125358554259650) (lf 116553870114860) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282160193960214593576) (lf 6493893499862860808200) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1712305) (lf 3440975) (lf 7010591507102250238000) (lf 1712305)) (node (lf 1450153) (lf 8855193843688383250456) (lf 1450153) (lf 1450153)) (node (lf 8781650092016033906830) (lf 9371765740242601426990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452463) (lf 8781532959386884407304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120958896783508) (lf 3506559) (lf 8707746009480191049784) (lf 120958896783508)) (node (lf 105015642742935) (lf 8855193846986918133790) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 954865381221695546) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880243) (lf 8707655917696434176020) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727649128487) (lf 1144021519011135528) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564735) (lf 1080956277062205480) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 1004406082002976804) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023726655) (lf 7010564478907416199204) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 9445804913718660546598) (lf 11208302727)) (node (lf 34637770711055) (lf 102265521143866) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933166948361) (lf 927843783054671916) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 7010501413119470108680) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235091) (lf 3318163) (lf 9002866888664269963312) (lf 117108257235091)) (node (lf 837769598262853778) (lf 6715398552731947221016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027448521) (lf 954858786836348974) (lf 14027448521) (lf 14027448521)) (node (lf 70926084202577) (lf 8707610878401625505806) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 303139) (lf 927848735823216664) (lf 9445615774628938547260) (lf 303139)) (node (lf 1405154423310975000) (lf 6715398556030482104350) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777817) (lf 9371954905720602493000) (lf 1777817) (lf 1777817)) (node (lf 2023655) (lf 7010609506107596963860) (lf 2023655) (lf 2023655))) (node (node (lf 92919941079177) (lf 123156241842220) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819325087) (lf 927833887449972776) (lf 12819325087) (lf 12819325087)) (node (lf 1892515) (lf 1004403883382341674) (lf 1892515) (lf 1892515)) (node (lf 70927023743073) (lf 7674692301558441803812) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11342520455) (lf 3277113) (lf 8781451913285289263146) (lf 11342520455)) (node (lf 96218744414351) (lf 1008919579315667022) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 8322121772) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 6789167505832317108232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282159239) (lf 3342697) (lf 8781478939281100046386) (lf 12282159239)) (node (lf 33538930286613) (lf 83571205636120) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 109956263641140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991730552880) (lf 9445579720543152078862) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11275640994) (lf 878301993499017246) (lf 9003074061943710777406) (lf 11275640994)) (node (lf 94905178124558541550665770) (lf 1144001175226843166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056403) (lf 1004380791356112904) (lf 2056403) (lf 2056403)) (node (lf 16443449529) (lf 6494001601647080685604) (lf 16443449529) (lf 16443449529))) (node (node (lf 128105521160329) (lf 107214061273134) (lf 128105521160329) (lf 128105521160329)) (node (lf 140200551768223) (lf 8265042157312772997160) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564517) (lf 1004406082808283184) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 9003074047650059616292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10671480967) (lf 3178821) (lf 8781505956480817807402) (lf 10671480967)) (node (lf 26941189365801) (lf 6420178589958019465240) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249124497688531386436) (lf 139646433460268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438094895) (lf 6936804508817045258248) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972878684850651272) (lf 3252619) (lf 9003074055346641010738) (lf 972878684850651272)) (node (lf 31339772698647) (lf 83571205832728) (lf 31339772698647) (lf 31339772698647)) (node (lf 974871) (lf 1144046255204073524) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 9002749779680795328532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100617059360903) (lf 92369915904040) (lf 100617059360903) (lf 100617059360903)) (node (lf 7010609527555859234970) (lf 9371873817837565493278) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 8781415881189735350308) (lf 17114816747) (lf 17114816747))) (node (node (lf 128654538793122) (lf 13086851124) (lf 128654538793122) (lf 128654538793122)) (node (lf 140750240546992) (lf 95661001654316) (lf 140750240546992) (lf 140750240546992)) (node (lf 7449927719) (lf 1062952873400983612) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 8707655927592038826022) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 8707709970787567370278) (lf 1409359877)) (node (lf 34637904994343) (lf 1008913531129298998) (lf 34637904994343) (lf 34637904994343)) (node (lf 15503794375) (lf 139646432870444) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 6051198663690790535176) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3375445) (lf 8781478938181588418608) (lf 10134659219)) (node (lf 1466419) (lf 83566373732376) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 8264979110216524578862) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 9002947931467330224136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4228112399) (lf 878294296514854936) (lf 8707908139066776682552) (lf 4228112399)) (node (lf 9076626847213796245654) (lf 86864908615710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 8855446063959214129210) (lf 5973385241) (lf 5973385241)) (node (lf 68727329169461) (lf 6936777493816350752788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31339370061861) (lf 13086654508) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576082975) (lf 6715398561528040243240) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 1098994318561935396) (lf 876647) (lf 876647)) (node (lf 115457138711701987074490430) (lf 9002812838871671652388) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 6936768498711723900970) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 927851487487967304) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99135754527527676485877828) (lf 102262903357484) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 9002749773083725561864) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3473761) (lf 8707800048277673082928) (lf 1237015)) (node (lf 8929061901273685835922) (lf 8264925054926368129048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16174948553) (lf 9371954891426951331886) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 8781415869095107444750) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1351843) (lf 1080971123154092056) (lf 9445669817824467091516) (lf 1351843)) (node (lf 101717107875993) (lf 8855220868584682405918) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007699) (lf 1080977167783411788) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 9002857866071852417044) (lf 17114783975) (lf 17114783975))) (node (node (lf 128104984289447) (lf 10939760684) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325175) (lf 92367298658344) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 950367284923760682) (lf 1990851) (lf 1990851)) (node (lf 2105599) (lf 9002857874867945439268) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11342651529) (lf 3440955) (lf 8707691958588081111082) (lf 11342651529)) (node (lf 131403384971407) (lf 1008922877850550356) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 1080977167783411756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957302051044) (lf 7674611221371986198536) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1677893641) (lf 3211631) (lf 8560136024794692288562) (lf 1677893641)) (node (lf 64325255864341) (lf 8855256894083166552088) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 123151745384500) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 9445795893325266255886) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15302172834) (lf 927848736225869854) (lf 8707800059272789360708) (lf 15302172834)) (node (lf 105016045559987) (lf 837756397210255390) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056347) (lf 1004403881100640264) (lf 2056347) (lf 2056347)) (node (lf 15638143161) (lf 7674593222366639472676) (lf 15638143161) (lf 15638143161))) (node (node (lf 8560118009301034123400) (lf 1008913530592428078) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17248542909) (lf 1008898681950797864) (lf 17248542909) (lf 17248542909)) (node (lf 15638241477) (lf 1062972119417978928) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 6494019617145101828134) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13892837519) (lf 3342661) (lf 8707908131370195288106) (lf 13892837519)) (node (lf 1369121227842879528) (lf 8855148807692109463576) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535523106831) (lf 95662612316206) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735787) (lf 8707691939896383438856) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 3375485) (lf 7231970454783723536440) (lf 1269907)) (node (lf 93696104730989123407855654) (lf 1008889887736987672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 837769594571014198) (lf 1777863) (lf 1777863)) (node (lf 141303419117745) (lf 9002758786880050085908) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6715398561535624495238) (lf 878301994170105896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9224218816401005428890) (lf 1080950780309930014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843423) (lf 1062972117538930708) (lf 1843423) (lf 1843423)) (node (lf 1144052310303654074) (lf 6789194542823244169252) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 33538393350187) (lf 116561319460916) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 95662612267052) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1153037515701092412) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 6936777503711955402790) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 7010591501604692099110) (lf 90119)) (node (lf 33538393350181) (lf 131952334995508) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336097181701) (lf 95665833492524) (lf 42336097181701) (lf 42336097181701)) (node (lf 15503777959) (lf 1153037515835310142) (lf 15503777959) (lf 15503777959))) (node (node (lf 1450127) (lf 3375437) (lf 6789203556619568693296) (lf 1450127)) (node (lf 1369155862660481064) (lf 6715371531134182948888) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 100949364644900102929432590) (lf 1144009971319865390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058031) (lf 8707709954294892953608) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269909) (lf 3506557) (lf 9002857885863061717048) (lf 1269909)) (node (lf 101717107957911) (lf 756691601769955358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 8855446061760190873654) (lf 1728663) (lf 1728663)) (node (lf 9445818464106941382832) (lf 7231889370199221420052) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1384489) (lf 954870334661230632) (lf 1384489) (lf 1384489)) (node (lf 68723570810925) (lf 819747494782402600) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 950356289404665892) (lf 6510288977) (lf 6510288977)) (node (lf 114852675792889672658419804) (lf 8560081973902582349860) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 8707718977986822127654) (lf 4630814725)) (node (lf 61026184060943) (lf 1144014371850010678) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 954863182198259756) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 9002677715489687502856) (lf 16175145129) (lf 16175145129))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7674692308155511570480) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 927825091356885016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843418185) (lf 8855337970971087274030) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 6272631653468280750094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999903581552459918) (lf 89620398637080) (lf 8707718990081450033212) (lf 999903581552459918)) (node (lf 31339772813337) (lf 927828389891768350) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 954873077803089992) (lf 14564368585) (lf 14564368585)) (node (lf 16443662549) (lf 9445534687845413175316) (lf 16443662549) (lf 16443662549))) (node (node (lf 57727112224777) (lf 109962102112300) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 8855220874082240544808) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 1004399485067329574) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 8560118002699601379364) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 9002803834970951778346) (lf 9740061028098481635332)) (node (lf 105015240155303) (lf 116559171977292) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 1080973869248479276) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 3228003) (lf 9003074054247129382960) (lf 10671562903)) (node (lf 33538661834789) (lf 837753097467363352) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728707) (lf 1008906378532012084) (lf 1728707) (lf 1728707)) (node (lf 70926084153425) (lf 8707691943194918322190) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 29140078370853) (lf 878294296917508126) (lf 8781713131959281877052) (lf 29140078370853)) (node (lf 12416524441) (lf 900806791724957726) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 1080987063388209228) (lf 1810643) (lf 1810643)) (node (lf 17249001705) (lf 8707800032884510294036) (lf 17249001705) (lf 17249001705))) (node (node (lf 128104984289445) (lf 107214061076526) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911309471) (lf 7379535391378320605224) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 1062942977796333610) (lf 7315726437) (lf 7315726437)) (node (lf 2105569) (lf 9002866882067200196644) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1171471) (lf 3195197) (lf 7674692304856976687146) (lf 1171471)) (node (lf 7010555477762724118670) (lf 123158389555296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772278987) (lf 116556554731564) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 7010555456314998652936) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 3408241) (lf 8560145031993947045938) (lf 84122774184073)) (node (lf 93091568025198314593337380) (lf 900803493458673688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729171) (lf 1008922871206674484) (lf 729171) (lf 729171)) (node (lf 141303419363537) (lf 6789140490831622602772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88859811120685952419553314) (lf 89620801880094) (lf 8781713142954398154832) (lf 88859811120685952419553314)) (node (lf 138001394393267) (lf 9371783745845017919518) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820749) (lf 1044957718224109576) (lf 6241820749) (lf 6241820749)) (node (lf 1153056760108089528) (lf 6567806592340562624548) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 90068884532267570048622626) (lf 1144021519413788718) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 17248526521) (lf 9371873823335123632168) (lf 17248526521) (lf 17248526521)) (node (lf 16443547845) (lf 1004407182856798264) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 9445498668943998795814) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 8781478932684030279718) (lf 77978150488493595035746308)) (node (lf 11068532865974057410602) (lf 139648916504628) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 116561655931074) (lf 109955995041836) (lf 116561655931074) (lf 116561655931074)) (node (lf 108807456308923179341512744) (lf 1153051261139943532) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202703) (lf 3539277) (lf 9002812845468741419056) (lf 14027202703)) (node (lf 1450159) (lf 7600815246673852039192) (lf 1450159) (lf 1450159)) (node (lf 8191291231262545068174) (lf 8264961095818015064110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 7674701293364533772296) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1810581) (lf 3408255) (lf 8781505964177399201848) (lf 1810581)) (node (lf 135802102669479) (lf 6862945487022662680606) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 9372026953419035902006) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 6567833605142233874452) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727112241189) (lf 92369916493864) (lf 57727112241189) (lf 57727112241189)) (node (lf 11658900734477227950124) (lf 927833887449907240) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1013431976714764496) (lf 950360687451242532) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 114852565098911132447113276) (lf 9445525689442251440164) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 8707800042780114944038) (lf 2617368583)) (node (lf 34637770743823) (lf 927848738104918074) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729796874309) (lf 1144014369366392876) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 6567779555349635563528) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 9002857881465015205936) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 83571205570584) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396716473473078771784) (lf 8265069182209072152622) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 70926084202601) (lf 8707601871202370748430) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 19327598616) (lf 878304192119652376) (lf 7674728343549600366652) (lf 19327598616)) (node (lf 1405154423445291048) (lf 86869740453918) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101272217) (lf 8855365006862502707272) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 8707691946493453205524) (lf 8523800631) (lf 8523800631))) (node (node (lf 57728185999369) (lf 113260637044780) (lf 57728185999369) (lf 57728185999369)) (node (lf 11732696719070832476190) (lf 837761893560385576) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1925351) (lf 1004399485335765034) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 9445561718239270469668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152083657170950) (lf 3522871) (lf 7010564482205951082538) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 13087244364) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 116553870311468) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 8707610875103090622472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282159251) (lf 3228009) (lf 7010591508201761865778) (lf 12282159251)) (node (lf 64324987412517) (lf 954846689523826712) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1080966172666970164) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991999184976) (lf 8560136005003482988558) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88255274378863047984037892) (lf 89620801290270) (lf 9445831947411052724284) (lf 88255274378863047984037892)) (node (lf 33539064487979) (lf 1008893184392462366) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 1080980467123880020) (lf 1827019) (lf 1827019)) (node (lf 17248985273) (lf 9445795896623801139220) (lf 17248985273) (lf 17248985273))) (node (node (lf 101716705222793) (lf 878304193596047406) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200551866527) (lf 9371783751342576058408) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693637) (lf 1153037514493132842) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 9002947946860493013028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961448981879698046982) (lf 3211583) (lf 9445579735936314867754) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 139651063988348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 1144037459110920236) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324303) (lf 9002803816279254106120) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 972878684850667668) (lf 3195253) (lf 9445588747533616136242) (lf 972878684850667668)) (node (lf 34638441930803) (lf 927825091357147160) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 123153624596532) (lf 680007) (lf 680007)) (node (lf 132507057856689) (lf 7674584206371291693076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100617059377319) (lf 107213658357800) (lf 9003074085033454960744) (lf 100617059377319)) (node (lf 138001528610987) (lf 86869740716062) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 1044957718626762766) (lf 1843421) (lf 1843421)) (node (lf 8389615675) (lf 7674611236765148987428) (lf 8389615675) (lf 8389615675))) (node (node (lf 129205167055019) (lf 109962102112308) (lf 129205167055019) (lf 129205167055019)) (node (lf 1153025970829459632) (lf 1080956277868068904) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1892455) (lf 1153044112502423608) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7010555472807673069606) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 7231970444888118886438) (lf 1335443)) (node (lf 34637904994347) (lf 107214598144054) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630279) (lf 123151745187884) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 6936615357632695353352) (lf 16175145191) (lf 16175145191))) (node (node (lf 114361021612168) (lf 3457359) (lf 7674674293757002055728) (lf 114361021612168)) (node (lf 16174686377) (lf 756688308603781144) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 837765193303277614) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 8560226073697495678984) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1302559) (lf 3539327) (lf 8560226100085774745656) (lf 1302559)) (node (lf 7010591510958326464662) (lf 756691607138664478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1080966172667117626) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 9002803822876323872788) (lf 16846315699) (lf 16846315699))) (node (node (lf 31338833174537) (lf 95668450738220) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576148527) (lf 92367298592808) (lf 34638576148527) (lf 34638576148527)) (node (lf 843877) (lf 1044957720103157796) (lf 843877) (lf 843877)) (node (lf 115457138711704186634747998) (lf 7674647265562168016932) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 9445831935316424818726) (lf 13355786375)) (node (lf 61027123585063) (lf 107214866972730) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259970569) (lf 954865381221548076) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 7674584199774221926408) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 3375457) (lf 9445588746434104508464) (lf 14295408787)) (node (lf 1089973376620322978) (lf 6862972505321892069400) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101206735) (lf 9371900848231422787630) (lf 15101206735) (lf 15101206735)) (node (lf 70926084202545) (lf 8781397854696597929998) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 319523) (lf 954870333587488792) (lf 8560226102284798001212) (lf 319523)) (node (lf 12416639145) (lf 6862972508620426952734) (lf 12416639145) (lf 12416639145)) (node (lf 761931) (lf 1080973870054113352) (lf 761931) (lf 761931)) (node (lf 2023607) (lf 7231970434992514236436) (lf 2023607) (lf 2023607))) (node (node (lf 128104447402149) (lf 123158389325868) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325179) (lf 954855485616848936) (lf 17114325179) (lf 17114325179)) (node (lf 1990891) (lf 950362886877184042) (lf 1990891) (lf 1990891)) (node (lf 70926889525345) (lf 8560136017098110894116) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13490004103) (lf 3309881) (lf 9002812842170206535722) (lf 13490004103)) (node (lf 131403384971431) (lf 1080977173353726030) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 139646433067052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630630956) (lf 6936741458422261956616) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6715326495144419672198) (lf 3195245) (lf 9002839868166017318962) (lf 6715326495144419672198)) (node (lf 64325524332597) (lf 1143997876691959832) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311307415701) (lf 1008916274136809524) (lf 119311307415701) (lf 119311307415701)) (node (lf 111225898279994892218925104) (lf 8781505941087655018510) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 125355601207458) (lf 878304192522305566) (lf 9445795919713545322558) (lf 125355601207458)) (node (lf 94905178124558541550665754) (lf 8264961087021922041886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 1004392885984198664) (lf 1728667) (lf 1728667)) (node (lf 17248887001) (lf 6789149506826970382372) (lf 17248887001) (lf 17248887001))) (node (node (lf 6789194545579406164104) (lf 927837191689322542) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371806279240076607646) (lf 8855337967672552390696) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6778560549) (lf 1044957720908464176) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 9445795905419894161444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11745222791) (lf 3195205) (lf 9445588743135569625130) (lf 11745222791)) (node (lf 62125695688749) (lf 711652307498156056) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285802504266) (lf 819750793317351470) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110621361578709332567834670) (lf 7010591485112017682440) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1269787) (lf 3449251) (lf 9445795913116475555890) (lf 1269787)) (node (lf 65424767508519) (lf 8855364980474223640600) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 139646433460276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314385) (lf 9445471637450629873684) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 127005875364007) (lf 92363473453096) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224227824150620029098) (lf 8855446048566051340318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 950352989795991572) (lf 778319) (lf 778319)) (node (lf 17114816699) (lf 9002776810074652622884) (lf 17114816699) (lf 17114816699))) (node (node (lf 128655344099490) (lf 113260637044788) (lf 128655344099490) (lf 128655344099490)) (node (lf 140750106329264) (lf 819750793317302316) (lf 140750106329264) (lf 140750106329264)) (node (lf 16040927463) (lf 1062972120223285308) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 9002803832771928522790) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 8781496947082539794470) (lf 2483101701)) (node (lf 26941189316623) (lf 1080963977066709046) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512007) (lf 837769590141796396) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 6272559592575707807752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3391829) (lf 9002839867066505691184) (lf 10403094675)) (node (lf 32439284441139) (lf 819738698689380376) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412361) (lf 837765196524503086) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762365821102) (lf 9445669789237164769288) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86441664369572064459407374) (lf 89620398571544) (lf 9445777902016500924472) (lf 86441664369572064459407374)) (node (lf 9076653869361651826838) (lf 819741997224263710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 1008908579434659898) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798452) (lf 7010564470111323176980) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 26940786647049) (lf 100066497314860) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705583) (lf 6862972514117985091624) (lf 69823216705583) (lf 69823216705583)) (node (lf 942183) (lf 1099000915631702052) (lf 942183) (lf 942183)) (node (lf 115457101795695841518534718) (lf 9445534696641506197540) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 7010555475006696325162) (lf 11208417415)) (node (lf 97318524510375) (lf 1008916280780783688) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754527527676485877768) (lf 1144016568389681196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 9445471630853560107016) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3490145) (lf 8781587024572645507120) (lf 2080579607)) (node (lf 33538930286643) (lf 8855220865286147522584) (lf 33538930286643) (lf 33538930286643)) (node (lf 16175079633) (lf 1080959576402952238) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 6936768483318561112078) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368227) (lf 89620399226904) (lf 8707908141265799938108) (lf 1368227)) (node (lf 12416639145) (lf 783713204902936606) (lf 12416639145) (lf 12416639145)) (node (lf 1007691) (lf 1008922871206674508) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 9445579723841686962196) (lf 17114783927) (lf 17114783927))) (node (node (lf 101716168335497) (lf 13087244332) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819226783) (lf 1144006672784982056) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 950373881993625642) (lf 1990819) (lf 1990819)) (node (lf 17249067249) (lf 9445579732637779984420) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13490135177) (lf 3473723) (lf 8781478934883053535274) (lf 13490135177)) (node (lf 105015105872015) (lf 1080980471888609364) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 113258019799084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957302051044) (lf 8707628889501600137224) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3825410069) (lf 3244399) (lf 8707709977384637136946) (lf 3825410069)) (node (lf 33538661720085) (lf 7379535382582227583000) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 131948912148532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 9445804900524521013262) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368103) (lf 1008893184392323102) (lf 9003074065242245660740) (lf 1368103)) (node (lf 105016045559979) (lf 7600896314765679738910) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956932425629850) (lf 936823494854443016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153056760913527000) (lf 8560036937906308562980) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 8560118009301034107016) (lf 1080971124630487086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819308721) (lf 1080956277062467624) (lf 12819308721) (lf 12819308721)) (node (lf 15638241445) (lf 950363986925699122) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 6567806593440074252326) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13892968591) (lf 3375433) (lf 8781713122063677227050) (lf 13892968591)) (node (lf 11216124826914795126824) (lf 9371657641756916432920) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 61028331806735) (lf 927837185984856110) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090831) (lf 9445561702846107680776) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1532059) (lf 3391869) (lf 7674692312553558081592) (lf 1532059)) (node (lf 93696104730989123407855638) (lf 9371954879332323426328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 8265042165009354391606) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014928) (lf 6494019607249497178132) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8486322024707362447522) (lf 837761900606865448) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548349) (lf 9372026940224896368670) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1153044110086504468) (lf 1827023) (lf 1827023)) (node (lf 70926889558125) (lf 6936768495413189017636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 59926672416811) (lf 123151745187875) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663171) (lf 927837185984806956) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1153024867290570812) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 7010564480006927826982) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p35005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c74b85c90366392c2f9818711da0e34057813d05420a7c0ae85e50bd63a6474983f923da39748db863302ce168c40988fb118947b68bd88ed071a0d2409e81f6a3d323b41c68349066e46ea8eace23014205742d482baa37704f48dd51cd814247628e5c8f9102123b609b8e4b23a606cc73c813b1ce604e472e813d11da388c050815d0b5217a415d8e9d06c60b5c74151c98ea63a5a1c6c38d23a5470609e85e902b51f563ea8810871b0e34739813d02ba17a474e82cb05a23a0c8dec10d1c451f363e6881490eb04f416291c890032384400438d815e39a409e88751c4602848bd815d0b52177c2f285e922ee0aec74b8e991d3a1afc433838d042607d46af486783fe082c3e5d1cd1cb90e360c3827f105620b43e487cb103a219c8d08e5d06c63a0c3c2838ca34318cc0f34e5b8d4a1b2434d87a11d3d358e31c863b0abd357e72e8e69236e085c1888e8e982b04442af4741902223e4415417b8b86006c0bd85c300361d04477c0d5063d21d643a8e5d11db04f417a85a70bd23a741718e8306c607da468c363066121d60578e69027a21d40ff91e690eb103474e82dd1cf2072c74b81e1015e06cc8db81871cd20bd42f28e990c661afc0f387ef903a1f2441582808fab1f24465860c82ab18dc74c40af827a475473c81551c46472c05741b191f6207a057c0af0362474a392c09b054d10a611484291cb919ee379865c886703fc1bc4429842608dc8e040af815e3a74206c5e905eb04f40ae4157865e20dc47c8850815f392c09e80af05ea3a5c0e3815685eb47a473982ed23aa39e41798e8f081a3a0c09b85f303320bd43c287811d323a7c2f286f30cba18bc31b863d1d36397411680871c36019472c88130f96207c0f6838503d10bd68ea8e79033217cc2e481551c461fbc308842710ea1c9447687c910220bd2206c13d23790bd68ea8e790b92055471181990be61fbc308842710ea1c9447887cf10f2183417b82f505e61c6c6b18d5f1ac21c3474983f9004a10cc214840d09ee22a43ea8895122247b433d8c150ca23a62386c3fb0bd6104233dc8db11861a942f985c9026e358c2f2865f0c5e18dc31e85a31d36397472d870d0d5e39643cc867b08ca120a43ac4cd099e3a4c1fd85eb08251fbe2e481551c4604f446687cb11de1c942678874866318f40fb40af9c96055471191d5015e061c0e38e970b9217cc3f784cd099e3a4c1fd85eb0826109c30888d10f9e215419847ef9c9604f43f78875a3423a4a3f7c0af038e3a5c2f985c9030e04dc0aa8e23004a1fbc352860d119623343e487cb10221fac230800901611fbe0aa8e23004a10041fc80af038e3a5c2f991d50b92061c09b87ef0f9220440b3833110a621543e587cf10ee23bc468840b0e4a21d43064331866239e243ac71b02aa358443a8e990c9e47b460a48758bca197431b863d1cb51fbe1fc85c910ea232c476840d0c1a1fbc39240af82aa388c8ea8e7902b23a4c1fc85d3004a133c8f78e970be606648f88725015e20443e488751196103430686a50fdf19343308e98815f39e40cc813708c200247118e79065e45fc42b80af0fa71f4c3f751f1833223bc3e58853065d47be09e81578bbe055a8f6c57109c947ae47c881ca3d304dc0aa8e2323aa39e404d870f05e20aac41b87c911da47a40ac8e930ba6133c39051e9a3aa39e417881370e1e0554711809b055620dc3e48851030e0cc68bf833082ab04f40aa91e79d3247962f2815ca3c7059c15491e1902623ec41c4155a3aa39e409e815d0bd23a740aa8e5d23c20b5c8ef51e19d3a04347418785040a306a8efc10d1d05055609e917b02aa0a240fa51dd8a4e476e2b884e2a3b31c4c15d51d7848207c28eac1c523a704f40aa4159827a17ac0ac51d18ba2008c0a951cf8c8e07da8e6c3631d05472e16e91c99d3a17a40ae51c79c4638dc72482d907ca39e28e2c63d0cc5470e11091c19d3646fe32181f4a37b0d748ddc2b70b520572733c5f10c1919962b685250b1d198633085a70cc9396609c802f045605a23fac90d0fe9392671b8e8305be388a720c14301fa03fc15d4e19805a17cc0b44e159c2a3904729821d1cb1385670a8e49042e390a70ac229042a399a709ce151c26396410c8e189c27088c10b8e129c2b399c70a822f1ca546e654d8bf5015630028dbce4b1cd2085472e4e9580ea46c272dce5b045a3a6c2178e949cb739742178e5aa36b06540c48e38a36715f429687c30b21389e8d98e27059a38f28d9c2d1059e38728d8c0fb024546562bf9194a35f3e242378f84a35b113c2228514a35719140fa51a9a3521b2c362911ca353426435e909aa34f1dec3bc85c288c317cc0b5445b88c213f422d51a587f613742f38414a34704f48d0c5eb02b9467e320863f0abd467607e801aa33714cc079519991721856480889e8c2718542cb8612a32f240445c447388ca11ca8cac41b0925464e3bb87a8a3231ddc38b82ba8d43190c0fc469f8d4216bc34f518f8682463629a80f286ef1ff4460891481eb07c40fa80ff0c8a191c2af40eb81ea1404075437586ee15741ba518b84c606128c4c1030249461e06080ab01c946161fc84ab095210228c1c6b10d5644fa8c0c0fb024945fe71180df1cf145f674d8e990d5a39a28bdc5bb0b4e05728bcc13904620d340f3517781420ae28bac135029d) (ReplayFast.packedGroup 6 0x20148d68e8311a248b4917d215029d48b60578e370baa48b474e48d1828602bc71b81fb041239744688e98a45b02bc71b92298b9a4722912c0af1c6e485601191bca35b050c0578e37026a0dfc10392191d3a1c4c90a91ad1d3217440a6814f1c92009c8bb80a11d2613748c780baa35b050c3899215015e38dc09a8d611aca1784911814b029e39242eb85cd22ee3a4c74b830907f613748d68412a44717840578e37004e008c7498e2307f6137420a5219826a1754170814c8917392c734848b10da20744088143015e38dc09a82ed24320c0c0b285ef0b2e16742fa8e8f0002001c0178e9b1c36488c0a781e9100e397447d864304ba20b40fc834904fe0eb435287930d35488e0a180af1c6e081c0fd8e831cba0d8c12e81f08917392c7348143015e38dc24582b5057216a42db87131d3a48940578e370baa0d2440e8135244e39741b18e8305c20534403880911f623d4416886904fe488c352865d1d31489e40e881103ce07942ce800702d1488e1a480af1c6e04d48d0838f9cba0d8c1c78e82891720747258e690286029405180a11c46122c91182b70b6e1c4c74e922703ee02bc71b813505ca20744088e5d241a079c0f485f5000e019474d81652452386a915c7591d3d48a66b28bf504ca3a3c1cc81251639489e0578e3703f607dc72e5223815e38dc9119225840e07ec3e55223869202bc71b8e23004604d40f38e5d06c63a0c72492210295122e0578e370142388c011881d1022392c73481350b3216740b38169000e00bc70d848b0692486c72e83631d06392410381512443202447a921f90d20e2290dc13503f60792245c62f015e38dc0508e230146029473481431aca0adc2d887170e2a1c4c74e82e524363a6424581db17362ebc0fb8e5d0c6a3a6c1328e8f07320494585521b8c5e18cc90d921d83f23972245c0af1c6e0b943178d611aca48740fc8e5d0c6a3a6c36c869d0916481a90ec0af1c6e04d43178d6503ee397431a81fb1d3607941328e8f069a0e641cd8e8307ce1e9c0928b54a43718cc3188e5d04ba3a6a90cc0af1c6e04d417683051c9606240b3521780220ad290ac30701460ae2909c18b238548462938514a4131c54903c75d0a29479e734819d23871d4c73c4e5b8ea63a723b4c04103051d86182813f0e261d1415c80110146060c375c6070a290a8609f80af1c6e3a0c72482c705c239cc74e830502af1c4c8bb40afa386397409e91e7015d05563b084ff0ed102be8e99207036639e40578e6902aa3a3c8e18e5d042e1bac741815705422fd40b78c0b05de39cc1c991ba82ab1bac7418e5b02aa481c8e981b702ae0a840578c1907ba1c248f2c5e505e9396e90391d3036e3a5c0ab82a1015e39a409e8bf504c23a6c35991e4801707a400585a2919f20bc432c8f5119d1f2631b865c82ab481c8e18e5d015e39a410d8e9b0c06084c8e981b71d2e1afc0aa8e5a820b041400d46eb815e39a4903837f238639740ab82a1027a1bac739834f181a0dd41d883b324222fd2375c0af1cd2474c90381b71d2e470c72e813902ae061c15092091d1e085c1a681e7103a10343e48e9d1056219446585c904fe0e2c35986bf1d363a642f286370dd5482690391c31cba055c15080af1cd204f490483112423086c10c8e9b1c36180c01d918aa40f474c90381cb1d2e02bc734818702ae470c72e8e4b236e17cc908920d0f9220ac13f86b31d361afc74c86370bca1a9432e5211a386397409e91e78c66479a907c5df05e9483609c8811103a05a4905c00703d148265fa83b9076646ea903c0af02bb474c09e815d03b9481674d82651c3547f631a8e9aa3c7095401d81f50b5e06128e1c13d238605762ef815ca387470c8fe815723a60a840578e691d2e077412b8e9b0d6630643e28706a387055c8e982a1015e04f48e18e4b036e07d431e864322fa478a901c13705e20aa28fdc21323f200bc74791fb02d148063898e9ca3fb474c0e58e97015e39a48fe8e9b0d66055c150813d23cb30648f28702a3fb474c0e58e970366392c2f9813702ae061c0578e690c8647f470d802f043e05a440887c9105609fc35286bf1d3247fe2f2865ca3fb190c09e825d03e9470e0ab82a1015e39a409e91c317e9478e3818c189ccf3a741c7c785071d219e09b821302ce05a417c802f1d1e096470d4157a3a6061c15080af1cd204f417a85a70bbe17942f48e971d323a740ff820b1cba3a0c0fa81f704260d24433835f1ce63a3c09d870f02ae39e40d98e4b0be60be48f14157815e39a417a85e51d32082c74181ff1cba169c09e81f706be3a3c4338e73069207d42f48e9d23a6061c1508e6705de055a8fdc5f504b63a6a8fcc213026e0bcc0b381650bea00bc74d825d1c3547de2f886b30c19399e09d870f23ee0aa2375c7810cba3a7c35286db0dd63a6c7338e96a3ef0bbc1788e8f04a6392a8fac741050947ce08588f39ac6198a3f9c4cd099e47a474947d791f220da3e9c7d70fe51c8e39180b10fa623ca8f8c2611d1d47b62fe8183007e01043ab87470a2947a61fd8414a3ab1e8434d48d78bee18b243cc8e111e1195e32b827f10ea235a3e7c8790f9e23c439048ed8076060243ac8fb10590e360bf85af03f1056e09e815a8543474c476838d069204f41508e7910ea39cc2068e9d05ba4752150c40d1d3a0a848f48e728543)) (q (ReplayFast.packedGroup 6 0x5a42cb859d029a4904724522d826a204440988f911f6201440f814d0b32392290cc14d2432052c2e88e9d24463a620abc1571d3921ae470886aa41b0284904c143056947c6005832f1cf145e6197880711f6214a724c065045607a23b0c00b1cf202bc71b82d307110eb611685f524190eae31780af1c6e04d40f581e9069a084c747831124710e4639b85310c561d921b2c74d1d2d02c60578e37047e09047258e8f031647e2005c7611aca02c41818391060e002c8c483eb1d3e0ce41b28e83060a392c74782ed0692050c2148e491cba45e43e5881f11f621bc1d583ad023a1e5470d82511d3545e654d8b1b025a300c2b785929c93050c05883051c960c0c74784290ec235941c88307001646241f58e9f06120dcc3d39179023a386c12192011812190c724517996362cc41228e498f2a3a6a3b0c00b06ca1d8474147cb815e38dc100813522f2079474d806504a2386a1c7c59d02d90d9e08e83aa86cb02c41828e4b06063a3c1c882b10692002c0578e37026a48b41b1836706ca3974114838f0f963a648d0882111ea202408680af1c6e04d4711802323a20b940a78e9d031e47223e5c10d015e38dc6b08d651c4648c40118e9d05ca48221c7c0b106063a3c1828e4b07220d8c72e822900160d941b382b1060e02bc71b8d611aca080c74c810d1c4648c474e82e51d1e359404386612312386c149923e81630e440578e371c923a64058820d04061f2a058ce491d3202c491d8e9d015e38dc1c780231c46043474191f10f0a306a1c7c0b124763a740578e37071e47c491e438f9c923a640578e37016248ec74e85d507220d2409a8153101223d4434838f100a23e440e8e491d3202bc71b83910692002c09a92478c6607ac922c0652487021c70d5241a3d6201291dc1430e260ae291ac1430e2e0ae243dc8b510f5480612181f4a3e3050c0578e3705c2480415c42a18cb616942f0869b1d3a1e8415051ed8bb2196a733d1cb1009392605887ed82860ae43c1c5a90b6e198a058c3910016050c0578e371ac2359400880a5014602841598e2301621e0c741836306ba0d9c72e8e8f040647b474c92311d3a021c33091891c360a4c08e82e516651e0e0058761828602bc71b8201041a397420ace990c7a07d41498660816302bc0508e2307220acc04c80190ec239243c18e9901623a742f080af1c6e008c09a91f0816302bc71b8023026a17540a9880b11c21fb420a80b08f07028405787611c923a0c7118391069238dc09a91d1101223d44348e67014202bc3b08e491c6e04d471191d1101223d44348e8307220d243a78e9f0f060e2a3b0c0af1c6e0284711802307220acc05280110692002c0a181351ac23594916836306ba0d9c72e8e8f23da48241728e9d24623a648d0882111ea20240a781870ea61d5474b8761031e392a918c5e10e5615c42af863b0cc548260578e37026a054c40288f9103a079c0f2863500ca3a6c70d825117e9105626684cf1d26178c20a51ed842608a472581b902f91c8e0dc8182872347b400583e507d63a7c19d8e83028602bc71b82b7056a1c2c389809901423a747118e490baa1e0401183910e4547c639584cd01621fb4470880b245a054a8f6c00b028602bc71b88c31cba08048f648c3918647b61f28e82918702bc71b820d118546b6100820d1cba230e1988e98891700bc0b64391899e3a4c0578e37026a17540118153101223d4434848b0bc63a643c283908917133c74984cd00321052205c41f00350a863c08e9e844b0fe4267840a801739a40578e37001606247258187060a050c0d08e970bfa060c01f8041002235846b292090571002e7348143015e38dc09a848b060a48d41a4822504260a8472e81fb235a47b48f881831d0607049168e9724621c2c3898e9d2476201447c881d1186486c00580651d36098c70d523b815e38dc09a923b029948c60578e3703f6084c0a1813522ee490c7118e9b0046098c0a78e1b100a019447c881d03c947b60578e370b62180c2fe8e9b1d2e173492151ad869200ec9208e1b0e2646b474e42a19cd2122c91a822504260c140a180af1c6e35846b2825706c63a6c741820724621acc35b8e971d3e07048f6422586920c140a180af1c6e0a84920817d030a07043018e971d36173435992431cba0d8c1b58e831d1e081c1129230a487050c0578e37026a07ec10d863503ce208447a8809029e008c8bb8e22a4830c140a1801105710dc6032921a85430d2418281431aca16c438981851d3a00fc01d8e1b235a39741b1836b06e20a84747812b044648fe08e8b32a35b02bc71b85d5026a08640fd806503ca208447a8809235a053491ece8324770b948de5217a42e061291cc1430b5e16dc0c28011057948d6734848b060a07e40a180af1c6e04d491a8e5d03f60adc15a871301423a74711802305ca052c91bc80711f620b413e400b8c6a17c400551f1815e38dc0fd8305028646b440288f9103a47c40328e1b2316097c74d8e8f22f318d48bc523589160c14919c143056e16dc0fb5231a35a4876403887504fd47c60578e37040e04d40f4921b0c6a0d348f88e9a83f3084c0a181f9030a004401d82bd1c3616dc10c921c83f3084c2d7860303f23a6c10d8e5c891739a40a18e4b0916084c8db8221043a3a6c747864306d607e2245ce69015e38dc09a848b11f2) (ReplayFast.packedGroup 6 0x204447c88050162081c1048e831d320d7c19840b1801639cc0578e37045e0b1c1608e8307b239e2005c0af1c6e04d40058e79016239a40ce81eb24821f2c1d5880511f220440fc8e4b056a1d8474787f31cba09648fd8e1a8fe71d8474782b503f2392c0f592410f960eac40288f9001639e40578e37016239a40ce83ad1c9248123b0c2b5042607e472581eb24821f2c1d5880511f22074408800b1cf202bc71b80b11cd2067409a82f323f2059c0b28e5d0b3a482a15ac00b1cf202bc71b80b11cd206740fc81d7056a46dc0f59241173507e60058e79015e38dc0588e69033a07ac3b082ed03f21f2c920923707551f2e0588e69015e38dc10388d11d051d860058e79016239a40f59241015e38dc0ce8143026a1f2c10987611cba095c1988e9922fa1744104827f054205323b0c00b1cf202c473481eb248202bc71b819d0ec11f2e0058e79016239a40f59241015e38dc0ce82b51cba1d860fd917907550ad60f582b4854321d440341eb801639e40578e37016239a41a481eb1cba0d8c74182d3040e488415044158bfa49420f5c00b1cf202c473481eb1d1e02bc71b819d03f6085c20a8e83246e0a8220ac1eb1d1e02c47348217015e38dc0fd800b1cf20d240ce8135082a0eac402880711f223ec40e882d234209fc74c86a50cc110560588e69015e38dc0fd800b1cf2067409a82d905b6388c74e9225082a053c40288f9103a46840f38e990c5e1c862f08662882b02bc2148e368757002c73c80af1c6e02c4734819d045d0a860058e79015e38dc0588e69033a0b4c90c41eb8692002c73c80af1c6e02c4734819d026a0dac1ae8e5d1d0607ec1699219100a23e440e81eb1d36086c31a81e683d7002c73c80af1c6e02c4734819d1d060b4c72e81fb2432201447c813503d6084c13092271c9507ae0058e79015e38dc74182d3016239a472e81fb033a486440488f510d20e2c40388fb119a201447c881d03d618bc2cc859d0c663a64150800b1cf202bc71b80b11cd2067435286d90c1a3a5a0f5c0b11cd202bc71b8e5d03f6050c09a81eb03ce01948db8d5f24a50796357860c816302c40a181e5075646b420a43ab8162050c0f291d71cba0eac20ac3db1d050eae39081e52482486440288f9103a02c41d5824d849e47f412643ab810e105474c872103ca490490c880511f220740588143015e38dc09a8e1b00ca39247258311075648c474d86030dbe061400882bd0b52197a20ac72103ca490490c880511f220740588633082a09360578e37026a084c12681e900ca386a20ad2430c661c840f292412432201447c881d0162050c0578e37026a019472481e91c9608cc1888e9b0c06485a0f2c7210162002c73c80af1c6e04d41a4836b06ba397474182d30402486440288f9103a07949238e9883cb02c41b58e5d015e38dc1ae8e8304020d240058e7905a61c8490c880511f2207409a8415248a0792390c0b1001639e40578e3703160694725923f1d2d1056058836b1cba021c70d82331d361b7c33041578c7a07d2058c0b102ae050c0578e370e4239741b18e83041a1052390c0b102ae02bc71b82010e41055e058800b1cf202bc71b815705a61c861c98e828713084c11f87cb1cb9055e058815706923a3c0058e79028602bc71b8d65072603fc741838910d223d4404822f031606947258e97062648b470d812b023a2c720abc0b10e42061c1a48157045e20241c988f5243e3a0a0abc00b1cf2050c05781571c6d1c86390800b1cf2050c0578e3702ae2e12390c00b1cf2050c0578e371ac235940c581a51c963a5c2fe817f03060a440088041007e0ae42d487150c5a1c2e29885148853175c1b3d1a51d2508be0578e37026a48640a592251d05055e16c82db02ae388a058ce8f016208bc7419241030e050c8d69219101223d443483671cba0d343b0436785120ad60a181f0845f3a3c0058e79248202c41178e97030e02bc71b85cd06ce201c47d8853065e0bb440588e111e249040a182b7056a16a4385871301423a7471187f30e410d9e0578e37026a48540a8422f830e49040058e79028602bc71b81bd1c960bcc214885123e102c69278e8f001639e40a180af1c6e04d4058818b034a49247258e971cba48b470d822f00ca25dc74191ad069a2a840f28329103e23ec437836692ef002c73c80af1c6e069474b924b118b3a64377c6ef0cc102c692792411d1e002c0a180b11cba23147418a85021a45fa462d1ad069a2e22058c00b1cf2050c46280b103e123160a191cf249e490400580af1c6e204c47d88c5150a45fc05091cd05763a742db870b0e2e1c542ea81f312ee02bc71b81351aca08fc12182451c963a6c24885f5176a1eb42d1866f177d49260058e79028602bc71b818b2492392a929c6031c36494601d8184a35b02bc8d68e36a49f002c0a180eb01420ad4926c0cb231d214609a885110aa23e447088111016059c0b2859700020542925c0af1c6e49040058e79028604d40c58e4b245a386c92592491cba18cc032822f03d2208447a880923a347448de524b815e38dc1018e5d249308fc0f85241801639e40578e3705b20b6c71191cd1d3948fe0a183110bfa06f4123817ea39b050c8e643ad8c6a0eb291ece9b1c3648c631a823300ca07a2916c2490bfa06f44765219815e38dc09a92189c9300bc1158135245a))) (q (q (ReplayFast.packedGroup 6 0x1c73480af1c6e2024117824383421d6474b41f9800e39a4109800b1ce602bc71b82c1033a09f4150822e800707dc0038e69000a3a3c109800b1ce602bc71b8003059e3a740fc882b11f2207443683711cba095c74d8795023a0eba001c1f7000e39a40028e8f0426002c73980af1c6e04d41218e9b04ae3974032921b1042207c47a88fb101220ec41681f91d3a1754387815300060ab2121c1350d6e1e54141882f105623d447c88091076236c121815300060ab42d0859f0ced090e2cb85990ced07e60038e69042602bc71b827d034247220fbc0051d1e002c73983511cba07dc12b814106963a0c1a480071cd2084c0578e3706623a648be820903f2201c47d882d04fe39a40578e3702820cc474c820922fa06741218e7918320f9c38241f9800e39a40578e37000a3a3c0058e7306a239740a0834906623a64104834b1d0604d40fc91d1048739a40578e3703423a5c0ce8e79001639cc1678e5a83f3001c73480af1c6e0014747800b1ce60d4472e814106920cc474c82090ba20d2c7418135245d07de0028e8f001639cc1a88e5d02820d240038e69042602bc71b81351c960be40c481f71c36097474d85f502ce204447c880506623a642e8820903f107de003800b1ce6001474783511cba0d2403381ed84de02c6321800d828207da003c0051d1e084c0058e73015e38dc09a80b11d3a0b3c2ea870f000e0d241a88e5d0282090c11f82451c36392c74d802f05f217d40b68811102623e447d880510720aac001815302a2062c4618e78800f002c73980b11d3a1c3c0578e370baa0b3c0028e8f042604d46b08d65049e39740038e4b027e092c12482471d36386c03281ed104223d441d88c705520ab417682ef001a39e42d185ef0be21c8c74b8041007e1d2c9034007849e39740058e7301623a7438780af1c6e0b3c0028e8f042604d417c82a9107a238440b882304ca386c1288e9b0c6a17d4003426580ca00bc1c781ec849f002c73980b11d3a1c3c0578e37059e00147478213026a090c11f82451c36392c74d82f9005e17d415491e102d902c60578e37049e02c42e68e970ba223120a4c59b0b2e04d440a883b02ce0524154424f8c5e16741278e9b04ca3a641b2c5e1056b1b7c32e424f8c5e18c474c85e105221972123c23f049647f472e40b1800a3a3c0058e73048e02c417c82ef1c9639e41258e9b0be24722058c0051d1e084c0058e73015e38dc09a80b11d36091412582511cba392c70d83510be600bc0328e9703da208447a881524260592058c59f000a3a3c109800b1ce602bc71b81350bea17c47258e97047e092472e8e1b06a201940f6882111ea20ec05882a8848f091c74c8265049e3a6a132c0051d1e084c0058e73015e38dc09a82450496094472e8e4b1c360ad417c802f10421f340b6424f848e3a640028e8f0426002c73980af1c6e04d412788fb100e207c41c82b51cba090c11f8e1b1c9600bc17c816d102a23d446f82651d3e0d941a583e91d050d960058e73000a3a3c11f8e4b05f202bc71b813506ca083474183670e4a46f21b3c0af021a471a1b2c23f1c960e240058e73015e38dc160818b045d0ad609a835104064682127c2471d320014747821311ba093c74f82658f2a1aa433b424f86ca23341238e990d4e02bc71b874f0c1a069473c4247800a3a3c109800b1ce602bc71b8135244617843778e97048e3a0c1278e5d06a20ad4725824b04923a6c70d806503da208440f88f511f6202446e83671d3e09940d283898e9e39e21b3c7950d5e19da132c00b1ce602bc71b813504c90ad60028e8f001639cc3778e972446091c7418213015e38dc09a82f9031e059c40888f9100a09961328150849f00147478213001639cc0578e37026a090c11f82450c7a386c7258e9b0cba00bc17c818f0d4a1bcc2308e9f049b20543ca88f511be19da123c0051d1e002c73980af1c6e04d4163824704023974121823f1c36392c01782f9031e11847338150848f002c73980af1c6e0b1c0028e8f0696084c09a8153100a23e4408881d03ce0e2472e8e4b04860be42458e1a81630b048e1400782da001c0f64005815e38dc058824d1cba00140fd82031cd23a641238e4b031e1bbc74b424d816202bc71b824104a639a40c48e4a800b02c40578e37026a001447a8821049a39a40c48e4b04c2097c91e40058162002c73980af1c6e202446382b506ce091c1278e4b1d36062c0c786350bea39e474b8e5b026a0b3c387800502a50d9e15a883b101202c40578e371cd206740d08e791d2e002c73980af1c6e04d43a98e9d059e1c3c0a9800300460ab4711834f23bd0ad641d80b1001639cc0578e37026a166c2ea85cd02923a7474b82b51c46026c156834f1d060f6c8f342b5815e38dc2ea84291d3902c60058e73015e38dc09a80b11c96091c129826104be39a472e8e9b1c3607ec918882111ea202411782cf05823a7473c922903f3002c73980af1c6e08bc1678e9d059a388c09a814f004e0d9a0f5c135101220540a7800102c902c605881eb1d0502c60588e5d001639cc0578e37058e08040fc41eb801639cc0578e3703d607e4132c2cd237907e60588e5d015e38dc1178e49100a386c47c8265075a3a6a0f5c0b11cba02bc71b81fb07b639a2002c0050b4502c60058e73015e38dc0a0824104b639a474d85f510ce) (ReplayFast.packedGroup 6 0x1eec3f8425184a22024583425190ea0e5401c8b990e6616041c487bd08c21e9c3d583f107e62e242ae833b024e2e1c1288397170521d64048b0700722e643998581071225b43de846107862e243d383f10e220cec5cb8b87170a0adc1c1829f21b5202601c8b990e660e2438d87bd08c22e245cb812d150214d41a2876707e20fdc2ed8b85077a0a6c1c18b87172a0a7c40487b70e264392437c67d0d06170a434c53501dd00e601c8b9690cf19ac3cd483d864e0bfa41cc0f300621ff201cc71b00722e2441c8b910cca2e4c3d987710ad220f43c58383170921462c183bb01a6049241ec71b00722e2441c8b910cca2e4c3d985190ad2130c3b88579071223fc4838901118222e448788a30b1a135426880a9107a2c1c317812d170e2a04427c33b071f14d41c7483d892e160c07d81150a922e34201849b17162e3c03e841b091d20e62b88529071225b44b78665172620e4540881501720d1441dc0fd107603ba41cc57112da25bc0968b070b0603ec08a80b700361fce0688e948ed321cc427446d8a6218943b340398ed22e443328b930a3200e458384c30e3625b44b787f3025a2a0429a8345107a02a426a883908da227a41ec0ef018a20ee064801a907300e45838665172604b454083450a6a1da41c4896d172e1db43d9862f170e0ec439b80cb07da0c6c079831f051e1c4c01a81810b4a1caa332c57d0a5a199241bc8b71047243448548218c4a1c2240fc1030b0646241bc80cd01a60ae201cc1030b0625b44b783b5024e462401c881d819a006a3b4c57101fe1c9c1c4896d0ed22c1c2c183b5024e462406680d305720de41ba877b2402205e1f9874f07d91da61c48769102b02e408a47698ae61da45c9462f8af21cbc1d387988b3307bc2e145738afa1662278c6250e0d0e261c48b91172e2e1439487270a520dfc38d84f10b0614342be85810a1615cc2bf8b0717262e645c785650f661db43c588ff11fa2404486890f10b20e4c5c480f9074220241ab879b170e0a7433a833b06360ee45c145998a5215b431744f18b322c1c2bd8389172215c45cb8b850e521c9c294837f0e3625b44b783930cca2e245c9876f01f215944048b87102a2e643d983a10f1623fc47e8901121a1fdc45c890f115e1e6c3cc866709ea13ac278811f0b1a150c033847f092e118c2488b8e902b0cec39b87270a521ef41de87670f4e1eac2fb855d06e120262b280f90ede25b44b7829f07320d5c42c890d11fa1e2c09687af0f661edc5408b99172a0d1439983ab0ecd16661c48b910ae22e5c5c287270a521c6c4b680fb1012144c06380cd01a62a0415c8b87064e0e4c3328b8917260a7c2cc881517321ecc1cd90ef07ce433a40acb85053e2e5c393896d12de1ef43d583710d061a545ca8b830f6e20461cb90ee90130e245c885290e3646042cc8665172516661ca8b9706fe15d42b2839307760f0c5c48b8717321dbc3d9872f0b321e2a3fec0b300351fce2b48b968fe315bc2c847cb8836117a375c90111fd0e261c48b9707262e245c2837f0e361f2c29a852d15022e4c0968b0701f61baa1c4cb9707262e243b78569170a130c1bf871b0b0615f42c08b0717262e641c485190f662a043c580ab1206166c26a47cb972e0e4c5c48b8506fe1c6c3328b930ec22c1c1c48769825a2a023b0c665172614643b78569098603ec3758a81068a031c8c080ef078602a45cc84d50f661c96450878b11ee240a375c5190ede15a426180ab09aa228c4608843120e1e2c3d98b99078604940698b87064e0ba614f82e88ccb15bc317c7c70b21181e22085a1913e2404440459d8a6a0d14214459b91ee22821e3c3c701a646222ccc799091723fc236c901121d11863bb87330b021ef41db87a68853031c07743ada32e23fa1d5c7330b02185c2e187750cfa1e921c4c34506fe14d438d839317120eac5cc873307110eae3b78519098615942bd83a10f661e2c47f89071202230448788a30f32135439780a9170e0e3e06580ee87130e4c5c4876f01f22e1428c84cd09860dfc2b2857b0e3616043de87670bb61cac3b987a7072a0ef45c3829f06ae2164430890d1182227447e88b309a21e3c2a1846d17190dc62628729233e170a1b3c8c10ff90ab6065873f06350a0e3b6878a84cb031c8c4424f8afa1992124c5290ec5053e013814e848f095c8df42438096204447c87d8845f190c34d41f98eee1cfc3d341f78b9218320f5d23b0e2600642e141e7827e181c3b440a58e6a1baa04dc5b70b76029415d40078b7616bc01a81808007002c73980af1c6e04d40038e6903ee000c0fd8209040e397474c8e830c7a04347118023059a026c0f381eb02a2201447c8837055a1c3c3908e9c83d7001c73480af1c6e000c1048e9903f6397431e85c50cc5079e0038e69015e38dc00182091d32068474b81fb1cba052631e85d90cc5001646087f0800707dc0038e69000a3a3c109800b1ce602bc71b813503f239e40018e1b0292392c13182551d36397431a81e7103e23ec416827d0506068435b922b1d2d052617c818904fa20bc47a814903d5000e0038e69000a3a3c109800b1ce602bc71b81350006392c17c8189005e09f43a08164800707e473c800b1ce602bc71b80031d3e090c47a822f059e1d3c74e424383f239e40018e9f000e39a410980af1c6e20bc121827c845f)) (q (ReplayFast.packedGroup 6 0x50412347f38b061fca8d8c583236147660a191d8a35705048d551938b02464a8c8c14323211a860a086a088270fec209471989921c62053c4cb014d060e09f8182830b04fc0c241f1828207c22c9c57d0b25163e2be858e830304fc0c0417f827e05fa0bec13f02f9139626284e489c31314270446987fe11a2207c3fb081d10461fd8410891f15fc24745958afa1652212c3fd084907ce0a081f283eb05040fa44918afe1242246c57f0919124e2bf8492892b15fc24a47ad8b021eb23d2c5810f491ea62c087a89c6f02bc71b4e73801639ca15dc14305750af60a182bc8573050c15c42b782860ada8bbc14322ed04a62c181288247160c09141258b0604923d3c5810f4d1eae2c087aa91871ce4461433182820cc28efc13f2459473e0a091cea3bb006c3fe80c501d9219e2b78866a3b71ebc3f8412b8b0604aa8c0c583230147462c187f3010a006c06691b0a39312a4326916aa38f004405d51c38c4a1d7a8dec07b02060f2c093c583024d46de2b88115235b02dc00d51a18a2603ba8cdc57f083614528cbc0ef01d6144c02187650c1211028c7c2dd05ca3e828c4c0ef01e602d45ca517f889214528bec907111b230444651799146241a8adc5a1087944960b08fea910723dc4415037818e017c0764e9f89323142485c90d0af2242c3cc4e9d8ee215e41cd872f0f313a6e39b83410ecd219e2be886689a7130c26945918afa164274cc419087d1f463998762801f003c45a87d083f316040fc48df8836237a451c8c111453a5e2be852f0b212246486889097fb19ac5fe41578282055a72ec3a51cb938560228e149d2b1d7c46183aa91d323ac4744e938a023a3e28987629d071cd430b875e9cf33ffc81582cf1eb539a628a875f0c4a1092132c58304c9399e2c191889cbb058418048298966465218cc8eb10510c5e18b85130631396e1c1878a9acb02e4065852b01dd2e662a5854d06f10f1e2c183c6879301dc04b41f9879207e25cbc05f23352e56029801a97270a6c1fb4b918b0603ec09187f3011a1ff40764b8f81f22e2a5c6c4c523b92e2e17f8b8986ae212442dc90110b52e1e261840309a12e163b6862e908f243442348398ade03ec2c180c70a5e46048d8859107ba0f8441c8114902b15c440a4b838d222a02583c419114f243445384f695031ce439e85c292ef160446e83c30a261e9a4b6c4c523b5231e489889791d6225a433c4bf0b25212e82783e5042a422a3b0c583079e462201cc0390cca2e4a2ccd1a70b310e3e2bc83a910cd0e261d8839307d900e601c8b970aca1f145ca87af10961d845cc8579118e2e1c4688b07025a2a04065918f071e017c05c8b8b170a2e4447f871d1176166c1c448d181f62142463c039172e15943b08b990eda1f145ca87af0af2231c5838b8311a2242c298890d171622dc47f48c780722e5c2b2876117321db43e28b950f5e212c2bc812d0c5e2a04485890d113a22dc47f8b8b00be231c07548ff8a3e12ac2c648d180722e5c2b2876117321db43e28b950f5e15e45c1890b121a227445b88d1150214842c684a9171923465cb85651096031c07788c781720e244638b848b330f141bc837b0562166201cc8d1160e23fc3328b93109600e44b6812d150214d43b185130e6e1cd439880ef01e62e1c05c8053170a45dc5c88183172e1c74892903705e243e2468c6651726396c54085210ec22e6407d8851170e1cbc2c188ff109615e401c88d10ec6140429485311abe46c48c08b9117162e2403e83950ac21dc45c78799093e25da468c6651726396c54085210b0623fc01c884b02aa1d845cc85790a2635948d8890b00fa24345c788b7172e15942c684a3093e234272dc0fb10a22e1c47f884b007225b429a80c70ec603bc6af873101722e245c2917717220a7c5cb871d21f11fc62be852d0fe1392e25c84929c931cdc3b14b838b0615e439787990f2e0e541cd83a50cd22e245c18b8f020602040934d658ec22e642bc872d0e6e35845c38b890ee20e6c3cc4d5f8b06357a6b0c50b0a26357e1da91888fff21cc3ff4bb580be18b2425c76117320d1419d8a81170e19945c9884b0f5e1f141f08b95172e1db42b285210e5e15e40968b070b0603ec093807b00fa2e0c5c783a509461e644bbc8370b19212e3328b9306762e1c1a28a810ec22e640968b070b0603ec4258395074a049c03d8b8290971d845cc8039067623fc3328b93068a2a040968b07172e1db45c380c10e5e2e1419185790f32244447b884b05fe0a7c5c483b5072644b4165915a92df0b847cf48ff8cca2e4c3b08b990f662e5a478c8f71095231e38e8b908ec300e439987bd0ec21d8c28085350a5a2a045c98809118d237e344848c9013160440447618f7a1ccc2c08039068a2a043b0875f0a0214b45c9812d160e20261e187a70aba04923b0cb85068a2a043ae86650ec2231c5c9476188c22e243de87330b0200e44b6896f078620245c88b9707061c743b048dd8b020f0c8c048d1972a18945c548c7825a2c1a462c7750ee6170a461c4c90ee61c6245fc233215922862c08777079e1eb2271c4c509c5137e26284de913f230445f48818c6e21d636c91ec901313142c087a70f56152c3ba87730bee137c2ee85c2875718741d54389815202e45c884c30a321352128c6910d2a170a01cc039173216041288b930a5a) (q (ReplayFast.packedGroup 6 0x4c9e3b7878aa64b1fcc980801a97071e9c5c187a8a64712cc3448706a6430e4c1f9531f80fa4c768e88096a637018404b53198c1e4c5e459880ea62b128c4855313876a0fca988c07b0d414c3e3b8890aa61b0ed40818378a617025c25e840ea613040c0935307884601e4247530584123db2981cb4909362d2a969c06125a54c0608080cd02494bfe16582fea4f749ec1fc518b8202462a97ec1fb21114bee0668d5ea5f303ec08a484383f63c02174c4d510860ba297bc60f00964bd63f088d2a5e71ddc6b087a6a5e3119424252ef85720de240ec0d110394ba603d81268b2712dc2c947c18f824ba2976c3b304dd4bae1df807b02514ba62a68591246f13fc28088088a9b15342a583c3246e4b9e1e187a6960f15dc58352e58ede19343c640818102049a971c0fd08d2157a970c29f07320e0c86d47fb80da1fec08f52df81fa045296ec0ff0726045296dc39703c641da96cc6550f194b5e42192b2a5ab0e5c0f1904ea5a718a425e845aa5a32d94572812d1a3d4b3e0fd8209040e41aa966c201040642aa965c09d01ad4b2603f8096a58f23c44888e9c8bf7159c26a45f98bf617e428a52b78ac21352174c38105d104e609c81fb029d453e1008207209125be8a792b712de439295bc2cb059e3efa8a7cfdb256e453a485c90b0b191da63b488a4a58b04b456944d38806134a961d17905054b060968b52a57f227c2c652bd8e2a45da95dc71322ed4ae61bc91ab06e94ade16390f8a56b1da448b48439146210a959c38305d14ac60558f24836306c441652af8d161eaa956c48b0af54aae19d87372541242e48588b6a55314c43128456a54f17f40c242b185621caa724c33b1c914a962558c4aa3ff18f48ff47fb8ff6121a951c3ff0abd4a863e2846ca53f0a441d983eea53b1a24246529b8e3a396a94cc3c10d2e1eaa94bc5f711894a560ba801aa5270cec948c7a70f564a243b387750ee617dc2ed85c2a4570e7c915523d815648f2947c16f03b14a362f0928b8c6e170a944c7bd0fa1396e3b78e5aa50f1ddc1bc468f8d1e316a942c62b0ecd4a0e0f7837aa5030ef446287a6a4ff067c850527da4fa2aa42908c62a4fb147428c8aaaa4f721f440752798a5e49d2349c62702a91a3e349868f0b8549de2f18410a4eb15bc2c8527381862e1439788a9122124261ab886390c62422938d24301d949be3bb87aca4db143c22f526b88361232934c0cb01e5499e02f80eaa4cb1a243d252638a6a0d1c8d0925ea4c31064725525f8a6a189c1a38766a427158428c84a50806484a92ec07900350aae01d82aaa4b70d1c92cc05d01d5495e3f987fca4ab1ccc3d2525380ba03ca38cc2b10e3149463979204a49f188c2e145eb8bd647a2925c0c72361492628980f2a48f225c45e52458a7e11da921c0c923b92e460638b908c0f100c2b3860709a54906060832701c948fe8bc8786a47b185426a52378a260492918c56901561c7426a522f879e48b63bb87a68ff7225c3fd522b8cd61e6a913d22702a948a63b68796a44f182421f52258a1e1d9a911c53f0f2d4886233867f0919487e3bd91e68b43040c095444188821684268521b95021e9290cc41b091d1f0e29687c30b29485e31b866291eb035447a5199a332134290ac487118e1e6a909c4d30c2a22e42c6520b8fe6482a8adc5670806456c269409f813e048a905c089240f20748d852058eda15ea900c5310c56386670c845ca3c7138427191bf8bce10428dac52d231f15bc2c742a1a2ea0a84143518b819a029a8c4c8a71139003e00785a2a30f1cfc3d34e5d8bba1042477c17311dd392e23284809c33143c3b2490d8a52055426f86230821240633583a50f390e3e3b6838e91f7177420948f980c6035401bc0370a2923de2f085e30ebe143c22b48f5819e006a475c49d0c9a11c42408891110d0dc6393837091c714ac8c440f5828203d2470c72f1cb90eae3dc83aa83d7050c0f548df8a3a461a46dc2e3231d235625988de919315fc725414f8bae053a1c6c141071923060a091e28e4704fc39148b5828246fa439c6390cb91e660c991b48813066c70c4165826e0592155c13f231504ee09d82aa855304ec15442a782760a9a0b4c13702d105b609b816c82cf04dc0b341e9827207a21fcc3f90811053609a814c82a704d40a944838aee120a26ac4c309a9134626184d08b1b15d42c6457b8af21e6208fc57b023d1e6e2bc879a8f2f15e43cb479f8af21e7a243c577090d12062bb8480890b15dc2424151826a05420a5c1350295209e439882690c721cc431484590e621122a1c8c10a8522b646088ac910b230444247dd91ea1f7243bc8fb10ed1fae47d87ea900f23ec403488b91d6222a412c8eb104922a647b88a8908323dc42048ab920222aa444c901111120fe480883e915f24344574859921a2162438c87111c522ce43888d4913721c444d487d90e221f244cc8b51131200e45a88028fd322d43f447e1916a1f8242ac8e110a922c647c88da90db23e443647e591f21f922d1c8c90b45150e4598542915f22bc2a148ab9162150a27bc8ab09ed22a645484f6915b22b427b51fd8be605ae09b816a91ff15d447f51fb8e26028c18382b8a3f303ec06381248f3b15e43ce4e9b8a6a3a6a81bc533206d105609f8414a3e304e491851e7828248021c8c33f072123b609f88ec848f) (ReplayFast.packedGroup 6 0x281400c8a5d0e5602ec38e92b0a7f70ecc1f950018f5e0fd480083c127f329a49fbc7b114cd400600c801513ba299c3d88a6908c20ef451881f3057a28740c29001053e28129fac2772089400653386a50cb6292c326908d20a6085480053f3892a29529f8c7b924a94e9e3e4865b0c721e9291fc5190b1915062b4923f09a9104e26e841286ab0f34916435386aa15041a9524f8c36493a3c8c5f70c7e170a3c4c7890a721e426eac64f0da536e632193a69b5f0e9c1d08c1e9b2b36bc6ca8db9040e36126cac1fd1b2936be6ea8d89040236ba9f7c15707660cc29f6cb2f155e47860968c6c9bbb47849f68207041a37729f6cd890416366a9f5c5e323d11a1e34386810b8527864f089e30b854fa67088e01041a368a6adc14302820df2204cd891bba080c6d74137826e10226abcd571ab54f9e2d781f4a7cb4c5c30653e3828200342dc801a9b2b07ec6ca51e19bee37541048d9482db47840b653e186164f7e2fe817ea7b3177c0e6815a9adb070c6b64de9a7b236446ae81a71bd1365e3f0880c9acf16bc32f4d579aae359c0cf8d969aaf06846ab4dd787720fb26adcd891ab6069c6eb51f18bfa060a6d4c80523d647c26c0cd6f1ba236240c58da69adf35bc6c0819d1b5135be0c881891b2135b62fe8633806a060a0f4c63303d1355e0d68d569ad3180c0bf4d55830e35b46b481a5034635bc9e98d54a7bb00ec0be53dba7b633025a0cb410cd22ce29edc7b30f6232e232cc6310cb14f669ec81af0346365a9eccd67034a355a748ce9127ba4f6c6e8818b03464f629eece91030e36246c88191035236049e98d56a7b7061c0c4819d033e36a49e98d5ca7b3061c7488da727a6356a9ebc03503014f5601a817ca7a700d49e8c5fd03012e8e2bf858117462eac2bf8581174619b45f34ba38cd619a45d153cf8afe16045f88ba70cea2f8a586cb0d16320e8c5e24b0d87520e9458653cd96122e940968a828e3f1754387871ea79700b49dd53c98c0606029e3c02d02d54c662e686b30be24c640a653c58d664f0e2f8860ea78300bc11c93baa77f2e7c5d583a116114ef60718046a77717d40b441b180ca06c29dcc7dd105d4ede0b493b58c1e4ece459881a8afb15f42c18bc9161e04b454453b18c0623b2748ce911bd237440d08d90a75f14d43b353ad85aa0b647de4fc18a6a2a6a748ce911bae06946c44e91833a06ac6cb4e359c6a06940d18e909c6b3f040d78e3485fb0d7418882b685f70bf427a82faa75714c429a8062a75309540fa51e783f645d600f91748c6b18f48f341b18c6a086c14081b103d14e9601793a4a74f09740fa53a58be6087c140874102d121f6025887d0fc54e8e9d18f1b05be3e429d1c2c9058e3b9a9d0c3bf25d14e7e33a879a8907106424f8482a73b19b42518484a7370a3c1f653998a261e943d3860304c20c540c25395a72a3cb47d282cd21a134f609083f49a5f34bc695849f1a794e5e16c82c31ef54e569ca8f2105b23e5a9cac2c105863bba694cd2905b20b0c7cc4d299f520b348694d2589523492250c49d094234a2692c4a309563492697c49b094a34ba8e4c7b723914e4e7a38fcd05b244629c8c03301ce018a229c45311f538662988e18a71f17642f0875ea71b147c24f858ca717147c9c4c5650b1948ae3b8922aa70f034c1dd8128a70b128c33493830f2e13ac279858d248e12029c1c913122a225c44f848109d21632938c0b90ae214ac27084e30bce104402f9270a703147c255890aa6b317742298410a22f446484b86bf222d4b560b083a5200d091612281f49cf702e42704e399cf63e9c7af81971c7139ee73d818b0346393273dce7b031a402a827ca1d14624b544ee503991d222f27efc141027e050c9ac904f1fbe087481c5361885e34aa721ce43034206540d68e289c874d840d3818f1c854d869b08e2ca6ff4dfc8348fb703f642a29bfd37f03fa081c7b8537f9f0e08048215025872e0584812537d891e1a729bdc087012a123a9bcc29b07e54dde0c781951efd4dd654a812d1629290652093751f86082c7d85375840e08248934a419f0242cc10690a2947f28fc9ba8a41095228ea9bac4ab094a293251fca63147e128452a53739336267c14f89a2a6e30e641cb8b32a123424485082c50582432c2068f8ea6df421c84a835120754db6452884505d54d7e0f1935e9eef3ddc7ea81ff1f193d461678f50a6d709143505369a0ee42dc0fd81ff1f9247948ab53678b1640229b2cc8103c633329b1c1ff1ea54d860cd8f54a6bf09d47b2535da1223e7c10490f6a6b74d6c9ae908d03f63e629aec1ff04063dea9add053207208247b35359a6b2085c1148fe8a6b3422c10a8ffea6af051c9aac3251f214d469a893531f3a0b74772535385b60b647925351a1ae3c6c1728f908adb17940ad42ab8c060aaa292c56d0a4a164290fc10306f20dd490f8126a69f1fcc99283d926594d362b1858ca6970f0c99253498ac612a42c653478b6616e434e53458b4e1a729a1c57109bd4d062b2856319c14cfe99f864f0c9a304299fcce10ca2306a99ec57125b94cee0a1814106ea27aa99cc53f09014cde15b87170e2a1e9a99ac52708bd4cce0fa86430c7a1c12998c38519dd4cbe72980dd1dfd4cb68ce91b6a6534c04994812895032a043d5532b80ee006a994c0d1003503f607e80550035))))) (q (q (q (ReplayFast.packedGroup 6 0x77aa08c29309724b22a07c143027e0c72978c50509920aec18e495588be11642ee91e880a3243c42d8356809f013c0008050918f19a43ce88c725e10cf6065805d067a03ca4a9c95312aa006aa06c96712d2006a02cc0c900b203b2a05c0b912d9399e1e58e66a81301fc9e7c4b524311ce639f873905714eb6326865516590f4606983d123014c6e25e931aa74b156c09144d38ace134a04ec0d1013a006a98cc1a126314e160ca93a4a3531ed49c25117a352445a972c56b25c9181e28d8606a2b7146c8ad48f78bb223da9aac34326a92e8e5d193ce9a5f349469744a189461282480c72f1201479e0cf91e6a7330b749d6535385824d4a979c3cf25e54b360fd92cc871f1ec41c748df864e237a8bcc58122f1164e2b78592a47f158491f44138bce104a918c03f27310916321824491ab1474918414f8b02235209ac135029d475e0a091d6a80f031c6af53398cd24ce43cd54058926108c00d46d791fe12ac45e88e90dad1cf639e8739118a21bc3d45211898a4842240c49f08321202475c4650ad623aaa01c10302454ba60638b9501e549662328482a2f3131c1fe85350e661452800c77127093a3e07d92e89bab03ec9d049eda0f642f40fe913882230fec73d85bd0b6616ac39585351baa0444933925913da03bc31685130ec937561c98dd51c1b0a6c3e283f69bab0e4c70683fb1cf616f42d5872b27fa199480087af0b56056c2de872b07fe16e41fe865b135a29844ce89fd141a27d44bc8a09142228149a08519095209ec2c688bd11d2375433386690cd627e44e3807f092929865308e8f05ae0b847d44e8fa206452416d8fb89c1b0e4c2d585b3002a017414a924d07da0ecc0c28de585ea075a4d6c9ad137e293c3288a6a94c344847ea82d3229127b629a87c51d1d04461fd8e7b07fe16e42de84c7003216ac15d82f513da0d14332853527fa1df43318a610222041c087855f135a37946cd82cf1c19400629a85b30b5605543b18513172e03cc02e862c82230ffc263829b0f8a0fdc3b181090222142c2af4a61a7fa14d41a280a90b7216f42e085b30b5629845338a6f0a324fe452791790f5e40040aa876314d618243128513148603cc25280430c0d45e62b092131486438472184b514d6500c52c47258e3a1c925dad17909a927b6a0283fb1cf627b44fe8a0d070a1dbc5da87af141a15a43e286651412281499f851913ea1e3425492bfa57e241a5dac3450a6a05543b1851301e62ed408683f68e4b1c9426a540581520fec73d9407136626944ce89bf0ede1c741c19404a80f49e405483fb1cf626cc4d2899d136e26fc2b085190e3a13542cd89031cb61ecc9fe89c2a80b15a43d7878b120e228c26a85190f8e26da9a1c529268526b64d6864d0caa26ea4d6ca4d0c9e26b2943c39301fe0edc943540388ca4e1273dc5711cf54fde1ff85b907fa16cc25b93f7091d3a3e7478868a8030d1439987bd275d4ffe3be855ea7fb0d1429a9288a7f31dc43b68a36a2cb458c85d86ad22c94fde03f869b09194fce9a88f3105823bd2735c69b092939362dc85ab0cbd136626c85149c8712f487047999c8639ac3cc8f5f033e39325dac1d30b6616ac14d8bb4a6af131c1fe87550e8a14529aac2970c4e07721b6c36d0abd4bf6954905d041240ea954c1fb0406426a94ed2fd1f2544161a1829707ed29161a183f6947b291424d84a514792916522849f147539ee2958e7aa1d7222c45e50e187f60ff402f853308b13dd625c83ff07fa4a72735ce431cd63e1c0c68ff29e370fec1fe92a88e47071c8f7454d8e461ed43db85c30d4a1ebc1fd8019200229bc7ba88dd0a9a25dc46880fb0a02031c96e8a0d2322289408a84e1128228dc14f8327001a29840558f1b05ea26fc32e83e526b53dd62c083fb0e663dd4827c5290ae213827bac9690e563dd429a812d12813dd67ba904ea1ab14a4270504f898e00641fe80150a2a1d8c1a280d6a0031ed43db86a50f5e170c00c8a6f0e66400405c8941025a25a41e180fb0f56049c9d0807d268d400639580bb068a14d43e84fab868a21a27bac33b0ec51c8e2e18723140921ce23083bd05791c8e80085c30f5e006400a82f521c228c415d872307b60f944398f751f56287414f93e3136e413c144935713153eae1ff83fd062e1cdc18d87ab0a0229a43b3866923be4fca439c3e507b60bd43528fab13ba1a6c3998a670f4e157443990d521d643a488682c11f8543ae32789b6a1ab0e741cb896310a228727d5c289049626dc4c58317028e28747cdc29f26a93dd65188019002a3eac86a89dd05124f8c4db898b028e3dd41a88f9aa1ab0e5c1cf8a1d14d23f1639b87aa9f57443c7e282c121d51c8e00c82bb14620bd4352872307be4fdc50e83b9077a277434d8a690cd643549fc8fab058e44129fcc2c1057e3eea9fbca310032005414f93e3136e0e04866904d064a078c4c5828913b9297619281611ff51c8e17a87af07f600541f8834306760d14391898b143a0a7c9fb8a690e66299c52e87a7070614a42a58ffd1f26137c0c7875321b9438623093f8a1ab3e6c86a82d321c140062e18019002a40041a1833b068a0ae4502815b1316060c50e93fd13ba058413c8f55028e26da9feca050f5e0fec53387b114d21ccc23083c114621e9c1f9829f0a962974958c529021a138252eca671272) (ReplayFast.packedGroup 6 0x4045ca552981f2030c1cc811eaa4f171c2f984390d7a183aa92c6450019548ea918f9d21c60b4c86b5523aa463ef41609106aa470afc1638faca7a70ee41d893d2a547160c07d92a2aa430c940b0829f1ff53e6e0a38f9aa5f30e0414f81471f25121644888230909359619c8d64a5270ef439f87bd0a524a4a214d1f925f20f64214452d8a5a1652a8fc63d0c720deaa8ec5350ec5435686a872aaa3700bc10f8168aa3300d40da80629f4f3df47d381951ead545e77382d11f59545607d8126aa271cbc18055118c8a07caa46c711291a1caaa87c4c509921caaa86c3b526491216243848509e6488aa85c5110245542619c8b96aa0f0e940b09028aa0b1ddc3d255038b6e0aeaa80c43707f153fe7948f3105c23b9aa7ec345275d4f4e1a285350196493442787371d3639248e681d327a60c723e1c4bf0f8553ee29687bb0b21537e39987b924bd524e32381f4a81f04b454d538180fa2ffa93ac52d0f7649d295bc0cb0c431cdc1a0940e8c33188430c88c4a50315943db94c08de31bf437848f78a6223da91cc519256d1cee28c94de8e331cec38c44d38a36134a188c31104a60dac91c81f29cd33a0c73452738f6a4e022bcc57924e5110628d8440a4df1cfc940481fa996207a800c7b52001489639987bd29252c1627e92248ce319c458243cd879a49baa7cc60b0dad1c962b285190e4953de00c80baa9eb493c0ef54f38bc21caaa78c7790ef6493c8d387350ec953be3c382d70f1953b63b6878ca9d7189c0ef54e98996132415c53398f3a13cc99c54e7a9ce33dc3db8cf4a9cf1ed43d98cf2a1d719c458187b7160919c63da87b31601166619488e0878b189422d4177878a05dc2cc4069a1d611d2007c0690ce2003a922c4a9248953963bb80ff0b020dec07a88b50a0a49ba951c4c72545538e24f8c5ea9c3159414154df8ac21342a60c76f0c9e53020bbc17704dd537643b88cca9b71cfc1de87aaa9b3108446443c988365322145c28b0791535e333826a86ef0ddc08f54638ac6518a924c1471f5d13fe27f92488e7b1cf43d34d5b81fe356aa6ac01f0ba20542675cce3242633aaa69c87110351b5681c86d4a9a3064c9e554cfa35a2e3298dc29926355336541806d151d532e0a1814106e9532603f868d1191531e01d8182a98b178c2f084de9a73127c69c54c3877a0fd2a5cc387297153061c2878ca93f15a4a4f54bf920e227c47f46d191d21b42a5ec0310035150e2a18860a97719543268c2aa973193c3c4526189324982a5bc1c923a55266a4c91aca96b12f438454a7a94e157aa59d4b30d121a2c65754b39a961a5c65c54b18c921c12a57ce7b07f649c2a56c41b096a2552a55c463115552a62018acea94f1ddca52c37b2947191c234440b87fa102aa50c5e30bb2115aa4fc0ab0e4952760fd8fbea5b315ac96c48638ede15ac431416f82de0a2c133549b896a4652277c465112222bc2778e4aa93323d429b5497a20e0b7c7d64909a7463e8486682cd1e5113864848e5a82e746fc0b984e0a92b02940c14d678b4a359a9ffc5bd0b720ffc9ff4e6b8b660ff42dc83ff1cd5342e68583a31979524e1e092aea923078c32893f4a91f09e47f5548d8b4e16a43be548b81420aeaa44c17d02fe00fc0525487a292431c1038fd4889b11342085485820e157a76ec11d1db914de20f921088f3081c7eb447588ea14dc23c4d219a420e841cc8d0a9a4334841d38cf8a8cf3894a33548389fe140418e435b81f21dbc1ad548180861e62a3fc3a115ad112e2258e5ca8fb0a241f641738a0213fc18e940f02e551ee7a680df224151e63b7876d179d389606f80e31c4951de18b831f019e0aeaa3ac5e723d151ce6948f2f1de651c61608f22a8df13ec2af546d8b02473c2af8775001951ae2f085e309c951a61c18c38a8cf3cbc06e8e7ca8cb2b441c18ae0a8c7119424d867528c34e0c3ce545f883e117aa2ec63d03e5516e44f945989364d320a7c7bf029d515e1c994558f7e0edc9bc407980f2025aa29c29b28a31efc1fa529582822ea44c89294a89f056422d42eb831a0baaa26d44d07420ea464e544d9a420e7465e542f8ae22e34a17414f8d12053aa25d06f2092081c7bc54498ae2157aa23c29b07d95116346807f09214c8e2bf841b2421486e1de87bf07e505ce0b9801a8c3f0edc1f9414f829e4c8c2ac84670c3e486aa21c3b7232511ce24d8472a88323f44118b84a4cb1efc932543f8e7616fc2d887bf2501218e96c838503c6218aa1ec85906b14b663b792d890c7218c1ac52d9870a4b62a1dc067279d50e654f812d163d50de1db922ca06f495c81b5435813a4602a19c07d236150c61e1807d024d4666252840323321632a17c70d09c9016602f853300b24772a05c52b281550b61dc939aa857107c4aa542983c60d62a13c3a1261d0cde19b82950711239e8b48f47099e45722bdc8e511ce208c444857b248b14e492254258ca21954691542381760452a10cf89259a4112a0fced11d5e080475d434d869a41cc874834f224d0d361a6906b0696414a1a6c351069a437aa0ed17b0019506e1fe84c70a294b8e26592e28de31bdc37890c0a48714049215419884613027bbcf77208f411c10481fb2101411e8638203208d4db69b685faa82f03140534f83a14a3e0c10690b8a82b13e428380eea34313fc8d05413a3ca)) (q (ReplayFast.packedGroup 6 0x93e063943281db03b45058a0d107103b62b791b32ab249e42588a0f01da093c4fd44b18962134a1b0c0fb0b06131c951836127fd134e06391b10a5e03cc046918e8963463c93c852f018e160c3a4941b172103b693c87af231e14bc06391b100ce47e41ca8a070c4227a425880a9011a03b2258c72f24a2243c30a84b113ee231c4f944b1896227cc26989ee9a1b4e3433a88b71122208c683d22309013416399922c9a070554a8e8609297133ee14783f499230d1429a92e896b30f041a285350d292b76393872904a111a63208468849f502c3a7824e9443563456e8a1f16b219940968d06943f324450f8a21264932461e18d0f0cca341c6868a1f0fe628843328d07076a0efc1e18d0f1a0633ec3b88c91072a4a3c682807d240d4a3e2b1849b251d34363d98d0cab1b287c510958b868a21a629a924300a62e543fe80c510d1490e92180f296330e7c33a87710f3d117e298845e961f2c3c1ce839f16312c3e58783a9179d561e0a1813f062d55fe3da87b117d554062e59500879f040c3bb83cf06f555ee2cf816a8fab1f540b454b9a34213fc05480430c0d053e14d814ea92f2d1c2018b4ca59b132415d52ad873213828cfcb5116c60a7c5ac5183819200da601c13f028209aa5dad19f091211a25bacbb516ea19b45bf4bb58cea19ac5b9483b8cd619d462e48158cca300a385c62d0e6e1c2a3c4c789230644dc35391388f1344ec8a086bd228d1c56043812283a7074c96792cd2079074e7bf8fb903fe3daa04fcc031976027c1c38c80813f20ec04f8c9d0762074c5d28bb5191d074e04f8c9d0762323c1db8cbd0e2a1c6c1ca8297197232ec3d89251121e1baca5c8c80813f0a5404f8c8f077a32f40e98cbb0f62562a0e9cc032b0e2e9404f8c8f07c64f4c55e83db07be44241958c80813f32ec0e98cbd0ee21cbc38a871b072a027c14b8c0319720e1432787b1255a1e2204fc09f157a074c65e83db07c60f7c5d28329053632e43d894972211027e0e982ed06920f5c38a83df018e21a48e68c8103a632f41ed83e307be0e0c14f90cd21ca0c943d88ba5052e32e2045c0c701e64ba4045809e83a732eca4b876f2afe2af439983df2b1a0f6c4ee89db102a32cc0e98ba5176b0c9464041d38ad20f7c1f193af0e2a1c6c14b957b03a6300c65c8ca501d6193c28d80a9176a1e3aabfd57f2b1b32eca4b883b9076562e14d8cb8aabf1b94aad54978706320241dc71507b60f8c1ef839504e6557c3528cbb1806193c88185e1292d205629580b910762052ac4c3b507760af2ac0c1a3032e3d62a7fc7b11975525e65c8cbb0cba1ec431c863724aa32f246dd4ff11b6525a883c2e11f211c5638a8c029e530b2ca91471587c60f7c0aa8c8107b6560439191072b123ca438a9583ab060b1416d8f92ab073e8416790cc9e530f6c1ef95831e5156261ef83db1902441c79e95230e2b1c54ac25107a732236c883557f865255faac3c381190156061c38cba8e2b320438983df0e2a0f8ca8e8abd02aa16a4ac09587038e056aac3c3df07c61c5438982491966547455e80ab07b653fc05080d9049202eaac2c0a122ee0ec415d558387c60f7cac08abd01d6213c8d08c8f275e0c940e98ba4ab030cacabfc295174946461de873f055a46443d3444188061102abed4fd0bb64ff2a27c4bd0c4a513c3cc557b8a6a0d1c94255798dc6556a8f8c1c123e155de1b182baa807031ca0155759122208c72584f30f2d55ce19d87370635319632a864d18c955c619c8388aadf0ed41f8556da22644b4169815b1f9155ae0de93d08ff710643fd517da2fa1e3aab4c90f10b650a2ab3c51f094a4b64ab2c3ad26991a563de87ab25121e9c3b386950bb62312ab1c3b905220fd2028c29f00a23a72a14c76f070a50a2ab0d5612ac60f6c1ec90a0aac7558488983e5216d55861f383dd07d24252aafd10921620f7c896528f8cea11949c1939e851b0a34206928eaabb01040c0555b87561dcc9f844e18ede0a7c1c184e0aab31eec93c518f8a5e463aaabc485116d55568a58fbf040641baaa9c5d902a955463b687b10f2d553e0fa83b30019553635d81f6a8d71ccc3d544e3a8d6139427185270821552e12a85fd11d945fe237843107f1165629785948f9f133c3e78224895b1aac23f84aca1c714041868f249f3b11548bf4f2583ce060c01f851485bf3e7416f90e305c20b1c7924f9daa963e747de82d11f253e7616482e31f39552e7728ee905963bd2871c2df1e3a0b3c79e42df85ca0b7c16690e28cb31aac32c430f861e35b2aa4c5d505ca008c0a84d978042365c02555478b9a0542aa2c18b02a102061df8080aa8718540549238aa831cbc06180f907021dc414f8b8aa673208c4488669090a047499c45e7818e03cc974808d02030404091424fa81639ec2f380b901d61134127553f81724cf2463c49d118d3cce79982d9059a4362799cf3305823c9aa9ec18d033e3fe279fcf3f2a7a3bdc1648f9eaa7b0b7c1638f269e7f3efc79f82cd21c954ee746843722691c961c18724a00311948004d979b2e04d203cc4b500f154e63359506a327077c0ec8035030904ae1e78103245a464c2898db9025554de8a883e5225954d6483889f247d54ce06388dca2a342dc8168195031245448f78fc8aa6305845dc552f80ba3792a96c713056d54ae0638123012e) (q (ReplayFast.packedGroup 6 0x30048dc93b68a5f0e0c14f846124aa51acaad852f0ee60f641ef91c1056e230c9bb90dc9eb716046b494891857155492a40b3800a1ccc3d79437016600141a18039068a0f641e18c2b185231b461c8c17186f05844614c2ba8720d0c01c816118562a840968b209857555c4618c19ab4e2a72461c29f07063ff415b920d23761c4c77d8f5905ca4082059c1eb000a0d0c01c87af28d634143508d05266e02cc60b8c292b2a30e2059cd05266e0d1439987a70ee615742a5946b0b02230c4d289a318762a846068683075621bc059852106e217a438d8c3710120a6ca4048c39a0a4cdc4618c191856237c60583831ffa436c114904c985739e49bc8c2a9cf305841cb8fe3069e405260ccd05266e1ccc3d3877328d60f948cd93731cf2058414f8397133a30647f783ab10de02cc81285e903423d6a73ccd05266e0d1439987a70ee615742a5946b0b0239e28cdcd05266e0d1439987a70ee615742a5946b0b023f7c46f8e7994422a7c60589a10d060eac43780b30a420dc42f4871b184e1e64021880891bf0584ac948c3985a565460d41eb800a16041a1803908c20cecad982792b6a07ac2aa87732a220adc4618755291239e48cd83e511be1edc6168c3d2b2b0584aca519bab6600140f5877308c254442c0855506760d0c4618755291239e415b855d2b72466c0438126a33756d419d800508c20d148cd8c2918da30e49708b2a9cf30f641ef95b891870cec002846103d61dcc15b95110aaa56d4ad983450b020d0c3d788c328d60f641ef95b9291205f429491c723a60b7a461c8c30676001423081eb0ee60adc3ba854b2b6a56cc399834300721ebc6b487a32b6e1d7c2fb854d0bbe177426f95bb0f6e30b461e8161072e39e2addcc2918c631b461c81610e3a0e5c81555b78676001423082b72b6a0d0c01c8279068a1ebc91b919b1852237c6368c3916560f94970519b8f6e555a461c9b50f6e26f20f5d5b30d4a0cec00284610e660d0c01c87af24aa1e9cad586a107b20f7cadc85a90b6213242db815b0d3a230c0f592090022028c8cd93ab0eba1e628cdc75f233618b2461c3432b7216a40ad95b5007209e419d800508c20d14461871b0ea61c9c3cc927d008656ec61495b7187156ee00287af0f6e2abc4048c66ab7356d41a1803904f20cec0028461056e237c3db8c2d187a56de0b08fe8ab6b305c3db8c1aab6720543db8c069fd33f747f6834f1fd156c626584c50aae508aad7c2611ad156b648f812d129156ae1858d68ab5304b459455a7825a2c7246fc46106760adc61c8c29053e05847f4480981561ccc191812d247222943e988df01ca02f4404833b163d00163d787f1000956660968a9e800b56641a280052b4b2ac43d98aae800b5664002938f2b320014a27c7b32b190016acc83451baa56943d98aaf0f660cec61687b3068600e4060944f000a2132a27c32311c2301a002c3430f661ed46388005137a0cec3f9817d137e0a6c9a78c67289e237c60d544f8072010c022944f189156966ea833b068a0d0c01c8323185e270c4e08c09156230740b095a5187e0e5c14f82fb109218549a78c6911aa31d2ad2c7af076a31d43db8c732b430a6c990559f985a0e6c61e559986761ebc6148c6f2b320e541d2839b102a30e463687b118d60a44990559998da31bcacc8b2b2b42567aad1c39327f556864db89b52a19567e19d8c29068a2aac0608c6f0e5e305c4db89b5064630e414f82ff1092185446a934f18c53ffe98092091ffd56761df9324ab330cec6148345155603043978c17068600e419187af074e31b43b687b118d6566461c959b853e03e41c18b8aab332aac1919405874e0e4c3b680c10e5e566463193fb102a166447889110f3e199c33a8c5b136e26d499e80b709724974a0255998182235444e8393108e4fecac8559781f22e265c482fa8c0b05fc6b486050f5504a609481270a261574973532982fe4f742d99328ab2b0a7cac9c3971ffd4fee14893faab23238440a558f953e030c5394b8f853e2e3aac6c12d165d555e597812d155d52e6635812d1659514605593b7a5ae235274fd3b7093e3a7a9dbcc45093631029d9cab1271f04b459852e9a71e198a951c02b086e012c97a86128fd31fa440c43658c6e0d9215ac637056948b6565865515a93f167e2873f049651da911c6bd087206bc309521584964f22903c5f30c1e4ecc72c51b386920af2112c0250449463e0c785f3005e4eda8bcc24b03012e362088b8d23d13a560708ace9a1f17cc3ea4ceb8ebe1cdc39882b8972b53743094b9180ba120a507c7f3003527ce20c89f293f71f141fa49f786721cfc18f44838a6a120a076c3c128a100c6076859d00622814500925693e719d490a48c7818e45e2269d557247d00c601880c7118e134c4f748c78062167446389f124ad231e06384d3868a2e5a018c59d049e00c44fc89f724ad120e1a380f2806347e424183c3006102ce3998e94806314d42ce80b3018e46c41a280f3006204442698b9510731ecc5074621a4be189c14b873502aa12c620691928907167405c84b10152031c8d8806723f20e549c688b71122208c241853f11ba0efc3108cf7273e3212310c8d119d649449cf8c768a5f1ccc3dc955b0ebd12c62b084b08a570adc2db871725c5134e5058a0d0ff912c62b28ce8885315c405c852b0851) (ReplayFast.packedGroup 6 0x421c42488f110b624441a9821b0f3d303614883bf07e92aa660b8c290652061c1b28c6f0e5e03042c18c6d0eda001440a83a502c2166442488f110b6185448888d50f3e318c26285291552522461c92d507060a7c461835307b6086c7f54aa986ca0ed40818c6d18de1ec463580050f5e0f1c6b083f5024e30a43b382970522477c193803925aa205252ec3a507362fe2449c2bb06351fee14d83f48c4704b45544517a54a31ca1b2c3650a2e26f44df80050f5e1ccc3118b2f078648dc9484623937a26fc002812d10d22aba28bc36518d9120e010950086e30f0c1f84365800a1ebc39983650f6e0dc424185170c464b9c1e1946b0dca17dc4dc89bb118a176c91b87d08c4725244a5955f1659145e39980050f5e1d9c91b829b1659120e1b88365090604b43db829b15590dc61b284610aca1ccc24180050f5e0dc40aa87670e36145c2988529246e0fdc1fa837f072a0ef4311812d15422a8c5548a9f0ede03e454e829f06ae21742cd84d108062a92311ca7316422c7c5948c0d16390dc61b287b70e66120c1b880050f5e188c3a887fb1832224c61b8a5d002604fc0a089b9132e252423686270786269c0318e15007129762ed875108c200143d7880907862c6c5968b21163e189c1d58039163a1c4c52e4c3788c21ccc2c080050f5e00544dd89991296506c0f8846d0c4e0f0c69e89a900c600e40228e12983300143d794c291270d941b884830c4604b43fd4875802a006406b941a8ff7176c38d84610f6e1ccc00287af1242247c55683ab1012556cabc846d0c4e1c9c389943f072a0f0c3338d690d1200e48e0889314e5188e1b284610f6e120c1b880050f5e1f44298923707ea0e541de862310ea248448f8a9b154229ccac78aa32ab603e43338689154e127c3fd487586e20d9400287af09060fd41de87b70fa248dc311862727be00e40968b1b1292252c58f9579065205849b34623a9722ab21b2c733090600143d789b5136e2aac1b2824902aa318c43a86230c3611849378c391852305c38e8c0d8156235419392d690eb00143d783650fa214c462287331d2605542418aab06e2205401c8045181a31ac13c8461246e30e4595839d10ea30641958c16983300e41b88005183217f40bf8181077a00d473b4c1986e220540028c1902c230a41de831e98334044803878107b6401243ac039102a00143d783f5077a30a49ef8874981b00e400287af06ca05542418aab06e220544db89b52ab6187430b86d924de30a46b4832902c240343bf901090eb05841948fea8c3314a43b3443f8e6614c430c876686cb26dc4da873306e200143d783650b4a16c439585290ece186c2fb9505252630321b2c43f00720dc440a80050f5e305c2308c3906ca0fc41de8c2902fe30da1b2c43f08c200e41b8881510ea31ac13c8c191872120c5558c17065626dc4da80050f5e0f6ca358365264a2cac628839d0c9a443260ccc170072120c555832b06e2205400287af07ea0ef4614817f224921d621f91c108c200e42418aab182e0cac1b88815000a1ebc14d83f5077a30a40bf8c0d02c21d447ab868fa01606847f5443f86e200143d78295087e0fd41de84b0887f118461c876f052a120c5558371102a26dc4da8733000a1ebc30487510bb6189c3158809118a49bc6358c45072a0f0c92a8c2916561a8407c83f70d1e0dfc0218c1701f2030c2918327053e2e2c1ab84f310ba218444188f106ce10fc17d95290d9a08ac81d468f96561ebc4da89b724de0a540028de51852030c33389b7136a231440a8581055648c40c280970082125c28a87fb09921a3a241c0050f5e21d44da89b70e6654749d785db1832186c4628f5b00ba54bc91884829eb70a5460c4cfb8a36135260cc8750f5e001439993af136a26dca8e85db10120ef4230853506e23032609d5811c8d303601c8c291872205400287af182e54b452ec2ed02c20c9414f8f5b1ff521d61b887b708c2303443a89b9132e537c01c8017027e050c00287af2322266c9b98a5d133d30360028110912700146068c0b17ee30946108c2700da106424f8487272a550c4494c0d800a304c5fc8c35181a30c40b08325093e4022609c0050b1603e40618b5917ea304c3fd8c0e96b30a7c19290d090eb001443448098e6651ac94b87a68ed31cccaad93ae8d231ccc5ac4371800a1ebc076c3c119f502ce14880ec800b476c00287330f5e02cc1a283c10f4e15741b88aaf23c24e845974371800a1ebc39980b307821e9c2ae946b0d220cec1aa9337244a0d141b891db0ed256d43db8c29053e4e8459592e107320f9484586c30d9243a443a90e68ed32ab46ea94b886e3476c00287330f5e02cc1aa8c39187a1edc9128c3a83d73fb475f822b207902ce0029275067600141a180390f5e02cc0f58535246e14bc1b893ec8a5f306460b43718a6a48dc230832306e22a8454f8a730ede0e5c14f838302c2565a1b8c4610a520c8c1b88c291872318c0b08397053e23543b482fa86e314a491b95a90e3a14c428b812d1012011459141eb8a5214c428b8005068600e43d78815180e3f045fd8c01008a2fd438e8808816707ac0028733068600e419187af1eb602cc4cc8815132e301c6028bf7068a118454d8bf917ea14bc1b892e7025a2c6a1b8c68317ea2a6c4cb89990e6616042a5855d0ee60eac3af871b06e2)))) (q (q (ReplayFast.packedGroup 6 0x4012276c0e5000a0d943d794fd234202a40aa871b00a63a6c61487310e5a181c01c8c6d18de1ec4635876d07ea0e5460b83250bf61ca42f08c630e0215a4333879f121e244441f861511e24acc26a8c3909da0eccac84607851a014c636836518de1ec463580050f5e0a5c3498627081a0762146c05318da0d9463787b118d6039400287af051a0a5c92f86930c4e1cdc398926307ea188413087010bc217ee05c872a851b1ebc002836501ca14d40298c6d18de1ec46358e45051a10f606580f32ac64f5a146c28d0f5e00141b280e50a6a014c6368c6f0f6231ac7228c48851b1ebc002836501ca14d40298c6d18de1ec46358e450bf5014e1b280e50a6a00143d7884d051a31d430388851c8a10f402985fba9fa3a6c2898183006a03ca029c053087a1ebc00285351c8a17ec44a8d611893060c6b680c901e522563d780050a6a39140bf93d724d117ee14886fb1d3605fa21ec29b1892014c24b8c55087a00143d78d032816319a21ec4b918be106400287af07ea31544df89bd0a6a179c59783f7092e147c38d85fb0c121b8c6388c070cea498444a8883087a10042018e7b18cd31c620c839506fe125c1d98c3d0ee203e463880eb0086023474c826b10fe0784a1e4c718152456c05c8c668bf715d400287af29fa3a6c39691a1185a02a406180b918ce130c8c485fa80a71ebc00285351c8a312401c829b0b160fd4638805323822e2a722c7350c2e1d9a029c053249a37961dc93d680a705fc0c1825f00a6025a638c7af000a26f44df85352a3a05547248e830a1e1cc427f861d0b860bd46b6922129c62e2a61bc7350e6211025c5cb8b212e40240c48fa497172e2c7c281911eb92e2e0c5819d1fe12aa606593d3063d221614689bd137e0d9442680050f5e11b431287350e620554442829b088122161b284bd1099181e0728365109a001429a87af0b110a361b2884d01ca14d400287af051a162692f851324a51106384928d0e0d0a361b287b3109a03943d7828d25563a6c62586090882129462b4441a556312c427924d015202e40218c690c0e315a146c03906ca1ecc2b2884d01ca00143d78c2f051a1c6c2c58441015202e46348c1d0b12135419288a5053621141fb92b3072630fa220c36501ca1ecc4e08565109a14d400287af234203ac23687670086312c30494af18ae1104634428d81ca00143d7951d23420d9442687b300720a341b280e5000a1ebca8e8731185e02e418a8c69183a45dc61f871d064a0a7c86b428d86ca1ecc07280050f5e0554617803918124f7c0b080b918d2307438e8325202103961b280e5051a213642687b30f6e31ca426cc750f6a31c2146c36501ca0a3460e87b318350a361b280e52b4a2aa461b8b8b1bca0a3401c8c2f181205841958521000a1ebc2c587fb0fe60e541da817d187e402414f84bd09720bec7fd8c4b18c22134a968045083222149134de591a24e3a5c5cb8b2b4930de1b280e52b4a2e2c61b4d6187720fd261bc36501ca569455487b3186e18946b088d12b19358607287b3180e0d94ad28039189201144de89bf0656001461693df02c239148e8958c986f1eccad28aa900720cac29080050f5e055438d91c11716301c61b8c670ac202ac26a812d113a2cbc42388d1185a35760608598986f1ecc6038039000a1ebc26285290ece142c39b8c2d291205848058f5703420a6c7f54b8b8f5e0014606828c955356945548b8b187e4e3c63a87af000a1a4c38d8627052e23446068c2f18320c9c294945118d12e2e3d780050d261c6c31382970a421ecc61e828d0ee223446069105185a567c60c837f01821cbc193829f0a520bfc5c58c67109214ec91e4aa98f5e0e4c882428da89e4e3a072c365000a1ebc6378c6d15561db43d88c6b15522cac05f80e500721a4c3138c17186e0c541468c391852348407c8383053e1cbc1938b8a986f2aa4595836518de20541d487af000a31b43d88c6b01ca00e4349871b0c4e0a5c55580bf0eda30642948c63220a15a446a837f072622742cd8c390fea240c07c811f0f1e01b43248c5b09721c2260cc7670e6e1cd4258431587264a7a072caab182e0cac5548b2b017e31b41b28c6f0f6231ac3b680050f5e039414883f707ea0dfc1c98395077230e461480f9053e1cbc5c540e5982e2aac5548b2b017e31b41b28c6f0f6231ac40a831524fa0394631431595522cac1b28c6f102a0ea45558c170656061c63687b118d626dc4da80050f5e14a460c8de51ac209243b391c10e4e1ca430b85c3186e35741d89469062935766f38e631ced0c5626281871eb60c540c080070082357428a4f5b830e384c731829b1b01384e73a83db1c25398e26288f89c27398c72281891c6130de40a832b030e2cac1b28c6f0f6231ac00287af18524f7c61b4d6186ca14a426288150656061c5958c6d18de1ec463580050f5e142c39b8d609bcb0d9429484c5102a0cac0c38b2b18da31bc3d88c6b000a1ebc23692ab0a1635866149489186f50141eb92d4983300143d78043008a31142368625097a49b2072c32b11aa02ac44e88a5108e1f4c47080e5185201149558c44955331b41b28c6f0f6231ac55580050f5e23446068c19155200e260cc36518de234461487af000a31b43d88c6b181a20541d2872f01821db414b8693220a0dfc1c98c172a5a30e4193829f05fe) (ReplayFast.packedGroup 6 0x3ea246fc2ed02fa1ec43d98665157a2e9465c8c810652051c7be8fa71eae064c31280631c61230e461872f240a244447888df15662a0c192924891bf1cbc06088df17360ca47d783010312558246fc32709da3ebc0a38b9e91872b0c6438bab028e0c9c7d745e78fe603ec1da83bf07860e5404591b70bce230c1748ca091871cbc902890f0c2a227455b8c9b11aa31e244ec72f240a243c37592d9157613b463e45e788260e1417487b30cca320455e8cb319562e940a383270a3a02ac38e936c85d332dc5618c870ad21474055871d064e0ba2209cca10f66199464e40b58a32242a045c005011602d4209839507860efc1da8c091536179c5fc4845903a50ca209c0b508260bb40f6899926491b6e95c81f50b6e0ae20f6c58300f646f49d092eb051e07b42ab85010a263c942d78603001a09b22f3c4ed17e907b603d91bd051e07b413340b58826022c01c82ed0426179c99480b511c61ef40b088c3200e0fac7f7827907ce4c0410986db113a2114759821903e23f8a422c16104260bb403e81f11fc639e410d88df20520af42d888448db7401c1f58fef07ce405410980050206357c1b292b9053a47ec17d902b11e21e14488902724a2547c63981f50db63f8c10d902891c702d42f38413074a1ef44e19324816b00e42f382ed0826084c9948161000a40b41cb83a511c630fc984807d18c20e4c989829b016a1a7c81a48e3a5e6269499245e78072022c1ca83c3076a22742f388c386520c9454e489d800a2a8461f80c10b3223c4488925106c9179e1e185e706ca0ed401c816104260014176889d1186404c3e283e3291e31ca461c2ed07b2230c60e489d8fe605f22f3c3950072058404580050e5e3a7448888f105f60c0414f80c11539104e01c808b123e0ca409f8143000a0bb444e85e7051e265c0b084132026040c1da83e52571179e01c808b113a247c1948141027e0bb42f3851311c6104c0b0899700f60efc13348e3827e00e400291bd245e0ed4989899713820fd41bf83a52a6d22762dd813f0b6a1f143de89b9138222748de83b5132e1a6ca9c489d923e030400289a31d3a24446ea88f10b32265a2f3c141027e050c00282ed1abe4bac4d18997072e058420987c5137209e4ab08fe8882704fc0a1800526e6400a045c039000a0bb406392eb01160a6c1a285351f561f1407993d50826227492b813d0bce265a44ec039000a16ac4cc815b0bcf05847b18517833a3fe2209c039000a404c85081950312447c8f78fae8117031c2c183450a6a022c2d285b10b6616d439a8c9111c6132c39585f90ec9022e06392eb05da0d1429a80f327aa2e5ca998fab06ca501c01c841327b2022c3164413818e4bac17683450a6a03cc9ea8b972a663eac1b294070072474c209808b8b5616b42f3808b236a2e2c44e851718dd104e0638345172e54cc7d5853525d6501c176920d08261f1c44e8c6f1382270c61f8517183a179c5ac489d818e2e5c3978a5d0eda26f44db89bb113a26a24dec0c7172e1cbc92b876d136a26e44d3889d8aca49ca209c345018e2e5c7d594fd02aa1cc42098e7b0e5522560eb92a703bd22160638b90909b19a4aba48458b6e1a8a41ec39b09d920ee14c86270e1113b639784ed1d39181e1d294628bf7244c44b92608b37062c84c44ff9ab6006a26acf3f18210f5639b8627067e1d9a1b2c3d5185a0d944688b2e86cb0d9426a8aae87ab0d9455783d5165e135609684d489db4ad423343d587aa13563328c6c87ab001407d93a1180e0f5463a83c32602306c26a8461187913561768349072e482414f87bd21dd0f5607d93a1180e0d9455780050e5e0e941ea8c3d1d3a24444788c1b08cf030414f883c87ab03ec9d08c07000a0ed49848c5500fa518c62f4365937e26f4ac54315a4ae3eaa175c52912d90a360638e6681cb221c23b40c587aa3a3a05ac47b107619b46394005a3b60012029c7312a3900163038039051a014c636836518de1ec4635876d01ca14d400287af09da02d4a8e8e490e5a1cc48d084ff18524f6460b9177064a031459583a701ce30e418a90111eae0b3c7fd40e78186566a062c36501ca00143d780b52a3a1cc48d085351c9245dc0298c171852181c01c828d18da31bc3d88c6b280e303461c9521102902d61b2805318de039405a884f18523eac0638b2b074e1cbc276800501d64f6406280bd0c0e00e41468c6d0f6231ac3b687af182e48ec19293a31212039c5c78c3905d60c560b0831510290bae7ab82cd1ff5039e7738ef91e5606241ed8f10816b0d9427687430e36014c6368c6f0f6231ac3128c450c0e00e414687af000a039429a8e45015210342fd83f707ea36041bf8395182e1884614872f064a02d40798e13017a039c17580b918c50bae2b48cfa81cf0c9444e88a5108e21141759512816b1874a8780a90e861c6c3128c4518da1db44db89b50a6a039c8c18515084a12e405a872718c615a428d84d5113a166c41189030f3e1e3c33394b0816b12e42e1872b08ce19fc05a925d09211886065831d076247322fdc36500a631b463787b118d610343a1860700720a343d7800501ca0a4455488151852305c95d85fa89db181c01c828d00a631b41b28c6f0f6231ac07280050f5e53f474d81550e624684614840d22ee13b41488815182e17ee0b0832525aa3d5c7fd83db058e)) (q (ReplayFast.packedGroup 6 0xfbc2c1845700ce042419d80d3137e230c3e985310f5e24dc498849f09a5042633a839f069216f400c82bd12561cbc58c8913063204242dc8349042607cc11e905502c20bc448e834320bd115e2dc8349042607cc2de8019270e0af4495810920aa0a7c49443ef8b6616e410986a3069207cc46f8111002a2464041806d1d7a04260f18920813b1e4c2d985b904261a8c1a481110cea0e7c46f8665002a115c041809d0b72084c0f985b3002a06141eb8ed7205208ac83a409d8cea16e41a4821303e60cec04e80df1d92417c1158219201e0fbc84e409d8cea115c2dc8349042607cc04e8f0b1d4a078c036894a813b115ca7b86750f260d242dc85bd0efa02744b18a6700da35c40848a0507063b4a04ec39f0ee20fec09686210aca1ecc9a1939f12a21c6c04e890e88af234422b80c112e5115e1cf877112e61cbc58c8911122a23c444f84670b3228142908a0d0aca1ecc1fd83fd251e4e344858a3b1306125c298862b08ad25ce50e839f0ee228943d9928f142d25767618ec905e23ada49ad523126a441cac14935aa460b5cac1410987fe131c0848c1489cf139c45548e38f7a51aa2c4c7c50ff50cf629a833d0b122882310c019002a503221ec7c5068a14d439b884f087a188472445898f8a0d1429a8588914b12f478d47d38a521cdca0d4573a6a24fcc16182cd1f590fbe2d98015051e15ca088c7d314320cec1f788a5022253da452c7d3143222944278934914b16ac2de83ef0e56294c4fc8a590e3a02ac45282f51de922963e98a1906760fbc52989f914b21c742d585bd0e5602ac798801905a64d4c79e839305751f4e4fc83ef14a616f400c85b30b56005417688df126a02ec055851d064e2964395871d11aa3cc445283430fa626140c1815b24823bf40c68ef486e31ef41b848c38b66005439b80d307760f4418f83f50ae70a540c043ef87f639ec00c85bd11860ae42b98a5507f60fbc51789bd126a4d0c096895d076a487c40b48c387f639ec2948737135225742b9897287df15cc52a89f914b214a41f78a5b11c61ecc4ae88c3143226fe39b89a891870fec1cd84ed1cf624d21f7c0190b7a0d2415d89f914b20e0c4de857314aa14a42dc85c10b6616ac2c087bd0e66506c1f78a19053e43944df854d12ba295c1e188c321b60e5c4ec49bf87f6006400a81171cf6035a1f7c7330f7a16e42de85b306760ef4a6d83ef0ece3f14372869c937b0fec2b892b09353160c069941a92e725cc52a49998152213a4b9c12d1269238e096893511bf0d1408848c38f66489452d48858c7a4ea2424cec51d5a068c70d48458f5e0fd241fd05d06a2434a2e4c5db0e1508962e484370449179e0e491c086c31594a9a929a81cb15dc23288af01c90ba61a28d0285cf1c7491c409d8dd6396a046c3b507760efc1e1839505ce02341b08665191e276c64e89dd197a027c39782e90f8a320423388490c2a23546598529269e02743138c190d250ba61e183bf05ce199465e83b5193a0eec6478361011a0e5465c87b105d10d8617383bf0cca32ea174c4ed190102361df808d05ce199455e42e7811a0ed41df83c3072a0d8417382e9156e2b0c3d9889d15350ba61e183bf076a02341b082e7107e32842f388850f5e1edc660884507b2027400286270d260ba42948c18910b0f0c1df883f05ce0d841da8ca1190e0c9c3f98383053e1dbc4f389e50a420eeca4f8cb70a524d3c99683dd21b24834a96896c907f14841df8361072a0b9c2b2872f0f661db4928890b122a125c44f883f138a271c2f3931f18fe516463e483f86c20b9c3d9839524a2245444f872f0eda14842b2890b092e0efc1da84ed139e27342f3931f192e516464c42e7811a0efc56083bf190a0f0c1df8cc3077e0ed41b082e7072a13b464f42e785ce20fc422c7af07ee0d0c04e8360907f179c1b042e786c203041df837f07b20f6c64283270f5e0d841da83bb077e0f0c1ca8c9f19860a7c39787b505fe32fc002809d10921a4c41f885b0e3654b41a982e703f6421a2f3c29501390d861dd83bf078632541b087b319250d8604683bb077e2ad429083b51912179c6458bf706c20eb496c45e787760efc649436193962724a2c884519190236063808d068a3eac0889256811b0efc4e283b5139a0eec4e48143018e22141a2853512e20d845ac80f3011a46c21b0c0c7172e0efc12785e706c232946578715893232aa1b0c24f018e2e5c1df836105361c5465184a3194d1c56255849f19610d8606383bf172e093c1b08715092e54ac042918c8e2b274424f89d68bcf125c8da436193a6127c4ec43159c66064c7ac409d876a0efc0458315013a050c09e8971139a0d8497c89c486c304f40a183d91f36271218ac3bf0786022c2d5897302b60c540898360882734a47974315877e0ed44e780190b7a562497c89c6813b02740638314813b104c1df83b5193e104c17683bf0fe605f404591d3013a0f641ed8ac1190a2ea419381471eae3df40c991d11c6102768e984130fe603ec1df808b236e02745608c85175232d41c0814701563ba204ec0fb23a6104c17683bf076a022c906809d03e232141c0829f1f2641340fd87152111104e3f983b5077e0f0c1ca808b05da160c2f383dd07b20f6c8e988c30826237c5618c8717560ba4193829f028e13142b88f91195a0adc32a85a923e6) (q (ReplayFast.packedGroup 6 0xed49d081271286279c0338521273a491c9a4428da37a1a72132c3b505361f1499040d3813a005451c88c7125e0f0c3de946b01a604a4988833b068601ec1558981139e4d1c452829b1456018c70a40bd8236120405e8111013a099424d828d27f21e5a146c583098e16cc33386690cea28cc4e7808d05361f1403d92eb181a09bc289834321c509963d98a36817b1e4c08d8481022202f41468265078e1eaa146c7b30cea46f44f1426585da1ecc2de85c10b5616142dc85b30a9a1ebc3c98015237a1a8c0c289e3076a541c535899106861fea05ec49b0ac6119413284850e5e51843978265090e126c2b185770cd202f429080c10b1a242c45b853d114e10648de84d2817b0994243828d0a3e106424d85630aee163448588b7117614f444892591152019c05e94030b420f2c492428d89d20a3449e88a5126113a649289df1c86274a242c487078e46f44e54265872a121c24d8563237a4c24132892500ce14842c688b71122121492c866909a721144e944878936158c33a87970eda121ca318d0d072a0e949848067090a22dc52194590a6214844df82651255121e24d856309d613cc2c692471c95120604e8111145a134c1e391bd142e1a744ea8a510cea0e94397853909021e744898915112e227c2c684e90a42121c4998067280514e63d98a4e89a704442518a3d114a2932240c5850a721594269411b8236120429f812d125114fe08d8481013a247408d8461090214fc09688df1279230e1d98393273514fe24088c3025a14fa461c111113a04b44a04481813a04444ad895712ca1184461411b813a04444528a3d126e120408d895711ce25ac33a894d0f8a568a08dc111013a229451e8937090204b448c811b05361f1419d83b107e9046e09688e70a7e22940968959125219d408d492991be24ca08dc51f083204b42bb87c512a2254c45b889124b2046c49495a3139524a6411872f0c5e14f44534481914a24a44738947025a14fc240895991be24c229fc8df12851206096895112a622dc4488823090a120408e853f0f35254e28f934d2716293a4a8c7b31283237c4a04947914a256c4ac896b0ac6498444888b7128e4e3249bc09d126e24a24a3c7b312d124de2dc85b30f8a1184ad186a29253255c48ec12d1233237c49748e78e661ee4a8247978ac611949c195750f2e22dc275858c918725ac4b4889d8ac611943b691a890e71cbc3348d06908b22944ef43558e660d523e9c34507e91eae51287b314511a76399869d268e228234ec7330f7248ba310c48b0f1916660f184e68ae722e4a2c44ed86724642273c16104ea3f72269ca67149e4a3c5374467a0ce41041038f6e88af41bc85881ff22950fbe298834325090dc64688a1e869f14648cc4109830a2572069c5b90b660fd4a29828f0d39027604e88df0cca034c4a18a69021229bc2dc85ab1386198c5288655069216f400c82bb14220d3c51488d1025a25aa1a7c327053e434a084c3490b7216f400c85ab06760d0c15e8a29132a056c508829f001a270c97c83e501af198c9ad40d38b720d2433288df01a607cc3de85b30b560054084834f06760d0c0c2815b01ae0a6c452937900c60f0c1f7434f8b7216ac33187330f7a160446f86650b7a00641fb837107e20a6c1de8873135a21d42988a3f098241ec89c834f21e104262dc85ab0cc60d2433288df01a607cc2de80190b66005415d82f501ae0a6c452810928a60cec1a1818500c6119c22b8929138e27c470a897888af0d0c19d845707dd119e00a80630b66061449589cb142a38544be4457853e4d6c04543ef8e66160443a875d0f3224744a3812d1315042639985810b7a00642d583c3077a0f6443a852901761cac08483198ae64d4416282cf2a2d04264a88929025a281206bc5b90b56198c39987bd0b020fec2de80190b8216cc34e89ad29b61eac1e188750a5214c405d872b147e13048b588e70a9a297a069c7330f7a16041fd80190b6616ac00a922507820a3c6ea93a707ea0cec1a189ad05ea035c43a818327564d5c29485310eba02ec51f84c10f32239c4c3409d8222006400a809d02120c6406983ef08ae25344a9828f06760fd4a0687c50aca2594800895a88af375446889ca87df006400a808d129a0ee44a940d3813a0424069831907361cbc290877111be199408885b90b7a17042d985ab08ae119c6ea89df0a9a0fbc27685651419119e2dc85bd0b8216cc2d5896507de1594310445787361cbc3b88019002a115c4ad849b0ac6242c3d9940c88af1f141cd808d1baa1fec1a189e301161ecc44e43ef8a9a4c5218cc109013a19944b18dd513b90426069866502120c64096872f017e0e843b88a67140a0c9cacd43198cca04b450e410986760e84069809d0cca0d242de80190b5604b44ee942d051e0ee453383f5136e0bd415d8a050f8a393452586551a5204347a040d3813a1e4c46f85b90b66249414780d30d321f146ea8919021224ac11ec33b1ac1034e46f892501a624ac0848dd51231042646f866512721dc408880f9128215943d98b85121e245444f89330aee1194273945881a70a3c46f811106760ee4069866913f624f2069c8df07a224641d083b906760a3c46f8665127221141dc87710f36456448787c50dd6250449e9281124102763c988df0cca04442dc85b3042619d4351809d1272) (ReplayFast.packedGroup 6 0x82454e4167821a35dc09d8323098a141c27c8043034603840788acf02ce3734aa484cf101a36f43f0816b098a23ec213804e82d70c8c28284f90ec9059e09d810d1aee03840d18023001236943fd8dc529aa20343f081671ad600ac0234167827e131c265803b003504ee16982d90b2e36da026c5db2a1d0026191815f02d6002416982c1118a11b46db835d1b61002626282f300120bc46d884c905da0af2004c21d009a36f4013880d0fc220143eb91cb031600246ac802d02ca059c6b5821f1b5a025409d41679ab236f4044813b809610c46df4009812236b4004821f055100260b381650b3e0024017813b1ad636c40a188a88bab18dc8ea404d901e22cc40687e1031613143088dbf0baa370422988fb1ab2109c00f802d01c60132308c4c50896370420785f3084e18422eac4c527d637142f986bd0c19165e0868d76843b062c262821d0b8a1754a878dcc82d713140b582f38bae17446de93eb1b8905ae0b58813100e1414191850702be0c7c462818b098a0876aa2814d004e008c6de8d7727d622940868db682d71414191850702be0c7c4628dbb05e6062c262821d0fae201446391fd02d637042cb9545004e007c6de84531ab1231e0c584c5000200b4aa295471ab2175c6e084531b79231616094e91b6108766dd82f3031608740b393c7046a3564154c0851ad508761548db71b760bcc28283230a0e057c18f818b0aae15542a985470b3e23146d8813b240600240b2821d073e0e746d683e90f4e12145ad48c58a0a0c8c283815f063e53a215ec4cb05710aa66dd82f30a0a0c8c283815f063e062c2ab85550992132c1bf82d306f60af46d8834b054e0aa4004957a9153131c26594bc914b08341008dc4914313e4a374897831a2082422c10d0036042c05348218bea4f04a6986788a8314742a047fb8bc2543a3e7c5a50b4e1a6a3d5c4c528911e8e28d8b8685af236c16b93991dd20b6c79e47978f2e560ca9147979e5224d216bc8db27320b4c16b8ef486db0dbc1b6459b8376166a3c5c08d23f10e2e676814717d10cbe197838b05da46ca3bcc51321c51dae1cc9540826b009c09a4761876a4c82094c3c302511d0606589f68e6b0e4cab745cf8b9e45fa38fc2cf0e3d1c66399957c80f3015c03c46e38f8a44121a7c563069d11b6265846c83d307fc0f446d184c256aa34ac1c127c119be735809c8bf34fdc04e45959eea02722bbc25511da16bc9d4400f8cde003a2b4c09d1cd105de601817682f7561c0bd44ef8aee13ba236c50725e110fe3d994e0851715a494d40c980aa0a2a057c73328021ef41a285350d2a0f041de89c7138a31dc2ca95591902032464186271c8a11b4abc955b2abe1a240bf8b9b18f631fc24f8b8b1fe2425c9ec8197015d032634a83c1138a271c29a834525121c6c3de87332afa50042c086d10f4a15543b58773087e2314642872b18f617e42b287b711fe032445c86eb0f160dfc99646d18d2a0f0436887b719091b46a0086670d2a1ccc1e083bd18ee16542308c790c1232145fa92810c9e1b4448246958f7a1cccabe9533280211841a285350f4e51ac2a58e970dc64abc34b809d0d2a050c09f958713d628044a789e9140e282c1cc87b7222640b417890ee8dc7271c4e288088b2b09cc3de834507ee0f044e289c708c231e429a834525121c6ca0087bd06fe16543d2955b0a9610fc6428c8329f631ec64087b70aca52fc9934595878209cc3de957d28020d1417687a30e32320c313846d0dc64994ad78b9b18f6165463f8c81093e056c5c547198f460f0438c8b9b04f62fd238cc535068a1ef41399253246254ba34ec5fd038637946b6468f8b4a16c439a861b0c331864395465b8f8a20822e9c7790e3116862b891e8826b175c93d81348b3700d490a453f811a0f5a29ed3eb266a49da131c263276107a610c806503d114e616682d11fb513ce03d81f089d3174c3e744d389d2134c7d3819103323e1a274c4e90d1e06740d28ff289d33d5c7aa81ab1ebd134e0c4818f0b35121e17c8f90890b160c2af8507024912062db85a70e550f2e2e89174851b0a34a9291cf0b0603ec8c085070226157a146c3bf03e109fe13f9031044e3ad213fc221043e3b62132cf551f1608e4754425d81be0bbc562412784ba1a8208dc27f0e82059a088c3b500fa4c22084c50f08bd034e26393fe817b22842898760813b199405e809d1462034c2308a6881a702f40698963013a28c42dc85b30b561e4c08d8393024e0a345318699021204449cd8a4b0cb60cec3268a1d074e454a088c1090b721e4c2d9828d0d32049c05e80d312c6044400a89dd010601b413241098b7a17042d585b90b6602f41468a630a9a1e4c34c812701a6258c04e8a31022200541d983b113ba020c0368edf07c20422146c127017a027451883930f26034c4b181110b7216cc00a87c5051a0ecc1d889dd01061a8c50e818500da3adc0b0910513150a3605e87c5013a5684518426587523b5a093c0bd013a28c41c981110cd219d453189dd0f8a4fea084c5bd003216cc00a8a1d0572042208dc0bd14cd034e05e809d022216e42d980150cca28c40819407076a118442893a1127229a450e89dd0d46061433a83a52a0e262c1a1910f064e281205ec11b090202f40698103022211942c285b90b7a17042d985ab04ca0a34536854d280e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c2828507057636c408d8dbb069601340a88db306360afc1778cc482a335640048d83029a36b40dd8dc1013e06b40478343178d046e26484cb057605446d88db70012360c2828507009a35640b58db3063a0afc08d81c7836e47ba0b5c0091b0647946e282ed029a36b40dd830b1b8236940d686bf0b8e023c01685f3276a47f20a8c4c909960aec6d88db7098a05ac15f82c902a236cc0f28d7682d7132426582bb1b6201340048d831b6e05ac6d9811b0377072c8f7416b809a35640048d83029a36b40d4816b23de071a0b5cdb7029a36b402680091b0647946e2820b023606dc6d282f10375046e6ac814d1b5a00246c191e51b8a082c6e0808f181e027e262850309f217ac22e404d829a36b46db80091b0647946e2820b027a4f644548dc11ad61afc10e804d1b6606ac04f81b51b4a17cc10f82f10235027e0048d83238205aa026cdc51b6e00246c184c50392179c02681591b9a35dc6de8785013d08760048d83057e05440e48db281e71314265850709f203cc05d41e5868e02ea0e3cdc1008600246c1850309f205646de845d086e2ec20ddc2bf181505460048d83059647046e6414d8012360c20680091b06141427c814d038a071c3b2414d8012474c6c1414b8be6546a09dc5cd031e17cc30741258d62183a091c22129a1023e26282a8809b131426580e901750026047804d001236cc2ab85550aa614142a383df07d60f946dd87a706f612146e78db70f020b845a98cf707423342047cdcd0ff6023c0048db3114a36dc1f2804c811f3734004808f1b6501360048db31b5a01346e687fb1b8a0824047c0050e9e373a026cdad001236cc04782091b8a01340c381a10312067c6e08da51ab204fc2fe8d6d27ae22a40a5830b04d901360268123098a4fac6de80091b660d0c2628bb7021a133c6bb412385ca165a04fc4cf19d1023e6d6804d001236cc00283e71b9d01360268dc1034236dc10380091b660d0c01c404d9b6e081c0028dcf00121d646d940098012369409d804d1b6e023c6d68207033a048c04f880b100e2154416827d042604946b582231b7600e434e8d5901c60af20a5c4c9098e176494541258bfa105447682ed03860cb40718d58813f023c6d6819d009a36dc103813b0296053404f85d11b89048e0478dad033a01346db8207027637042e6814d100e20b40918dc50d7e0a1a091c08f1b5a067409d804d1b6e081c6e085cd029a201c41680091b4a04fc0918d59115235ac143827d0d4a1acc36482130446372c6e78dbb0c06175204fc4c5004e027a091cdc1011e36b40268db7040e0c8c0a284c50086077c10e8437013f4fac6de408f827600246d2813f0992131c0478dcb0c06166c6ac801f0346027c31b85c30b8a0544405885501c60cd204fc0091b4a023c6e5859b1ab2068c00f828f009a36dc09d88a50296202c42a8123037a027c9ef4123809a00246d2808f1b96166c6ac801f034636dc452813b0296202c43c886b10aa371426484cb1b82048c6de81251b9a1e1438f832f1b6104962629474824700246d2808f1b96166c6ac801f0276068c0268db7114a052c406887b1b8a10dc2e78dbf011235ac0158d96813f0bb41ae408f813e023c333828f009a04ec0048da50aae155428283e31b761eb41bd811d1ad6477c6e081a5052a045c5878b9a813f023c333828f0012369419185530a06141c27c8dcf013e1e546dd8123037a477c34e8d6b092a356407981a301c6533204fc505064613e43b38667001236942a98503037a477c24a81e4811f140c2a98667011e027c14781bb03ca04946ac81a308a62f9c5d586730cda2fc417986f91b81114e04f81bb03ca199c2aa850508a5049604f81bb03ca199c147804d001236942aa850527ae17f46e081a5024a114e1f187ac824b36dc5f38bab0cda04945f841e5851e00246d283230a0a13e40f293d70bfa1d9a0f2c6670aaa14143d2828f1ab2068c5f38bab0cda0a6c5f841bb827600246d28187037606f46ac8dc1003e17342f89547101e22cc22981e51b9d114e0048da50376356404f86670646155c2aa85530a0a141c2a384f901e6038c1f187ad090a29fa1aec0e306590bce2e6813b1ab2007c9f29546824b1bcc452803882470c8c28284f90ecd027e33380091b4a0c8c2a985030a0a13e40928dbb07c6027c1798494813f04946dd83e30012369419185570a0a141c27c809f02460bce8ef8766813f04946dd84f90a8e0f8c2c88dcf0f260a3c0268db70646027c33a8b7516e2162c0028dbf0dea229204fc4f90a8e0f8c2c88dcf0a0a027c2c587b51b7e2cf437d8766824b199c147804d1b6e155c2aa8507072a1e541bd8dcf024a0bcc1cf835d167219a459e86f3114a2c6a1aec5530a06023e24a808f09190bce33385530a062cdc33a866b16be2d8c37e848c857b356400f8dad033a04ec1798dc529aa082440682bd0fc200a402342f3803e04ec26293eb1b7a175c0a8880b10aa0cd215ec19d064605140a5880b100e2154416832d04fa0bb410988948553109c21b840f1b79087600f813b033a052c40687e10012369498c81671b96098c6b541678056012a026c10d1aee037c0868323282a00246d281671ab204346bb813b098a2b3c10e81bb150a06946e084531b7a133c0268dcc843b04ec0048da502ce35646d6819d150a070c0b587fb1b8a) (ReplayFast.packedGroup 6 0x3832093c34328f9031e0f98b690d222bc40938d4511a2340439786651a7e350c2b287b323f20e5406381271a8a0aac68a87710cca34fc5248a470a3e40dca1988c912151a460938d45055634540f98b6911a234043328d3f1a861ecc4c0432f874203e43b8897c855729240f9868516d107ce3328d3f03e62924523958a83e704b45784127824e118468a4127824e2da41558af128021ef45248a470e3220241de8d010d2232a41ce93fd0e36199469f8d430aca03e41a48c4f03c6336ca96872b053e13842db87b70b1607cc6a0957920a10aae0938b690cca04b469f412791a234041e187bd2a662bc46a188e308c234540948cdb266e049c155832707060a7c19780c51951260641e8cda92fb0e0c028451f9492291c28f85211a4e40dc57848c99a72349a2eac5d5151518be3b6872f01860e9c317890f12221bac47887870f1a53bc97f4685aa1a0e4c1da94ca8cff1a14a6c4513831e4012127ce8d1f7e069c8a24013897201f428988c512fa232414d85ad002619fc12789810cc6196a4c0c29b0dc6018c04b451380fa231425c897d0a26232603e84b9092223242ad950a92fb01f400d881d274a4c1a289c10d0b7e16b433f84b900fa0a6c04b81132866545433185010a260f741ec870926b243543b14951927206240c6895c85c73b8c1718f8c929b2ee45d884a51765119e2338951040225324a8c9511f6925e6172908e92e735cc6c582d11b3925ae6c68d7505a2367a4b4c05f0a664774a57942a92cb06540a5c21f23ea052a4b1c02d0be64bda4aece650402394a4adcf1303f63c124acd06d044e3ae24a9c021254523161ff88c48a2f233c14241918322254c6b685172142062480945178316145a0c8cfaf1f1e06a40c88e3f1ada3d8a4abc9531f5e3e3c0d48e3e92a7254c73f819d1ce1254e0d1927e92a3119c0fe8f84929b419c0fd90a6928f512c4a3949d2161251e8a781fd1f1d12361fe83ff091a02720e9c1d3128e25340fe820b1ee525367c482051ec9251e0e992cf041a50823d1c3fd07fe027425c87a2928734845ab8b6107362dea3d1c48d1b721a34a49848e8acf159c3d149419d3e316c62684a5188524f67a98f5503fa3d6249cc9391fc207ec7f64939840e08047ee48c587fa231404e46878d1a0274343480b9016513459d839f16f524de38487010b4a169c25c86a2915322a47714935843e3f82499ca8512632ee40968b0a925f4124104908292573de446d8f8e918b12e424747ad918a1eb2057c0af1565213e29a8e490196213c8e69572901751345b047ad8f5a3df23f7c7ef101524a6253840308e9249649280dd01be3952492ce1f01c63c0a48ed3d911cd24660da91d29227244c781906105a2412a489c9131e1a0b0c82b491385ba0b1478048fb85ea16a4a4548ed881a137a473c40d02a9237e39b8e93063d236e0fd81ff1fad202e4058f80918b4bf446248c78742321a462cf6903fe3ea2454c7a503fe3bca452c7b51441224e1048d29082751c4209434b9e660d2c77b48798e6e0c7a437c71328ed21ae1048f4e909754942af481383523ea2408c81110263c44166908690270b641608f0e90233df49cb8ee2901742cc101903e8faf1f5c84a47ef8fde3f0c0fd90728fdf07fc98247d7a16a0b1484547d584063c523d6d2a920751e967848eff04123b823c8c34303bd19c63db86708e831edc1b0471f8a4a49e405d46fb86ea48d41bd46f3a1f63ec437982db05b244ac8e68f348de743ec7d882c121b5035606a91868d3b1ccc3d34673961e4efa308c611173a2e7c1cd8baa8c2318441cf8397178918465e083a5179d179e3db8bf281e72c340798b9c8bab2a342018a9086ef1234247866700ce0ddc3cf45738c2a15ca112c2251771167e2cf85d5211e0b047c645d585b60b147bd459fa13e3df416790868b3714c439987b92385165e1a1924f02a916462c0857f0d3d155e29485148aab14c422c44f983fe08643f781e8868f1edc1a344ed83a60012265c7730eea09445404415a6e210545a144c9aac23f2416090ee81ab1dcc3bb873f28ee536c30181810022035444944c7872e2cea236d06f0452408a1d6d12d075a439222ec13f028209a2229c7730eea21bc540435d864a0a7c1ae441587320e7463b43ad86a241ba1aec39702c22e221a5cfaf05863e7a1a3c4a92aca4b9215ec529057a1ca43af42ad877a0ab4a6d432f872e433c86d884b1ffd0cb619392b2863b0a7c40842f3875a1e1a165c33b04be3922164c77328d6500438c8790857b17742ed84de855b0ce43a084ed055a0fd4050859b01d50aa60659508850300bc2f9821f0fa9097e2ed8766844b2f0c14f8bc884470aac811421d845608cc80f41e59cca066c854416b89964b320a8c4b72591053612c81f0823709540f840f397560e9c58440f1844e0a02070c1950295027e185825f27b9023e3018261030901360da93d6801300246c1804d27b200246c1804d081a141427c91d303921d92026c0091b06027c6d981bb1b8205346d68d59035a00246c1804d013e36cc04791d323ca043417a840d234606cc6e28d770b8a37346de8da50d7e08942f994dd0c1d027e6ac80091b06141c27c832301e635dc07880e10236370404f808f081a2b2416e8dcc823700249078d82809b155c2aa84c9099601341bd837d07620ae2026cdb70992)) (q (ReplayFast.packedGroup 6 0x452c8a285c721621afc22b8e8d0e1a44d4a9d802112c6408c12387011a56195469b41e98e1a089489a802110fa173a078d0b11d1a452c90791450d7e03c489e870903d2116c2f585270f96090e629849b18b903c68a591450b8e42c435f8243084e022476a938509f2408c8378247229a4f1446780f0848742c48a591450d7e1c34a9d80891daa4e1427c902320de091c3808c4683d31c34112913508de31020dcc02d0486048a014ce8d00523efc858819f229608241e58807105a06e440291eb050e41bc0f480891da90a1e8588209033e0f2c403882d0ba2007c150827d0d5a084c45a914c837342c48a5913d0d8a0a1a014cfbf1d1a452c6fe8e010052080c83781b9030e093c0c681a3204644242fe823f0d2a07c407a817f04970c145cc41b9a2963efc014820320de3a3412581b9084e080c8378245229a174400f8497010e3b548ca802b08fe012c3ec87e32396226c45993c1095a054c8118655228a06f45f2424b837209148a681412296125c3558225091a092c89a8411081e39742d386ff03ea2f5c064932c849708948a6914b0d5611bc5e882991a5500a601481b9812a44f20a9c6a7278500a67df8e8d1c02125c0a991350052061c127818d034639742278445204644244aa85fd0ef21d2c90840298ba23a3400f83cb101a203c3f088b3049616942ee914508721af4464860f2446012c81185f1221200a48a681b922f1092e7468411084e012c01580871da9054e7df85d11d1a007c6fe8e01086211bc2e7813510f6061c127818d034623644069023221219640a985fd229a1de4372824b27be060418280410b9225ba279c8b3278a4532253c71d06c9089621c8431228a397489a42238c9a2c920b1c46f226904c63bb94a6811f1fc4047813113020a6c3b04131811e2604352829b26f2515c9fd83f721620ec409886e30da22fac5e18bdd17da2ee42b5862f0caa00e2098c395011e25844af8b6b167604c45bd8b7916ae088c40088030ad649448378831121e0dac37590e5140a0a0c38786550ca6192c2d182870bde058c0c3817f2045023e1128dd5044a023c4fc41d18d420742047c8d101a20a6c9bc90b10a7e088c04784f320dd03461e19378811f3b548d880d1044e087c8a6808f20450746a8893f0839f128469684a71a7506e60c381d1039e07140dc91451d1a3efc81185cd22ea4c5c09d45438a8619ac3f645439a9a19b465e438d897a25a2112c22513f20e3414890b10a86199411e86e307ee0d145068a1115c2344c4ef8bc8942303e450b8a111432277c5e180511771277e4ef804520463a346b69519228a06847df4a1999fe014466b4a1797da34d457f89df008a408c746803500c5283631284bd296a1c1c47b92168a8719945b08b7b071a0a4411e83f716ae0d145068a7a871b1994405912d06b70f5c19d8e0c844b19944fc838d244a37ec6ff829b0e324de485883f7072a1b8c50b86d117d62f245d28bdd17c208942b5876f01f2088c232854306b51b4685889df20461b4434a93d50e0215b412749df832a06240c9914513be3efa50bc29b0e6612e434492650e0a1c1c3ba8a158c3a198a1c6c9f9244a2cec50a8b57053642c43718223162641bc0b0838d204528561de937894232b6c0288ad0941b20f45a74223842a086410d8222940b15aca7649f98fe22606330914b115322a46a889811a9122a64fc8c6b0c9a31423eac6450ef91e9645487a503f61f524fdc49d2ae927e632786551a8d26f6a6289bc93ef1db428e49f183263d8a3f6c669195d0df60e987ed06f9122e245925093cf0e9492849e393c62c0432a8af293c7193c3288af49353244447888e087ab1f141ea44eb89d626a447e49dfa7b23a324eec3e107c6424a4ecc8f52645088e8a682231da9275e04e807d118a19ba29bccf902c22f22274c4c50a6e506428a42718cce078413840e78732039a012c02509d101463b880508aa7154c4eb42cb8e6e0b2a0f6c3bf03d9151e2a395b08ef3141c3bc48c98336549a341c7bd1191173e01085ce8cfb1a0c33e8689013a170a45fcc1902a907e60fc8fc490e722fca7a47b98f6a21ca3b4c7b90ed1039e3b780e680a30e6c02849d78a922ed21e8c18722a107b61e881ec93ab04fc99449d38b9a463a28ec51d293d208623f823910410c063978771108e2164411830106b2274c3cf44cb89962e0a4e9c15f03c2535a4e8c09d097212324e7c5290e5218743af497d92fa31941b245fb8cea17ec9cf49cb944232e40b08be8938f123c04e45338c9a14ca4dfccc518f205845d749bd9ac619724d4c8232409265604e932a820304040094991975a3a745d7498b8c264bd4027433f867e077a052c515014a557245fc13f027a075a34bcebf117e40f2128c697013a09424c3d0cd200a0be487d4985aa62331a299c4a90da50f3634b83cc826f472c09b440783123ed2202c53300be52b2035c4b92889003e0358407080a003a4c1c48b24552606328836492fb31943288d4e91931ccc94c484f80fe473c13646078e5e181a2adc5590ab60de21bbc0f90ee20e841bb473da20608247d0445388a61cf238cc33b0f7a0ef41fa828f052a035221ec7c508790d061a087372a3910f674d8627068a14d4722843c8d230a443e2823c83230644269443d887a213a28fc2032191125624a809c855730dc0aa41f3868a) (ReplayFast.packedGroup 6 0x162c29688a882ef00a410481772272089c23f858b050a20bc41888330f9a200444c93c1026612bc0b480d9084e00d403181bf07ed054e0028028804f08849dd4023820a008c0498e88804700a412581050112024c70b8e331d0e089c10486310ba2195c150877f004e008c7458e81234a3882097ce3304123a1a08dc3fd09290416021802909da04bc00281e9091a1e2408d90a71efe42ac85690a90872007c2e8815311a61f844b1804b02d200ac0828ebe82371e242468043036207dc7dc8fb71f6a18c42e385f108724f1446591cb1162048c0b481051d56089c23f8678820b05042bb811b2752230401d81df020a1914182830b06f107de021801f041244e489f84390b9a4f144b188d302d21f840b3822502ed07a60fb8f7f215642b4854801f0ba2022475f802b03d2233446988070fc2551c0258047084e10dc06e90a51e2646fc20784d7215e02dc1678ceb211107a62f881532a9a109c21b81e9215d07de00284ed049606c40fb8fb91f6e171c0448eab044e04d47d9828507e620bcaa788650b4e054c2138410844b15dc19f88c083ef0014104913f0b9a17c40448ed1044e04d48998285105e21949e281f7084e46fc8a44135886e04d20f4d1bf214904be01484ed025e1c1411280051bba093485390ab1ba642b4355863110423afc0f480f50ade093e2c588a8849b00a41128005049606740d84225805204bc276800502d208940218096844b230408d83370aed06c68a382091f7504be097802d005213b40028ddd03623dfc8558dd3215a007c35486310bea022475f93c10472225c40c881b08f61f8443894a30cee1e54851804701ba3c4c083810f06da212a0f4c5f5042609649e5824d148106c6125808902be06c4768827f228e47d49e041b1800a08247dd819d824608848fa412f805204bc002819d03d242ac85686a903622f7a0f4c02904960674014800502d204bc5ef82251f7206c632a8bee833b00a40028169089613b40e08089033a3dfc0f48ebe833b092c0d88fb31f763aac7d08021033906c600281b102ed05a60b48f5884971b0c35b9146825f00a42768005025e3dfc7dc8fbb1eb2189c2bb8eab044e090c2fe93df03022e84008865525290676015819c825f00a40028ddd0d4a13b40b486270aee05dc11290ab0486374c9ef81f1025e424c07a869504950896014800509da15dc0bb81b1044a090e12983f2844b46ac9ef869503e20c1421941e9a156424c097c02b003e038c02387db0fbe201c40094d5025e0b0408e90890622428a0d8c02b003e00141049103228e0676113814b82960a120bbcebf04123b420b4cfed041240720a5c82f0fba4ef2000c8cb119a472c43b816900020fe2092c5d90282055c01a8d6d024a0cc40828176824b070caa540e1832a0a02047cb95090500a60478029024a024407041398d96052a092d1e5216203847df8093227a021476a8125084e018409c8881228a1b2c0d081e9128e00e209cc061010a3b5489e8fbf216245348ca86b908fe04e48a2870703422f8a09cc48d00ae3efc8588dfd1c02112422a8139033a06248849023061e47c409f88f50a29049607080851daa024c89e8fbf216249dc89a81b11102451436581a1085e07a48378947043204920f4c157048e084c4e99022836306c43838660836312347df90b10272061c0ce81892212408c09f80351ada006c031919d060a03a4a0b4139a27a42c48a686b9010a3b540a490b120de251c0d84125a43a04e2070d1e501c23a347df801f03d244f41129145049e10e42e680871daa00ac02587db0fc621dc4598243226a178c15a914d0be20492121c439230a184a112c6ef01c107a607086f50cc1058e81c934881c3479407041358042172c078c16725ea4f12070d0b11d1a37f47008fbf003e067c0f4913d01e2451436584390b9a258c811813f01c2116c1fd93eb0bc614f42d08511083a107c205919d235a533c6b180a70e26170a070c0f1228a3a347df801f03d244f421c90b1033e17343658963204649dc89a80e1026a3b54442894681e307a47df90b11d1a176411280f10bb244f40b1865f0f9218ec8a6926b0d72090a112c5d903d23efc7468e5d226a03c409ac5d7227a0894858819f003e04d425482a083d33a348588fbf033e007c0448ed503d245142e680e10bc649dc21384bd02ce1f2427987e281c33efc2e68e8d005642c40cf801f226a54ec0b38d970fb21f8c4a391cb116603849e29023048e45320f4cfbf21621764376844b0cbe1f2489a863d229a175c83789471b52479a0b1c19f0c5200e2078d1c5128d00a60148091005203c414390b12296024c89e86c527b2451438481e900c205640b18bde83d31c3489a846f26c103c68588029229637f47008fbf041203c40c3819d03420624884914520464d6401a8d6d061e44d4182830d012644f42378f9d00c603a426a40f1a29642c47df82090ba200a40478093007244f403086c501e21c2462384a518a503c68589359226a009c1504029805203c40f48287830e474a0f4c723027a3a348a581e9012a116c1fd85eb0a4e517c99641e9812a021c89e8ed5005607a2078c0291d1a023c85880f1030e06b48f7914481e342c48a580f108ae483c8a286bf0b8e0a1c21383cb2346116a1e5d0b101123b541e5914d116a111612d83f287974f141138516850f))) (q (q (ReplayFast.packedGroup 6 0x23dc1168db926fe119c2278176845b008c001821d8dbe1b7404b41e5977a2efc3d98bb8836307ec832414987fa0ffc4e340038292008c00187332a0a0cc20a4c023000605240d891fe829307940a48105029207940fb81b102a507960d881490006008c31a91ff052a0a3c0a980750796174411c83df20363ac480a86af04a106c60d8802283bb1ec467841b18362000a0a4c0030292008a0d8c33127f6055a0b4d1e5004501ee0f28fed03ca06c4723400380464794001807b1489048e04987068243189c082c34303b101ee001807780460a64330407583ba01d43da94fe80eb32f43db8cc28007041410e807500060df40f5822d011201dc2e4400380ea0874082821304d609a403d8089010a0f041dc83b307ee0c8c0b4812104fa20bc3e6807700064064091913a80ef1b3403b41218242429a0b4c46702421b3458a8bf114422f2c3b58bba82430e2c85640778b162fa203ac21d020a008c4e8807703e601d4a3583c3279a07ac04487070b92556c2c5898880eb041410e802300ee07cc1fc816903d608c41168089010a14fc38385c907ee10cc2ec86250ea61d743a5858b01ba2f5421883f70676008c0028d9500ea0f5c07f92770cc6358c0878f3680eb048403e80750ad101de135826900f601fc03b808907720ecc38383f70bb2189430b87530eba1d2c1a284250a8e00143318d9508ce16dc28a894d056e4b2c16f453f9b5608846fc44078bc2554a10ec10505360a3c1be808704390e2e2c586b517d10df61c58ba6820b0414188c66100450416011829b020a07dc2ec86ed091a0c4404281eb04d60fcc1fb858b13b6556c0f986250c2e0cec29f806301fe469c008837d000908b67f6903d045a42b2188d0a7080e40620fbc1f71fda4ddc8544105862204147f645d1a03e45040c78fba8aef177c1aac35527bd04be097869683d307a47bf8e65034e42a22abc26107e50d562fe93d100820d52128c23b04a1145e1e084ca895b1f943ec427f806600da0f5c27f03d507960f2819503263a12188c10506223dfa128c7951981054e128815287f32e945d487b317550dbe1ef833b25dd0d5601f870a84a355fc2f38bec81ab0ef406a41bd848a510c8eb81bc838b19c457e87b115fd06f6a2183f8823716f41ff82510235008e0de802323a61c8c0e288e6837b008c04a81bc849702ec16f41bd8052008c28b8355051e06f400282950122092c1b784af27be0de427c84ad0b16069c5f4436f8052001401182950122145c38c833b02a60fc41d881f109f2068c2e741bd8aae15dc8ef81bd06de180c1318d6903020ef439f80410f4e156431f937c892b413c395438b974a1edc5d4436f8bee1a7c34d87cf0c82486446b43558046024401480050ba2008c0438095052a0dbc2ab824506aa0de427c84950d82162c7dc906b031a08ac5d2436f80460a5404a8087005200142e885170bae09140f8824b288607741b7858b0715175e1aa83790b16272c5f4833b0b8d174614780228b9f416488182031f41172680c9067045a44ea2e3c5c7182640122e3c5c7031a56047d045c79c66062c73a45778aee44e435d91368aef1b04363913e8aaf155c89d86a92271155e35a86c1228d05de5ea817717b1113e2ab8576811f10dc04744339cae113c74443cb88660f2c880818b1f6d0dbe1b790188b47155c898857788723a022abc42f08623a1228bc29b004512b6256913e89f338cc74382031cad13ce2768f9305863ba2276c2c105b23c721e5c3cb08650de61bc913889af418c7d88203224d0f2e0cc818f1f4108e61e5818f228208e476744d58f561caa257d3e702fd0d561aa901c895b3edc101906882d305a454b44959da2120e75582031d71113e1168e46888b13142ab4231888a08c480f822920d911168319129045a4052219d01b1eb206948024231846e08c47f043f9aa4a1ea21e5cfbb04723aaa10ec21d203e3f841198eb0843b0f2c10e822d1da50f2e83682391d710de683382031f690dbe89d82391d990d567ac82031fc10cfe4be80c6862b39944a98ebe8623063473242878e4e0922127c1ff20b107de0fb8189032a3eda0fbcf590342406a011c24f004600a40fb84ed0c8622d41aa800c849f093c011802903ee0a1c22284ec850f291414387cf02b50c363478154849f00a401181f7049d0c161a191d2849f13b4321824e856b169417a42a1903a46c2143c8b509d90a062ff86a284ff09fc75c82151d6109fe10c8934849f553c9bc424d886e059a121c71106de1f520fbca4523a507769ed8cbe82a72fbc0a98be88047008c8e981dd03ee008c0e488e68437055492a87330ee618620eec02303ee474c10d834303b9086e0d988e683ef483c01141b1835a064c80d41778f662f6a0b4ca930f662a620a9c7b317e104be4ac821b04323b4a011c023025e05dc0144023805204bc2768f7f004639940c68fed034e42a40d181b1212504be011802902a604bc0c384ed01261c14296824b0312090c0fb816884973ee41278fb484870684112c209227d07de2fe824327ad04be014815309da008c08281e9025e067c0d48fa1036306c41f941e983d238cc0d68fb683d306840cf8e848363094c34a4105862a067c0c48e46804700a408280231cca05de85580930e0a07a4853402380461c14014824b020a054c0d8812f010a05dc7dc8fb503d3) (ReplayFast.packedGroup 6 0x4aac09288a914c23ee488184dd05b23cea276c65918d50a0e555826d067614a439b8e5d0eca137499e426d867614a42b88737017e30e413684df1c921d943e286090bba31ac1b2876d136a26dc0028c51082222a427689d918b509b61b2871b07421db4002826d0f36243c375828284db0e8407c86670d5a23f43fa8859023e04bc033823303c220541dc828f04d91ab60028283850615ac62846238fe64cb2063c0c70c451aae1da839325f6234407d91bd079d1aa692b925b0115188e3328c62818f031c59489b31362562c31140c7818e26cc4d880051baa23449a582a11802309c634807d0c0e316234bc2730d2e1a82353c45703fa082c8414451888e114428a46a3aaaa1a8c7eb82051ef11a8e100820d210514f629e90bb21821aac861453d8a7a1af435890c48a7b14f485e46a1a2ca1ae4362916c8d2f1acc36591668d2b0814753468f84ea3e047b282291ea91a2616a826c8cf307c40e946778e7a424a338d1a311d919b60c893d512ad17fe290938882d305a49288a2085a71db4169934889db1274276866911ca1b3a16ac07f13290b4e41b85fe857f242416982d5057e3b921eac52907a90dee07f837a8cb31f1401145418e3a02ac2a044eb80ee13ac1a342f38c9a0bcc9a446578d7a42a202dc05b28bd134e0aa91c109a5131e2638b61098e32741d18cf8838b071457d46538ca60e941d38b3a8ca7342c5bd41dd83ba33b21aec76f157a2b6ca32835d15a1192e14f838321c9190658b863d97d604b454b451d8ede147231ad20d25be482228ec3830a39186e96382fe898f131c5ab839d191d131e1cc84c6845f123c2488421045d186630d86192a7a27c2318c6ed0f31186e30c8e3f0312394230cce712a7a3e3a306cd5d074a4ad4928460b818626a45c2460385721e5a1bec73706fa0c7a08dc09d00fe046a259c8a51a210aae25982aa8bff1e6c928866b166917be2f78b810f6a2df22fecb530f6611845aa45f188c2539a08dc5ab02350aae3e292a10c4a0aaa2f7c7b70f662dfa2f3c553221117963359550891b16cc2dc869b0919178e252938a8baf1d643cc45d191fe12ac30586d48b9333443d98cd28aef20e4505453d8d4e42fa258c6930c4e0a5c2584101820212a429e410195e6128c57740cd8c4a52d2009c101019a004a080c07d02010f3e36d86fa84f322f413c88e90a3504166b493df0e0103463df80d0817b02f408283ce88670a4c219412b825607c2276c49d1099071635281c4861b06dc2bb424b8c360c320a4c1492639073e0e7824a85a70b4c2764135835a04d22a9c3dd13b9153e2a78552850f1cc414345a3812602140a482a086030e6c18045698336258a1e9d0e112d10b263de82c883f30f4c0fc4557927224f229fc77b250514f624d8af68a670a54045451b8f6e14ca0b4c66b02d1000e00190b0887b1ebc00141e7853610f43e283d70fa50176a08806b299201fc346805d239e079c13544d1a9925044211806289170e942454471894a2c92227c1910c66255a219c68d109e01aa1e5c07f29350e2e78a90b9099e431a13ec7b704f90df6262852901490c560b081e31fcd08b607c822c8623193c9fa430ba8b6241a13ec5652502128c95f42698caa15ac3c7425183c609d49af903b03163f72116c39d2851087686481f791b6420a0f5c0ab1a3501de3d88076836315ac0d841bf8ad645f423841b18806146c38e92c309a105d6327865516d905a63cd879d0eda1dc43978cfc825f1dc41ac4125898a26f2082cdb92611027e41f910c810701dc33489fb11f901ee71b8e23059a39ca03bc64d140900a648786eb1409008e01480038006021c01140038006008c52283f7013e0fca01ec5a500ed008e011829b0621008e011803d0ada0c44041810502ae04bc0928707012607a403d83f8824b00f408280030622008c37685fd02d104160928023007a15b418880830e0e024c0f484bd24ee084c35283f327de0414002412581060c444628023007a000c09f8625037e05d40d8812504da018c1858868837f1bb46b6809681070c44011803d0006180c36e808302d34f5c04b40778b5e198a01ec077007904169bf8169020a22cc41a8285062900f61a1803d0622000c0df81c3024506fe01194130622008c0d8c6ed012d05a67d981b1214904162e586130c1a10dc2f88e88807b0c4400180230dba00f40118637080e198a041c557000500f60df80968007041400183110d16008c36c86df02d200f42b68157010a07dc0f5807b82520fdc1a293cc807b0874082800306221a2c011815702d215b436f86d900f61a2436e83f30786020c01e853d08b6001423385a30b162f5210ec003062208740114169820a000c188868b00461b7436f86a502ae08b4042806103d605a400284670b1652cc38a8ca4845b1b6436f822c849734bc6998d470932352a118c0a3241104161188a45020908b68f281da820b0414116815284734dd45f441cf9a4a073a116c0230496179411c82310459092e11c8231020a07dc0a94239820a008c001863723d908c60828023000618dc1478d670d3508b60ad81f682ef263c4c987b31311041601191e50046000c31b86df0db21b740bb81f70cc604142f085e30b52055447b834506760794031801126860ae412541778046479400180230db21b7c0ed807b000a1b7431b86630bc6)) (q (ReplayFast.packedGroup 6 0x17e02e800501ce017c6108a21183e0d940f381b10e5a1f143128c0b29fa147454f41e787420e7c58f8dd517ed06c6073805f06ca307c0029205121e1bac1458c0a80bf020c28c8561000a1cbc02f81b118760e6c987849b18a506c6397805d010614642b084cd098615d4002836503623a741cd890f122a4c3c37581e705162c740458313181d06c61b2876d0e5e020c28c8561000a06c4485849b186506c61d38a5d1baa2c8202fc05d010614642b0800500be163445b88231d3a30ec618829b097a0a7202fc05d010615842618575000a125c02f89b91376311c61d8c5d1d3a106c48781b1165a14cc98f41b18ee21cbc0d8405f892e01742668793000a0a6c1b2829d1d3a243c375828b00be2c746ea89d701160c4c62189a7263d0c4e14d92d30c5201842f5879080bf001474e891506ce243c3b684970e5e020c28c8561098616142ba80c3025a03e42bc95291156105c0338463012e0ddc4a0805f154d0a7604189a5134630c461a931f164204b41e98aa083cf0d9c06180f9023e11f445641b1818603e4a55837681cf039c60f89a1133e0174610800503622c7c81b8365153e147460541b1983e1dc404185190ac2130c2ba8005053a36bc07c81b10b1a509c45b84f50fea22bc99c811f08c650ec61241b1933e079a073c05d010614642b080050e5e039c4d18c3106ca1db40d88b21074e04b44858aa103cf125c1e941b181ce1cbc04185190ac200146ea8a5d121612a461940e78e5e020c28c8561000a3a741cd890f261e1bac2548365000a0a2c608405d81061584002805d11fe22dc41184ab06ca039c468833b03620c4c0f3838f24562c82189c0830ac201741b280e706761db400288ff11721baca16837f087e1e3438e933e83cf020c5fc874117e906c6041800507120cdc4618273007253e42e8864d17f9039e1b280830ac2001402e88ff1172185445b88231122039c0d881e7170a3a7458d8b2111860d1458e88d514e5079e0418561000a23fc45b8823036212ac5fb81e7183e1d0460541e7810600144618c23068a484c60580ab153d06c6002838f12022c7a073c083000a039c9158901183e0444611889d1849039e6ea808317ee02343dc93812a2902061da83ce80bb039c040829b00ba020c00287c503620e4c9898b2514e62c740559212836302043e283650536017400281e701f621443f98dd503620bfc1a183d90072022c0be8bf7183e0e7c1e842ff8f8a0a6c174824b849612c2174c005007205f433691ef09a506c607d88510f8a4de437181b083cf063c53941b1872a0d943b68005002602340458c250bf6308a073c08106ca017404187c503ce1a44ad181b1053a3834397812d06462a840738a9c83cf020408b836500ba1e4c3e281e7050606c41ad9378836300141bf80c1153a06c4552429dab32020a141c7c506ca020c002839326f2383437183b1064600e4305959883cf503c041405d81021e4c1418117068a01740f9839303cd017604083650eda0a6c1418427010614642b08585000a230c14e82ed074e1cbc02e894112150a7614d80050f8a14d419e86911c8a474c227803885070a0c925806723f20efc1ca80310f161e4c041800506ca004c4eb876d0e3a0d3c14e89af093e27ca14ec0fb10a21aa461142838106001459284a5069e1c6c3e282e88103020400280830152484c6294081810614642b0800518a61294201834f0b1a1c6c45d888301022cb40608aad0a6a0d148cb40c1825a020a040c0830ac2001428c8c53094a163445b8823098603ec1b8859d0e5e0d9455689e701823014583808118b9020e3328082831f0014590851d1639020e1b282831656063c14e8c6f08c230e407c80831852305c14f83990f7a1ccc5558327136a26dc002851d0ede0e0c06383570ae2217443082bd11e20d9c17d9529058e558410f851710290b1e31a864a853b063c5558c17010630a419382831656001441e8c3907260d94628856b0c5e22a43e293fb0dc6205430580388107063c1418b2b0e32020c637428391a2063c5558c1718520c9c06087f3136a26dc0029325072a006c1418c6f06ca1cbc928890f1222185447888d505fe031c14e80b723150a0e46e89b5136e2072136c5d70c31063e4da89b72b15049607c92ac8197032c19c887881070d940928083018e2aac00289f7182d04961bf812518720d941c18c16824b020c19d8aab018e0ec41f883650f8a31ac4618815071e243c30a88d5182d020e5558c1701060cec1b2838318720ec4092833700720cac46180390e520dfc29485710ce2001440a83a91bce3e8cab6837d058e1d34867910b0626063c80341259556020c60b8365070630e41d8833b06fe14a42b88737136a26dc4b684df0eca02dc2ee8125065600e4a7888ef09fd04962b8852909be020c19d87370eca17744b680b7182e0d941c18c390ba60ec407f837f0ce226dc09283a9102a14fc0bd41259f460b848884083955609b41c98083209e0a0c32c80ff0afe0cec60b85290ae204941c988a922060cac19b8038850709b41d8833b0e6e26d44db828325560e4c45486611bee5262141c393288e22a43308941098244e2041caab04da0e4c1b284010506316c0418c4509da106433488eb18a1020e1b2876d000a4aac635808318a10a0e555826d072603fc19d85290ae219c460b857f0506) (q (ReplayFast.packedGroup 6 0x2a407b82152ac2045205cc08b1642252c01c80c500b215c41b280c1000a1c6c39987bd0e3214a415e87d10ebe2c7c40483d9058d00e601c93b30105022e02c85710072234435580b90252270461780c70c464c949a7808b0e360f740aa862b121904a605c88d101f64e841e1934b133e4dcc4cb85331fbd031e1b280c10d56031c0418565007200145588c3f18c2148472d830b18ad031e07d80c10072020c009943118e62ac461f852107060d1c62b40b981f600e404e9431138501661b280c1018e1c7409480b9007227044e18083018e14640028c57069e312c02c8405015231842b99238817304a405c812906ca0304063871d010614642b2800502d211840c7812513462694619834f186206c49a494591876053c61a41b18182020c45c861505ce02a41a29266831f030438e84c3010615942ba8005183e0a2c1b0876f01f223f448388af11461cec2358c2282d354cc4a4894b2b1504a61b280c1018e1c740418565000a05a423087bd0e3204a4490891f153e2a84092934b14e504a606380c101060014096851d031e307c46e8129011614cc1a18d3c82d3030401c8083000a2ac4096851d16621aac61f411787264bec04040c5ab5a020a060c0390106161460e899b133a1ef4060852f11a225dc91b8c0b0eea1dcc045924f0a6603141a188be8183266c4ce958a81731ef4156407d80721c6455840698a52478a02fc4bd078901761e694e480730d9402e80c70106017c0968521000a01f406080b916422c9408b803907660a3c40b83f326861f142008b2d275a4d2425480688073020c02f812d163e14840028b1b074a183416980390dc62cb208bcb25163a25244a5836506760ec419b88f51186383401c837d0cc24eb41958dec8173020c02f812d01822c742908005107a0e0c58f833b1c1a02e2060c05d018e017c2b88793000a03ec42887f31baa04544eb91ad0d0a266c4d1883d133d01f61b283930182045c07d885100fa0e4c02e80c70ae237543f9837f06ca14a43388083000a0e5404683db07b20ba417f889502d2018448786eb087e1c6c486411787261db4041856500ba031c294805f025a00144a58b2112922c7441e8b1f0676392438d8e5b11fa241c411889f0bfe045c1ca83b907b61e6c58d867524562c9c59682ab08e22c8a08bc08300be04b458e8005164220f458f833b0b122cb42548b2481830e4c1bf83650106017c09685210f8a0f7403e8b2101732cb41a38b2480fb017406385710f26020c002858301f621446ea951501a601f499289af133e26ac303899680bf017c552836500be2a7405c805f022e2a841d080c1153e020c02e80c70ae21314002838306761cdc294867109d62ab41ea829b25561f14348803912ae3a4447c411780be030454f8083123e248402e80c707260ec419b88f5067616241c4942d06fa2ab4330809515361644254866b0c9a459a060c0830ac6017c05c8117123e248402e80c70b0a00145c2890f122a222444f85e31546149c0608aa107264cb42978057083e18bc3268aad053612f403c8459154e100423940c180be001405c832f153902e602f891f12420174063800514e603ec428959d153e2a743428aa11d3a243c37583650fe64d3c1c18aa500ee0bfc556405f80ba031c6b2805f00ba031ca9f8d65018236bc061872f00ba031ca9f8d650172001492d8039295e266c9b989a3064a186a060c05d018e01fe2148949295d017e4cf89a124e1017602e81b1181e06c402e805f00fe2a8a02fc05f133201740d881e7188e020c00284a706ca1db40608c4083cf06c402f805d0106001414d83652ae21db43928c30836306c4154805e8363017c39b833b254201fc54e8aad06ca020c002876d0e3a2a94060c5190ac20bca03fc0c100ba017c4688b23055229cc03f890f0c2a0d9446a8b1c80ff0d9402f88d100ba2c8c041851900fe06c49558b2c8363234404180050cd648ac5908337164a00e413c934880ff1db402f88d100ba2c8c1548a73000a01fc14e8b1d0446150203fc05f11a21a4458d405f800a017c1c981b10e5e079c45b882303e60d945c2925113ce48a41ca866700fe0a0c334829d06271f149bc429d965a37546024283964e37545ff407f8222526c03f8b1a83e7079c45b88230362017400281f316462e141b241f3800a37541b289e717f5079e02f805d01061614002923f03ce04b40f98b23022225020f9c0050106079c096923f00be14640f982832692128c592811118990a0e0418005165a314c088828283e706c404181e7025a017c1c9851903e60a741da808b0686511a14ec083000a2c9458d945907922c9a0f9c365099a001430683130071079e02e81e7067a07cc14e433d800a020c91f85192692128c62084cd080a313214ec0830a3213340028c47080a314c141d45918b907ce0f3805f072607ca0f3c05d00be0014041923f0a322a8c55284a928b22ab455383c902222a6c1418a72836326844cf805d1842017c0d88a21071a0d9454f81e71172185446a8c0a83cf308c0418519000a51640968c2502222c7a0d8c1b11846017461080830a3200149a488b710460d940418005113a48a42f28c250cce0f2c5fb41b19846017461080830a321584002872d06ca1db40738a2129764d2445c86eb0f0e1c7460540e78a620a6c25e87c50c4a0334383863725d1) (ReplayFast.packedGroup 6 0x50c0988173028e1a3c1c989cd030b0a7c06b4173826203dc069807d12e23f7c14f839312fd04c607b80d300fa199400283d9026225c40b9818503f608241c985bb028216b40a1897f053e198c829418580fa19944c483d901a616fc09e85ad028642442cf881102ee1cac26e83c3128a04b473d891a82e704f409f814302e63d547bd82f11ef905ce0a0813d027e050c0b981851ece0bc47a94185800a04f409f81e3042a25fc7b183b702ed05ce0a0813d027e3d5c10a8f68826316ec0a0813d0b5a048619286630f5903de06980050b7e16ec0a0813d0b6a16b409080f70262288c4c783b90762051c4f0935f146904c607b807d02420f640698665000a050409e813f0262286c4bd814703221ecc51383c1076e27249af8a12826303dc03e812107b2034c3328005028204f41dc80d507624adc0b481770262051c7be832b12464d7c4964169827a050c0b1c10d069504c60bb827513b61ecc4f240f780fa04841ec80d301ee005409f8143290604f40ec807d0b7e005c2d68e490c561cac2b8810d02e503de09e807d02420f64069813f03b2199400285bb0b5a189c32e80f68243034c332813d027e058c0988a1b144604840028141027a04fc4bd81470d1e2724133845d0d16289c3d980850c31058e0698665000a16ec2d6865d01ee04c619d9586822f04343d240f7828204f451180f71442193c10e40d3802a01f433280050b7e16ec09e80170b5a050c1ed83e502f6034c511829b0cba03dc510864f21ee448c1608fd681a70a6c03e83db027a09cc0a180d3099200141f281170b5a16ec32e811b0262193c14a898c826301f41f2800507b6045c14a898e823743dc177912281a7001403e83db07ca045c2d685bf01a61cac294866502361d9c14a8177131e2624a3587b70dca263208dc6650e660a540bb4117827a04fc0a18147064a3e8c2438f5681a7034c03e40f7943628843db8a2281a704f41f28143018f043418c407d8b7e04f400b85ad0286034c03e80c70a4a1c7c39582de818f1f1c03ec00501a605040a180c706ea053c2dd813d0b5a10f4098807d022e046c1d68f93040619ec1a6407d802a05040a183750b7e16ec09e8017027e16b407b828f139a01f41f586f302f6284c177898680fb10f40a0813f08da01f2098c00501a605040a180c706ea053c21e813d0262251a0a7c387070228d2098c141027a00140e985ad0b7604a63e2865c818f031c09880d3000a16fc09e85ad02860f8c1ef81290f2e0e1c1c0872b14ca28d4a9f8735127e04b44b3413181a616fc09e85ad0286031c1ef87970e560f8c29240c7800a16ec0a0813d0b5a031a094c005028204f40a1843d1f7e43948378947058207ec1ef85e681ef05040a18375000a04f409f90db209a3ff47c9822901ee051c4e6828912fd046e08b80d3000a0e040a0814306ea04f400b83510de63ec41f582cd00fa1c7c79a411781a600141c08141027a005c0a1904d1ed60b0416690591e0a0fac1d6871f087903de09e81432539034e07b933b01a6027400285bb028216b40a18a0b0cba193c1a640f781a6027400285bb028204f42d68a0b0cba074c1f180950d461edc8da8a0081a700142dd8141027a16b414d80c78cc6074a062c015030a00ec15040b9a9ce0774677409d813a199467640a98b4a4d1204ec09d15a602a405c8a0701820f0ca7340c1802a4c9205cd2c516a2375446880fb022e00549628b51140e4c949628b511baa320c1b88ccf072e33cc00283c319ea494448786eb25b2337a054c12d16a102760188b51258a0054503958a8117005443440838e5e030c3b880f90fea211c42c88232a52544c47083590f3e019c0af8271190101f621e912c804b0054505958a8033058c28d4015810616e42d580050cbe00543d7802500320fccaa7807c803300942d985c10b7a022c2d585b9002a1534041865f000a0fec00c83930226043400682f50576282486a80398f4a4d6c1688f76804b02741ff83fd26f5005604e83ff07fa4dec04185b90b56197c002801503ea009402c87bd0cde022424640258b7200540fa80830b56197c002809d0afe0fec2de80190726042c089810d05ea0aec4d680d321aa413c3d2935b0f7a45cc168870f22c200944fe840313e9005604e857f0b82046c0548039002a006405493e3010616e42d5865f00fa0012054cdd5013a15fc461839307660d1419d83f30eb61d2443a408b8106027425b85f90f7614b2041c595013a15fc2dc85ab000a0a6c3d1866305ea074c1c9803880ff08347c7407d85ea074a02ecf7b1f1a0b4477140598d4e115c8248205219100e6085811301a500161b280590072502c38d8d652a7e0174a5780830aca030400289a3024a267a02ec03900fe016201cc08b00721ccc0458059007201740548a73154215c404183650aca030400280b900fa1ef42948a9f241a0b1c092829f07321c6c87783d90ec502e604185650182001403e8529153e25b438d812480bb16042b884c501fe0e4c99e9287076e02dc098873900b902a60458083025a252c01c80c500b20d9405c92930ae200e4041812d1642031c00285650182396c48188411296031458f832d01521ef429488e3266e25b456e831d1635031e00280830aca030472d8903108223f442c8847070604b41ca83c1077a2c6c58f8327053e0cb427082fb06a6))))) (q (q (q (ReplayFast.packedGroup 6 0x33c1ed8665037a027c2c580952231027e82e800508c21a7466693650ee6027c0fc82b6819f199405c40ad800a4cfc6f68deb02621eb2053c01d000a027499f86610cca0f941ec834307ce029c8ab90c904ee09ec5cd8bb317722ef40f691c91616022476e40a7802a0f9c1a183d907ca001404e933f0cc2005c33280a7177233bc13d81dd21661a74a3582c908c20cec0678ccd198e42341cb82f906a232047fa82572089029e1a183d907ca001404e933f0cc2005c2f887b706762ef46688cc904f642cc060839916a500761c9801c813743ac0e2401d814e0a5405383e5021a001400e8147013602b404880ea815b02441f483e50cc2199400280ad040624944f140ada8ce2a4c54b8a8d152a02548e440a7821a001400e809b014e19843d282d905ca4bf4823833b2a59007604d80a70cc2001400e80ad0f5a0f641f387ef12560d1419d80cf8cca482499b930102d102b600e86610cca0f941f48fa91f5e22a42c580951f49007608680a70cc21994191816301de3bcc16e8fd52a5a234400e83db07d20a3c04a82951f863f5c06a93930b16202a00ec0a70cc204340b180ef1de60b747ea91d92a5a02643898f89019e38ec0d48015003a0bb406f83230e320ccc42988570fd61f8440180ad009e04cc26690eb0e560d3c2d388731519033e33080a7013604340898005019e058c0778f891de60b747ea91d92a5a2344051871301be3dcc1918665010a024c757939304321cdc0bd872b0bb63f4436581ab157e08e41dc816e82f714a482791e3088e11120b1c015002e562a08bc2dd1eed03be04d8005021a19844f180e301be387404887a4819f0c8c27d850d1b3635d4077817a8137029c0b58661000a473c91981f1001a04342db8645013655dc067811302420a3c4508163022e366c19d80ef1b2205ee06f89e282c700140bd82d90676058a0bdcd79041235f20b1cdd1041237b208bcd7503ed029e00a80a70cc2005c0028163022e0f941ec935b0fde04343d282cd05a23ddc0f59325002a0f641f287af0cc2005c33280050ea60d141a1833b0e5205a426584c70c0a08744f1812d02f605d40c241eb87ca001433082d11eee0b341ec87ef0ea60d141118f891ee63f441a886c903d62b8a111c00513c602ac19f421d9f123f447b086c9032a08e20b4c2151285045e0538661000a05a408b41779b0a366c0ff8d8882d319840538163000a0f6c086816902ee3b847728eeb1de60d440d8d4251a2e193c68c41778cc2199469488a90b1602549ca416982d20b3416c8d290406412a0b4c41304063c0c1608f0082c705a40bb83e902c505de0028117a6b61eb4161811682d300141f283e726b624ac0868222814f1984002816902ee06c41f283e72a4a0434053935d043a088c6d0812084470b344358f18843b368c1668d7e814f0f9c05887a9001a16dc2d3810d043a14342a880a7002a151427d810d07ca005c332872b0ea60d0c8f181530036015c6ab421d801a169ca878120842b17bc09690ea836305dc0b48661000a08540d8821d000a198410a81b126d60fa40bb87a907d200140a3866503e2043414481531e6508769b583e90e2251ac3ea4215821a07cc0fb82150586363c09042159b1604820fbcd73024107ce6c88d8d058635d20d8c10d112620420bbc3db07b20f740b491cf0cc200140d881770226042c0f3810d102208246948d7c83cf157c450850504be543a0d8d5110782090a0bbc3db07b20f740b491cf0cc2005c332810b021a044c0f8800d0696204412983bf0b4e16dc322950f0e5622842af91e30a16366c6b794af07de1b0c11c416982d20f64063416982d205da0c7cb7d030b19445b7417b8676467a0bbc10d02e725ac4b9812082d30054002866102d2031c1f380170cca051c08681f1001a169c265834302a64d7429c8f5082d30f94063413187260482094c1f10512474a090d1cf0216044c42540f7852e0d0ca7540d78a723d4477b40d3857e13ca03ec1d30009005e2dd80d30b5a04a400a85bb002e01f406983e70b5a16fc1ee817b07d200140a0813d02861eb49ad87ef05de04344f482c30f49034e03e866501a6280450580d707b60f9407b87b70b12027207bc01501a616ec00b807d01ae0f942d685bf07b605ec4f48a0b000a05040a1839313d64b6c4e28291013a1974327811b22ad035e03e80d301ae25d407b8121072601f41ec8665140200144f5813113d20ce44688927025a253a098c13f027a25d430c8141062a271404282668243282c3328a01000a050409f85770f6e027419d8461244a27a44f58599138903de06980d712ea282c3328a01000a050409e813f024206442bb87b7013a118491280f6824300140a0813d027e561c1dc83b101ef271412889ea81af19940698a011416159400285bb028204f409f85ad0686076430486270c56027432e89ef0f6e193c0fb86d681a7035c1a180f701a60fd207bc0d701a601f41ec807d027a04fc0ec85bf0b5a050c089810d0632435431591be81af03dc069807d0cca00142dd8141027a16b409880d707b20f040b4812102ed035e07b80d300fa00142dd8141027a16b40a180d7072606144bf40d7800a051c00285bb0b5a035c3318141027a04fc3f782f91ec24d8c7aa40d7800a16ec0a0813d0b5a050c06b413181ee034c03e80050b76050409e813f0b5a) (ReplayFast.packedGroup 6 0xa9e09682a7094a2d22174c005169e320408e83b314810a9e2c5812d1fae2d1c98186e1105109961c9800503a6040c04b8db902db1f143824103800e3e24002839302c6151c0e981411bba0a0c04480931d5e38ec081809d097a12e4a51825501ea05b41a188c284ab38ec08785711de64c2c06e8fcb159652a4564416d800a074c6ee80f506da4fec52086f7023a085c0d68b0a8207058c002827704f6040c1a189328207058c7d488c301c62aca003c0050726001c105843d1f7e1f1499f809c81330014105843d1f7e024c7da86c500ab1f1404e4007800a0e4c0e98141013238b404980850b463aa402a80070766290408e8b490caa2d4a003cea91f0a22d4a4981f51f161244003847f04ca31fa02ac393000a021475480931f0a074c0a0834300aa01844618289081e22d4a498f831f1612448d7847f19b10266002839302c6151c0e981411bba0d24081810f01ea0ecc520809911860d0c17440998426050412a8db905aa3d547c58099014200b42fa8f7b05f205b415342e98086058c00282a1012e3aa408e8a7716162d240228651168e12f404e41039dc603749164081a37a0f1c081808085cf1cdc145831e85c70b8c1cf922b0a7655a2171c9832981005600a8a0e85a7005431142a1802a0a82164c0150b2d0b1e00a88448583005416442bf802a114a15dc01508810ab600a87688557005492142a9802a13fa07ec01501f90a7600a9434851b00548d6428b802a23d2144c01526590a0e00a920a84f300543fe4271802a0eaa12fc0152339097600a85c28037005400d425185360092121c387013908a61c38385175d08967158f53032e3da2111c20d044639f40c58e4e8447068c0c6900c843b08747e8820120f9087610682051ee1069610e81a50a2508767ac81991f41085e10b8fb7044a42a210bc217040e083486042179fa2082c7c3421183fa38aa101d09b218206647fa41f9812e18cc6b6803d0e0507de7de8fd504163e320f5c2e31efd07160c3856d0c6105fe0bf803d020906f633c8004831f0dac1f64185825a2b1a0b7c3930cca333467883a107362d3c4688cc6828b0e4c1984133a0963da41668f0281d713ec2858762819f005400b886881970e1456a409f85361982012c09f004a04cc053c015002e0bd48e985a70b52165a012c10d014e00140a283dd07ce0e4c0d886651152033c0998025013e05bc8dd88d102ea04b44f180eb1232032a0bac175031d05be48981ff0fae4dbc1a88f0f05ba423a0a2c09f22f60e4c00640cf82660f941f480cf013d04ce206809e814f027c20680a6819f1c8c0aa40a7813e029c00a91d305ea16a43d7801722f6165a053c025013e19841c980a7019e0c1489140a7813e1034053411b8b6e1252053c393013e507404f810d285e0f741f383e9072600948d18661014e445484d910d22423cbc82e821705ea474c16884cf0b52177c86982bb23764c0492d811b0112024c763816f28ce04ca08dd11d2232445c21783911a61029e08683dd07ce0fa41c98025013e468c33080a72376234408d82dd1e2a3d047a28f09042e0bd48e985df030e3d2c92d81451e8e10bc3658169850a233c30941459e8202240498ea302de3894099411b8726027c8dd88d1021a0f741f383e923461984863915f22aa51ec840821705ea474c2ef916f24b6046c8b4808902de3b6c099c11d14e9046e21786cb07222baa053c0a705ba0b0c87a40cf819e10348b940cf85ba0b147a788fb21ed029e7a68f23058a3cba03bcb49025a2b2a012c015013e474c20682f50b4e16a400b8597002a0f7403b80170f7a029c0129325015b4b0456a40a7a682027c8e9840d05ea169c2d480a70686177c04e933f23460dfc0678ce329da241c44f88ff015a3352067c015013a12a40029341013e474c20682f50b4e16a405383430bbe4cfc8d18145002e0dfc1c980ad2b16033c922878d120e227c47f85ff1591033e1bf888f1116209c482821125b209dc0b440ad80c2386203bc09f23a6103417a85a70b52029c04e933f234619941bf8cdd19de02b43de8cf100ee0e4c086904f11fa241c6668ce7104622344948e9d19ae0e4466340ad802a005c2cb40a7802a005c3d78596813f19843328005003a0274053809f023604cc3d780cf015a04341fa83c103e21e9406f81850f6e02bc668949119c106166779365062232020bdc393051905a63328ac7199a31e40968e8f168904ce00a8661003a001404e933f014e027c08d813307ba005c1c9810d02c64c940b487ef0f4a037c5638a7707421ef456b4169821a0e4c0b485070a0a05ac6bd8de31c060c6c12e41698226042c0868393026251b46be8e0501be2b1ca3f8a76826700147eb8e0f1c2243240fd81312105046e04f80a7003a027499f866107d204cc7eb817b07d20f6c8ab8393021a3d3c0b480df030a47e48c088d1158a08c408d4185851e0a5406a8415175d05ee1f48661003a027499f81331fae027c1f483db22ae0e4c0868f4f01be05a40bd91f911a22b1456b839b158d05ee14782950ce505a60d180911d4104ce00a83e907b6027c00e809d267e198400b8665019e04340b4869d059204cc5684169802a007408680cf07d20f6c04f809d267e198400b87b70d3a0b2456a813381223892077c397198d02b623080ce813f0074330809d267e029c05683e92246)) (q (ReplayFast.packedGroup 6 0x2a1207bc105004a0014034811101ee048c09681790b120c8c1a183452ac22a1413a8ab282f301a408280f70222048c096800501f20f640678ab315aa218c5654123873a231a07bc02505221f1413d80f723a60d0c31383f5123a1c04130935481ef044403480250d2209f4082800501ee05e40918bbd0caa2eca0bcc2910f8a05e40c88e071c12048213dc11100d20094348827d020a192413d856d02460cc40bc419187b2094c0c8417985221f14002936907b206444ab844f02f24eac722427ba3ca03da091c37f177e2ef4a3c89910aca188207bc2910f8a0d0c31380f703b20fd41308122820b0094034811104f6041213ec3990742332a13dc7c5000a005c096824b244a02bca2e81e304f60a6c38c8ac5024a2a140bf84e684f70d14a00888105590416012800500d20444096824b244a02bc0e881e3244a02bc3e2800502c60a6c38c8ac5024a04142738a848497058c56a87b315ad086e1a18692824b0d0c1254029802600a2088c069025a058c563406980d200a206fccd10f6e1724912809c80d3004c012402980d22d4c0148665169e00141c98b4501be2d5439b833b02222ccc171809d25422d1cab38b4881bf1c64014406996a600a43328b4f0f661c645aa4029969201a45aa800516a62d0c3328b4f06fe19540148393168901a60028393168a2d4c3b7802516920dfc912873303a22ccc20a81e300d21c6c13489071146037c5a6856701ce2d1a06fc7330f7e005c4e78727057e19f413883d9043501a6012859b27fa29dc086811300d22d24a4b840f20e23c1c1ec80df20b500a63d980291d3904463328b4f02222d543d9800507262d140928b431d3a243c37592d9169104963488024822319945a7816314ee14840028393168a4894341809d04fa2d2a076c53d0d2e1afc35040bd887a37f200ac5cb086e15a2009c01311a20e4c00b8583021a044c00a852b231502d6a62866280db001401280bd00da29f405a8b030f8203b205ec06d14fa02d4581837f000a2c041c28ae3076a02f2036c66516020a2c2b2806d013903b633089e30f7a040a036c06d05a62b8c13d811114422c0405a8b03024a1c6c38e87bd0e66092457c406d85a62b8c13d8b01000a0e140888a21016a2c0c3d780ed157e08b443083672a5201b457b8593054d0b4e05a8461160509ee0888a21000a2c041c28399004a19844f1912707c2090e3f88102822302d438c8b02816b2c0417487b3000a009457980b514420dc419d8a7d285a2afc1d4811115c603e44314111816a0dc453e8a21004a0ceca168abf0752001433089e30762090c89340b585d21ecc00289e30aca02d41778a7c816b0ba405a8101000a278c57980250b0a03ec9d08111157e2b8c1c2827a816b1cbc17487b3000a278c01285650eda24ec1788a7d01f64e841698abf15f20e9405a42f18f661594177c62f01390ba6332828b82c62bec1458a2106e22ddc19d87191aa60ba41d888c3066e32e433088a917d20ea4886832b01390ba61458a21067634741748cb9077200949cd42e98516288438c8d5306e22ddc1d080f91aa20ba400288631a8d0ba66a88005013a0e1c153c02508790a2e01280051aa2090c454828b16ee351c21e8d510cc2040c3de8d5328822812145cd511baa32e46a3866111520a2c081827b0f7a354a145cd510486001213dc43d09162812137c381004509961c083871a450956004825503fa07ec6c942559ba608046c3423784aa08dc860425583fa082c83e4237840a410a098cf15046e3cec6be8d7b000a474c09887a4846f001410391d31de5074e11b80050686474c52081d3235607d42db8343000a0cec230881f01e609d463b8c87074e2cca11bc0050686474c0e981f50b6e46ac45a8a41218a0cec23084af1fea08dc63b8c87074e207c5994119969e33c41d38cc6820710f48a540e5a666125c0448006813307b48e981bd25f60202003c01705421f0c0b180990126001c01186f70f2207a44994007800a074c3e180990972528c04981630a8e3774072820d245a082c0038e2d2a4a03740e18ee281cb00140e987c3013212e4a518093002e0a840b185471bba040c1038ec11bb239b412a945704ca2b445658a7715ae2b54566934102321db4072426581ba038c78a909b021e0d0c07a893127f6069c3784255aa4a032c06e8f150387043ca4240cb81962b1a081c00503a612e4a5184bd0126058c2a38ddd0f86001c71d82552a4a00342af85a70b6e041c20890d51de63f2c0fb84e501ba133c5674099800a025c0b6809902063f3204cc005041a02647c2416da2723ed410490a680ab00140e9849700aa0034340816c80ab025c00281630a8e377400b87c3076601540e1826e80ab001c002839303a605040b18db9116a096c1508213118629041f9834300aa083410490a71d7e0ba408e8077260602740fcc3c909a1015600280552272040e10390bc80ab00140e988b5042636e402a800500ee2ee4174827b1d8101de2548076800f00141c981d30282001c7c481031f9a07e413b827b0d723f4c6dc88b505423abc46182e9068612a45d941f9800e040c7e680050726058c2a381d30282377404e8265010a168c153824703871c0c0e18035010a058c0fc806307120a2c22a8449061e1452153ceaf013a3e247b0821f12ca3f44174858b1fae0a9c37092ed1565) (q (ReplayFast.packedGroup 6 0xa6c3308295000a03ec048808726124e1c4ea827c81030a3c1f183e9014a4c0404081f0814b0a6c33087bd0cca0a540b1829b04960a3c1f183eb07d200140488095010e09140fa85a70b5e16dc0aa862d0eae1d1c3a691ab03e2524c0a080ff25720894052855512aa2e343d5917703ba05d46aa8a611c0a382c11d8030814b144428185090816029405085c705ae088c04e8031267e062c11482351ec1089607f91ab2926050411687ab12aa102c05082d71265055600291ab292608bc0f8816301fe4ae40aa82250f5608b65d181751c1508968f4845b039e0894005817501c608b20aac0ff292605546f484af030201043d582af08be0ac405d81cf05ae0894424800b006205d471a81af047645b20bac17513c604b4454427d832e184213dc48f09221084374869a84f303ec0f281d1023a08ec5a0426b97020e145b342698f8a1982125c29523a508b62ea915c8317409c7e1818b221908a67638eaf03163ad2112d0ff223208347d240fb81f6135a0f2d41f090608340f2419782de171c11181f9044a065c1028f6084370de410d8205041a3dba10dd07b04023f32107c4f903463ee20fcce2b040a38ea0f2c695283d074683f914704023f4a082d49306da07c207dc0fb040a08047e140fb9eda083483940e586860fb206fc031082a2d141d18cc481a316a48bb40cba8ba06f205ad3311999026629480b480ab08a45de40078536001400787c526f20fdc1a18099000e568c8e9894727de0392003c00f26f20a6c00291d3128e4fbc0a681f100aa001a04cc099001e0a6c3e283f706864de43e18163000a10f406f945524360f048e980cb03a203444df817f0aad037e00787c3087a026414d87c507ee0d0c0b18547000a079419d80df2b4605fc01891d304ea03ec6778cdd130a19543c085571b4e3fd47fb80f50f06041207dc5fd025a092a06fc00f05361f141fb87c3067610f404c937902c6001406583d701a2037c66640d1870a4b046774099801e0a6c3e283f706864de43e18005002e375406887f326262344046809923a605f4a2e8557128e26fc0f285a312a24d7a018c0310cca3202018c00f000a07e4599808d11a200c407d8c8526022acc63e8521041e02743db934911721bac94083cf18f1083e0fc8b33011a003c18941f9825a058c55941e1897a13c20eed58705cd00663db80188237169c08d41bf85da194a09cc195027100560108014834b0c2495e419187ca0dba0bcc017053905be2e7816f1ed2083482e416f840208147d4415f82be361c6cc820b1b25057e0af8207041a376a0afcdf30412374a097c12f2179055671c81a502aa088c0cd81af1ead05561118e391c620664714412582aa057c0928e2c82bf08241058e3282ab39b471d82071d0d04be1068f84824b08347324123898203b2090c7090a9e1c0208fc48908d104461b49524817f1c5c3be403780c64e4401b405d80ba02fc78782cf1e2d02fe1668978816702fc05941058ae253ca07bc27923060aaa06bc00f01ae1d4c04140d7801e4e54a9680d681df1c4c86a40d781ae3bbc7e782dd1f49035e06b8f4905b63cb206bc2d905ca446a06ac8b323ed033e39f8320815f035c7cf80af21f102fe05f8fc705a23e5205fc2e5059a43b2059cf1f1dd60b3c7a1408381063f3c7cb82d11ddd020e04190f3059a3d22057c2e51e4d020e16782e51e4101ae1b1923280d3389c7174067851604b40364045852612e4346806b0e0e1c1431d8a148053127466e400f804a1f14012806900520114191800f2ac205bc3328393199a004c5a7839d244a3202007c0690cca01141a18bb907ca0e4c0078029000a09d46408067244a05ba033ce091c0e04849b44045801e019c022827307e9019e0348665072633340b7800f00d219941fa80b3052e320406a80ee808b003c014829b216d003e012839307b20e54034866500262d3c0228c810782003c678404580d219941c98ccd01f20e54014800519de218c66e4029804a00a41c987af0cca01a4677837f199a02bc0b781dd19e2033c3488cc7001e0c8c1ec834308662ee4672808310fe221c03486651772058c568829b000a33bc00b8cdd0ad61954022806719ae14c407384bd019a143c398870729421a1a033c465093211da022c0690cca0112007c0690cca1a44663816315a202fc14d8ccd01f20014677876f06fe003c5dc81f90652339407b811f00ce0c0466e887f11fa09a438d8155008b18243128cd70a46011424c8e9881ef01a4332816315a2331c5dc83290b121cbc14d8cef199a1dbc1bf87f70ff21ffc42d88f1122e04bca89879f03c2057c33384d304d618948f78cd7008a0214709400f81f21994034800519de1dbc1bf86270d262c1438d94c919ca04141ab82a3054a003ca9487f70dd603da007c66500d200146778a0313fe0dfc033931b19ba335c2b5865504d2119424c88fd037e003c277410580d219940028cef06fe216447e80f784d23372067c0690cca001467780af03ba33343b787af06fe32049b2822d10be216441288fd19ba1954134871b041e09d410d81e4815f1ebc38c802500d219946668cc7073203e40028cef244a07446409365024a2ee40b1827506ba0a6c81f832907b240ea034c39301ee00940828069022204b4002922503a21f1405781e3073a41dc1ec83db077a41240928275019e) (ReplayFast.packedGroup 6 0xe0419a4051803202040b180050f5e050c8558e8701c606a40368277038a29e40278ab90fbe0f0446183b910aa2bb456f8ad901f2014419a41c580fa1c34899802120d610dc218913f13da47bc0db808909824074768847b005a01940d3c047095a01c20d2d05d01c6397a0c7d13303fa41e20bfc1630f8e1f140ba8004828700140409103049e154a09cc081003200cc182807c826339b4071909a824703b411b820b040a1af482040ed81da1b1432b40eda26e1afc85340d3a15644fc7688139203902be855913f0d66451a050c02f015d01e635e86cb2155007600e80790e2600640028081024637740af8e41026202848e692bb021e56141b9957107120c1c15480d301da069421184d88263020400c80790e26007472081150ae2205c03c84812a9d048e00c808127de205a03cc03300f103b672081150142508a03dc07b290d0346092821703d206b40d38f890f0a3e32051c7772a4901ee0fb820d041242ba03cc079028605fc1f08081003203040b18665000a29040af8ddd00fa0d0c3ac87bd0f8a0bac3a4875b067605d4919813125ba034403d801b057209fc2d881251e4a03743cc8a7115320e9c543407b8bda001403e9233042e057c6ee814300220acc0518515292a03b40f7825d0842107409184c1039e018c03d809c81db001452080f303a6051c0f581951ec103462a485a1081e16942d385a91e4a07d415c940901461a6428a845108861e64076823880f3020400c816302fe0f8403e800502be37740a180a1020e043ca11801b01d20dcc069807926860cec068841082ff0064040807d031e05fa0ccc38b1e2a3a5484d418b840e19da0bfc019010201f4065800d0b6e375c15b41238c021084091416d962e1c74588407b80f640bc8b1801522b9052605b82ea826f36640ff8d86825f36e43814117822e04bc87a82cd1e9904be17282cf1e45045e7ea8ef305a23e62075c02d086e008400a804b04ee04dc3ec40e98022540c00640e7801e04343d681170f490276003809c81b3020c04e40d7827a050403e40d3a94a157a067c16d025e082c1038fcc817b020c00340b383f208341008e5e815f0664687409f80ae180c0034099817a36841068e0e811b0254296408381a62422034c6430c6e01f202fc3f100320fb202bc0a501421e5c003402980523392019c09f000a00cc08680eb23ca09a41f993ef1b2a043c08382551ac6015c07483430132024c8e3806311ee198a02bc661000e199400b8033021e041c08680eb23ca00140b1854704d20fcc01193ef07020e1c4a38057011a0efc3b083bb050605241a1846727ba162c29b855680af058c96880051b2a358c0b183b30762198433185d9068605fc3cc8640807b3e140c98f5c806700cc19883930cc24fbc3e283f2806703ac02f80330bc2015c01283e70e42005c08d803d0f061d4c22682ba80af00148f282551b2a00cc02f85e10cc601a408d8057082100ce0b18661000e017c0758033068602143308783022615248f282df01b20ae415b80110f8a1184ad1806303c24f3c0738637050100ce07591e525ba1e0c330818b002600cc19d82b6806703ac8f2805f06861e0c330818b001e0f9c05783d90166005c33292dd0646058c042809301ae1c1c04186370b16198c01982c700c6140428894a0806700cc01a82671016033c263418b822a39040b5c2df000d0366181801d07e501a63c180170bc253cc331857104be358a02fc0eb068603ac8f2805f00d21e0c1c980d9056e009400983d907ce044c085800f02c6005c19180d702d61e645448a8702660a7c0598de11bbe358c390416b807a060ca63817f0022025c36e868882672a24543839914e1036619d80ea80d3001400e894702c619843e1800726f2008c1c0838715fa2b942c583b12b46119c1a1817f038a2a5a02fc0eb000a017c8f285e102d60094390811b0e8a039c208405f81b203ac191818b004a044c1f391e50f06138c9f5834301ae017c00280690266037473081fb1cdd01a61c9800f000a0b94167833b056e210c02e405f86860f641c9800f03a20cec02f82b701561c74059805d00d23b847788ee5035a0d445e641d19dea037471e405f86860cec15b805d00d203747768ef100be10dc0d68bd2831703ac00283430ada05ae0e8818b02d603741088e2c83a307440ee80dd12b507764ae81fb1cad074677480dd1c65062e1038201265d05ae77181fd1dc103ae3308e0d004a042c086811301d61fec39085e10236358c208850b254103ae1c991e5022604340858025001e0c640b587c501d6101c47941339e2e07ec78640d78bb2198c440810b021a044c06b85811856358a06bc3930bb2198c31c863b0f060094376800f0cca04cc1ec848506760adc06b8753015e02cc2c5894282670e4c31c863b000a19941fa813302d60bf415b8d63077236046f7857d1b6a078c1fc4133801e04cc408831903f6364426a41558eba14541838230814b0b5c003401d84d20072040c7c50049007600c807d001e1f1400e4019800a09cc1f483eb07c60a3c125829b02c60a5433287bd0102029404f816f01f6024404a80870436079400c80fb010e079408e809506f605d42ac877b04f61a7c0e8827904762cf200cc163000a202c3398587101604740ba820f04d605541cf823b16ca2d7400c8b6282ab2cfc1c28b36814b)))) (q (q (ReplayFast.packedGroup 6 0x9241438737013d002e31391ef0016002402b80a5013e014c05d400b8012029402b834101750026004840d00d9002603d804f000a00cc03b8083021a00247bb83d90fde00941c987a5001e0b9401c80790226018c009805d0102199419d8343056e250c90485b10b6e1c5c2c5801125c6060c02284b901e600f40054009800a013c0198079021a044c085801300ee02041c98025067603343aa87532a5a478c090935b291a00242af408380ee005c1ec80c080f70f9403b4079881205dc10481fb1b91018e086806300ee1d4c048808100660094049870880c70e4c0b1807707ca00140278081001e0cec0498033004a00e4384865b24120044031401380ee01741ec801280ef0014128804f00ee00cc073407782160434089839304a2013c040800f07ea009401987ad0f4a0b0c9ad952d077a4aac8df811b01de02fc2ed82cb0242228202ec07700da017203bc07700bb0014019825100b901de38d8005081a474c8f28295009e0204842917303fe432a02ec04f010224ac02e892e80d707240ad405d809e020449588db0a3d013e002805d009e0e4c012829128b9013e1c981f100ba04a41f2800f0cca0a4c0bd8163009e01ac086817528e501760a28081001e044402e83d906be553c8e781f1047a169c03582f5021a044c08580c703ce51cc408820903e501760408393016207c41fa823d00d601743a987010049017600685a705ea0434007805d022e08240b9406383aa018a036c081014d019e2d381f480c31c4c3a980bc80a312ec208404f8e6e020411f8241062e21bc46f4009801e002408687a5059a04da009c06700661ebc0028017057e004c02785e900a1004e00b87af0d3a1dcca35863f00c21ebc682869d0a961ccc0338005002e0afc15e877304e20b0495781f1006649d4036834306760f9430287090fde04343d2800f0026024c2638799026604b40558b1080db1624033c0250f5e0014019804f081a014609e869d0ee651ac31f805080c31034028c2c923a5013e3d7869d28d618fc682800d0f5e1a742ae854b009e05e408a404fa4ea10f43d78d050d3a013c0a7838707020b04968404f81f601f414787af1a0a1c6406f402984ca0272013d1cf109500760b18665009e01440138081003200cc06b8005010a024c03083e12a9e169c32286470c86056c248801d1bba057c06785a30386020c05e80d900ee00a2030c0190066009c028808101ae030402783ed060a020400280191482007406180050102006404980cf02be377404281630cca1ef43e2874f06761d6c3a4875902ea01ec13f821700c64f3c030806d00ce0a2c24d8b7280db01e436584a91f120b8408c406180da01e43658f891d820b8408e8b48809f0d0c013804f00c101b60338b6c80c3020400c83ed00a2009c01980051bba057caa785af0b6e01a4323806d019604141d8808523261d3404f806080db009c040801907da094c0ec874d0032009c04083ed07720964019954f0c8e191403485b700a200140af8ddd01ae027c03080fd0abd01862b7809300c2033c24881ce80a3058c33280d1015a02040028033003201440af8ddd024a007401387c506860fb40ef81d70e9a094c03687970062041404b809d04ee15c4225810f02ea0662068c0ad004e020400c8051003a03441df8126815b009c040801900a2007405681ed01a3032c8d5930c818b04bc04b40c38ab6473a056c027010200cc00c805101ae1f1c3de87c5015a0fb4aa785a70b5e01a406185350555030e0028125018a05d4061823901a203e409880e3031503e654c8a93151a22742548a8f019e12d4208862d1516085c0578437040e3e0a068c0c3000a3ee47c48fa9070a09dc0718a8907662a0a062c00502ea1904061c0c3033e204a061d09b03463e22056c7c50f7a1f1c013808100660064028800502be377400e80d70f5e0f841a2833b0eb61d3c3a48759148202b416f80c50186043c0a4828d01ea0b5404b84e9007e09b432040c380f60e1c06882390c9e030a062c74f01020b7c03d875b02be37743d791c725965254136816d02ea18f41c380c39f720b3c86f40ad810224cc08c80d101590146182805080db05341d888c080a3009c027c08100320fb4024d17b2a9d009e0248081003204e41f6802707760efc019807d02ba01f406b82b50189012601380330032020406b85a2804f04e43e38019010200cc03e800502c605fc0138085012627b4024806123a5012603e93d90e1a54640698237009e41147608ff52172080c2e5842f00921284903404f83fa1b2c75d89651fc901268228ec11fea0194115802f0be601c43f48e58804f00640408033027201f401391a323a61034900402782fe0064040803302c604e41f683950f8e01f400287af0e1a1f1402880270262411473690b900da00840278ae715d212a44f6808909823b0423d8065005601243ec87e500e208cc0f190c50da62b7c3d0838915da2b64397857a809f01f438690b90042411421b8431218227b48f781b7011213040c38ff51d8211ec01680650456069a013c019010201f43868163000a1ebc0c781fd1b8e41746e18e5f034a06a4010806d04ee013c21b8431085610d483e89ed23de06dc04484c11fca3aec23d802d008e1f648e587e502ca009c03980c305ee1b3c47484f6809f058c002804f15721f7c461885515be) (ReplayFast.packedGroup 6 0x1d64121402d801200847dc90ab033e00da010c009215600b480e80210326065474393d9227d008600480151da200bc855800d228e4f0440c87e1006a1ae405791ef001244e40e581cd22063a1c225913300424ef201ac009002a3b4400691472782472c41590ab044e0a12016c0092156071c89f802d035a00da016c009001a071c057913f002a3b448559147005a00d474381350e1a44ca01ac0090002024c0da913917ae05642179132805b071c0048427001a02bc89f80151da242ac8a3822702d10036004800d203a00d40e38009227e002c004800d203a091c00a8ed120d6019485582191d0e00ac0d6803b04c2449c08e806f0fca20ac01682848077002485580350002003480e824720d63a1c00a8097007602a401f913300a2011201fc009000242ac01a800d203a091c8358e87002a025c01d869f015206b4768802b00ca0864010843700961f643f2806f02b604740d991270f420fda01dc009035a0054768802b00ca086423d84b500e21c343f391330fba008412640358012003480e824700f900360048035215600340c981891d0e00e69ec8fb8801b002400680379d0e002e049800a801b002401a85f7002a3b4401780011be637dc0218097089644cc010800d008e038c06e91031e7606ec03e8069116a047c01b869902a21d6408140378146070a006c009006a00542fb8ed12156087c01780010fb21f94436920f00fa01a400688b50692096c893811d075e01cc3c9847b0d3100d6004913f001242ac00480151da22594016c6c9004f00748a540158112002e00e80090a5a040a000c009005a42ac0438009002a000401a802d21560a4c9e49147030216bc013800b00ba55ac22d8e87226644e42188ed10cfe11fc651823303ea41aa016c00900163a1c013913300ba44e421880350042005400080391da200b40048e8704e644cc89c843100421a9489f8703035a4f2412b805320d500b635293d1042600b401b4039801209cc02e80150002098c381954b23de01f201ac009004e44cc0058e87002a00ec7688035097e013c081913f0dfa1b9c01c90aa806b005401d800b0536025a013c29b006a015c0048027002a04fc25e8289081d009e004800b006a0054020803f00b600247438df700c23ee4013807c80c31c342f5810924210176004805b897e011600e8102806b189472e402d801206a40cf910303763ee2005c091012600b40058702805b002400a803500024f2412b91d300f9005600486a5203a0054743804522664d6489f802d215602144b28ed0805b0024016901c808b002480e80151d0e01140488009227e005474390ab00b60214768405b8b961a9407040458012407400a800b1d0d00b600a80911d0d00560048015032606340cd90ab1f721c8c89f4015801200b400086a500b60114213801522661c347dc8e5d227e10e42e69139097e040c37e86e72156451c1108d0e802b00243528015086244fc027913880b70024010801f00b50116004802d00021a9402587e31166011489f80150276016e89981591f710116004804500121b8437c9147037242aa000c0090002189c89f400185321824000809300af007438440018012182402b8ed10532000403e8fb92156035c74381db004e091c25e9147026a44cc208930b0b4e0a240b881f480af002414c800100fa021404480c4809f002425f86f7020500060028009053242ac352804f227e00047438085036a3b444b2901c8003002402b80012265015e004804f0532035c2f5870d097a149c02d828880030024027913f053242ac00084bf0112040c76886e7007100060048299000242aa029c219006d013e00481b7203a4f6474382992156061c352819d228e1b84022c867020500f60048427086e10448994039826a451a01bc2852772059a013c009003e44e4352913f0e0610e42e68569048e4072012c01d003700241fb4017801222d4351401380120392000c00905ea16a42d3920f23a610348f2813d0002450c89f81ff01da41a404e941d03ea032400b801b296e440416282dd21ba004c79c40018012468c90791d323ca0004012802722721b2c21780371d0e021448c80d2806f00248d18025030e03ac80e81b32206038c4c54027801247948d1802523a6061c907812303fe419c2378027011e395a013c00905ea171404289191d7203847f04025801244cc0ff90648003002417a85c50b4e468c8e9813d283a07d410980c90036005c04294b71232000489790fd1d96405c36580a0802f002404b825901c9000600482f50b8a16a48e98187241e10348f28085296e246400080d32271000600480ed013a005c012842f08de0002012c00912ca3b3200bc0092042401416282dd1ffa3bec009c2af22ed00062f980010c1d002e00480930122004c382800527b201f49998ddd02be035c312883b001618743a987510e861a1c045803700c1004e002874d0015004600493e880170a6c005400f9fb208348b8400b8012189c8f7800f02d601f430b815f1bba002c3ac874b0c4a004405887050972055407484248023189c8f7800f00161d64004807d02d60dac9bc400f8012189c8f7807d02be37740058759020e043c07a93fb004d002e0048627002e47bc052805700161d1c3ab86f91bba057c0078009020e043c07b9422801f189472e93428017002431391ef0016)) (q (ReplayFast.packedGroup 5 0x11e2001c003002a432201ac037006a02cc9ef81af043900fe93a83b7002500260048b92807b00240af403b8012026201cc00902d500de004816e806b00240cb403180120162017c0090d45000e0048002805b002421e402b80124de2014c0091bb9009e0048fbe804b002403e40238012017a010c4b31a11006600487af0026187c003c0070171004e00480050042009421e8019002600747df894700060cc4000c2090001004e00480190026474a00cc009003200840028023004b02d41c383811a3d008600e8009004200140128385004500960048021000a00a40128027168900960108025000a23440058387013a193c3db8dd50fe626fc019817d206500961a18295004900a60108163030a00240028027870e008a010c0270042058c57240278012008400e800502c609bc56a4021825a0024010801d23a60a545224021801200cc002802b0042009c5a940219baa00cc0158009037a007446880050fe60a6c14a817d00420e040148cc90062015499f81e302c23f94819812b29cd00860048020805700240028cd116ca234467e8dd50fe606f464f829b052a06c45e6817d028e05847b040278702008600e8022803f00241f94015841601fa009c01d148900362a1828a8017002401140018012000400c808d0205000600490ab001a451c00080130042002c0ed81d70056002435b87592295004e000801303660092009c00900163a1c00081870026005476890ab001a451c7dc807d003e009c89f81350b9a44cc078842700ce1042013c02700560002013c0092156003401391468003002400980151da242ac0069147044e0004016913f015e2e9c0d08195035a06ac7dc901d1d0e440c02685a500d500b600490ab005a40740178e87006a062401c4035801200bc7438013002a3b44855800d228e089c0008ba70d72024c89c402f801200547688013215600348a382270002064c0138ba6805b002400980011be637dc1aa830d0b4e07d403e4013801200348a390ab0026009e35b8026802700840168013005700247dc800b1d0e007c00a8ed10056061c855800d228e089c0a591030382067480e401380120084016800b00fa076c1298012805b00240108fb9001a451c85580151da20004016913f034200bc89c847f17c6526c249849117ae13f42a48bdf094a163c145402f80123ee42e690ab034200348a380151da200046f88df5092e024c743802b003e04d48998bdf08ea221c0788427087610b401e840f005e011c06e80db1e76229c26d872d003a0af2017c5cd034203543f1402d801200847dc80151da242ac0069147044e00b40058e870056007c0a591030012) (q (ReplayFast.packedGroup 3 0x6fc7e1400980061994000801d002600cc0b180050036007c00a803f076601d41a1815323a6006413a814702ea3e22001c01d0cca004c01980050536002401595a30016009401e80290006524c8d5836b038600e2005c01d0cca004cad1945700120a6c01982f5037624da000c00105361994009800108c20a3c14a801d0066058c00291d301220254043802f0022005c01d800b0282524c8d5800f054208bc0e1800d02ea3d3c8b58ea101ba0402000c665006600740028001002a0124018401f876a005600e801e800703fc0ab8005292607d48d585b709024cf405b87ab032200a2000c003002a00040134015802a) (ReplayFast.packedGroup 2 0x2414a91d300120a3c14a80030cca0004016801d002600cc0b180050016008c39a803f0762026c0a98091006a12bc1118007065605d47d4400b8cca004c230800907be0a540018665000200b4009800502a60cec3558007028e0e1c0108009051e000c00086650066058c002821502ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35005 : (runProg 6 (evenMask 217) (s35005,get4 s35005 0) p35005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h90 h96 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,Z7518,(R u1 Z3 1)⟩,⟨Z1100,(R Z4450 u90 90),Z1100,Z1100⟩,⟨Z1731,(R Z5425 u86 86),Z1731,Z1731⟩,⟨(R u113 Z2613 113),Z6600,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z346,Z3653,Z7628,Z346⟩,⟨(R Z1224 u8 8),(R Z4937 u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2017,(R Z5516 u90 90),Z2017,Z2017⟩,⟨Z2817,Z6849,Z2817,Z2817⟩⟩,⟨⟨(R u109 Z657 109),Z3875,Z7736,(R u109 Z657 109)⟩,⟨Z1385,(R Z5052 u126 126),Z1385,Z1385⟩,⟨(R u107 Z2230 107),(R Z5681 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2888,Z7216,Z2888,Z2888⟩⟩,⟨⟨Z985,Z4272,Z985,Z985⟩,⟨Z1524,(R Z5312 u126 126),Z1524,Z1524⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6296,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3171,Z7426,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7537,(R u1 Z39 1)⟩,⟨Z1155,Z4500,Z1155,Z1155⟩,⟨(R u107 Z1827 107),(R Z5445 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2668 124),Z6755,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,Z7651,(R u65 Z440 65)⟩,⟨Z1261,(R Z4955 u86 86),Z1261,Z1261⟩,⟨Z2055,Z5541,Z2055,Z2055⟩,⟨Z2838,Z6880,Z2838,Z2838⟩⟩,⟨⟨Z767,(R Z4064 u86 86),Z7764,Z767⟩,⟨Z1412,(R Z5211 u86 86),Z1412,Z1412⟩,⟨(R u43 Z2249 43),Z5746,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2970 u60 60),Z7242,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z1002,(R Z4324 u86 86),Z1002,Z1002⟩,⟨Z1588,(R Z5332 u102 102),Z1588,Z1588⟩,⟨(R u49 Z2499 49),Z6346,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3246,Z7444,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7572,(R u65 Z130 65)⟩,⟨Z1176,Z4608,Z1176,Z1176⟩,⟨Z1863,(R (R Z5473 u86 86) u102 102),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3763,Z7678,(R u43 Z522 43)⟩,⟨Z1309,(R Z4977 u126 126),Z1309,Z1309⟩,⟨(R Z2096 u102 102),Z5583,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2854,Z7114,Z2854,Z2854⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4116 u126 126),Z7788,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1449 124),Z5234,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2311 45),(R Z5824 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),Z7268,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1024,(R Z4366 u86 86),Z1024,Z1024⟩,⟨(R u96 Z1607 96),Z5352,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2520 113),Z6430,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u96 Z3300 96),Z7463,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3595,Z7595,(R u72 Z186 72)⟩,⟨Z1192,(R Z4688 u126 126),Z1192,Z1192⟩,⟨Z1889,(R Z5493 u86 86),Z1889,Z1889⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z6816,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z579,Z3823,Z7702,Z579⟩,⟨Z1325,Z5007,Z1325,Z1325⟩,⟨Z2203,(R (R (R Z5630 u90 90) u102 102) u126 126),Z2203,Z2203⟩,⟨Z2871,Z7189,Z2871,Z2871⟩⟩,⟨⟨Z941,Z4235,Z7829,Z941⟩,⟨Z1496,Z5263,Z1496,Z1496⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3100 124),Z7407,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1042,(R Z4414 u126 126),Z1042,Z1042⟩,⟨(R u96 Z1658 96),Z5398,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,Z7492,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7525,(R u1 Z9 1)⟩,⟨Z1108,(R Z4456 u90 90),Z1108,Z1108⟩,⟨Z1754,(R Z5430 u86 86),Z1754,Z1754⟩,⟨Z2628,Z6628,Z2628,Z2628⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3672,Z7634,(R u72 (R u70 Z383 70) 72)⟩,⟨(R u96 Z1232 96),Z4941,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z5521,Z2025,Z2025⟩,⟨Z2821,Z6853,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z703 78),Z3879,Z7740,(R u78 Z703 78)⟩,⟨Z1390,Z5194,Z1390,Z1390⟩,⟨(R u107 Z2235 107),(R Z5700 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2892,Z7223,Z2892,Z2892⟩⟩,⟨⟨Z990,Z4294,Z990,Z990⟩,⟨(R (R Z1540 u14 14) u32 32),(R Z5316 u86 86),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u16 Z2454 16),Z6304,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3180,Z7430,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7543,Z88⟩,⟨Z1159,Z4512,Z1159,Z1159⟩,⟨Z1840,(R Z5449 u86 86),Z1840,Z1840⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨Z459,Z3719,Z7655,Z459⟩,⟨Z1276,(R Z4960 u86 86),Z1276,Z1276⟩,⟨Z2063,(R Z5560 u102 102),Z2063,Z2063⟩,⟨Z2842,Z7070,Z2842,Z2842⟩⟩,⟨⟨(R Z775 u80 80),(R Z4072 u90 90),Z7773,(R Z775 u80 80)⟩,⟨Z1421,(R Z5216 u86 86),Z1421,Z1421⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5791 u102 102),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2986 124),Z7248,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z1006,(R Z4336 u86 86),Z1006,Z1006⟩,⟨Z1592,(R Z5338 u126 126),Z1592,Z1592⟩,⟨(R u113 Z2508 113),Z6364,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z7449,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3574,Z7577,(R Z163 u8 8)⟩,⟨Z1180,(R Z4628 u102 102),Z1180,Z1180⟩,⟨Z1873,(R (R Z5479 u86 86) u126 126),Z1873,Z1873⟩,⟨Z2734,Z6798,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z547 107),Z3773,Z7684,(R u107 Z547 107)⟩,⟨Z1313,(R Z4982 u90 90),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5596 u90 90) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2858,Z7134,Z2858,Z2858⟩⟩,⟨⟨Z898,(R Z4194 u86 86),Z7792,Z898⟩,⟨Z1466,(R (R Z5239 u90 90) u102 102),Z1466,Z1466⟩,⟨(R u109 Z2315 109),(R (R Z5830 u102 102) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3085 124),Z7281,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1029,Z4374,Z1029,Z1029⟩,⟨Z1611,Z5368,Z1611,Z1611⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7467,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z315,Z3601,Z7600,Z315⟩,⟨Z1196,Z4708,Z1196,Z1196⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5498 u86 86),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2795,Z6823,Z2795,Z2795⟩⟩,⟨⟨Z605,Z3829,Z7708,Z605⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨(R u43 Z2212 43),(R (R Z5641 u90 90) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2875,Z7193,Z2875,Z2875⟩⟩,⟨⟨Z959,(R Z4248 u126 126),Z7838,Z959⟩,⟨Z1501,(R Z5286 u102 102),Z1501,Z1501⟩,⟨(R u45 Z2335 45),Z6112,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3104 124),Z7413,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1065,(R Z4422 u90 90),Z1065,Z1065⟩,⟨(R u96 Z1666 96),Z5408,(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3388,Z7501,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7529,(R u65 Z25 65)⟩,⟨(R Z1121 u6 6),(R Z4468 u90 90),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R (R Z5435 u86 86) u90 90) u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R Z2652 u60 60),Z6700,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3680,Z7642,(R u72 (R u70 Z391 70) 72)⟩,⟨(R u96 Z1236 96),Z4946,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2046,Z5528,Z2046,Z2046⟩,⟨Z2828,Z6858,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z716 78),Z3883,Z7746,(R u78 Z716 78)⟩,⟨Z1397,Z5202,Z1397,Z1397⟩,⟨(R u107 Z2239 107),(R Z5707 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2924 113),Z7228,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z994,(R Z4308 u126 126),Z994,Z994⟩,⟨(R (R Z1545 u14 14) u32 32),(R Z5321 u86 86),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R Z2484 u80 80),Z6312,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3184,Z7434,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3548,Z7561,(R u65 Z115 65)⟩,⟨Z1163,Z4536,Z1163,Z1163⟩,⟨Z1850,(R Z5455 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6783,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3735,Z7659,(R Z484 u14 14)⟩,⟨Z1293,(R Z4965 u86 86),Z1293,Z1293⟩,⟨Z2080,Z5568,Z2080,Z2080⟩,⟨Z2846,Z7086,Z2846,Z2846⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),Z4088,Z7777,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32)⟩,⟨(R Z1437 u60 60),(R Z5221 u86 86),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5803,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7255,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1016,(R Z4346 u86 86),Z1016,Z1016⟩,⟨(R u96 Z1599 96),(R Z5343 u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3266,Z7453,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3581,Z7582,(R Z167 u8 8)⟩,⟨Z1184,(R Z4648 u102 102),Z1184,Z1184⟩,⟨Z1878,(R (R Z5483 u86 86) u102 102),Z1878,Z1878⟩,⟨Z2750,Z6805,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z556 107),Z3797,Z7691,(R u107 Z556 107)⟩,⟨Z1317,(R Z4986 u90 90),Z1317,Z1317⟩,⟨Z2176,(R (R Z5606 u90 90) u126 126),Z2176,Z2176⟩,⟨Z2862,Z7141,Z2862,Z2862⟩⟩,⟨⟨Z907,(R Z4204 u90 90),Z7811,Z907⟩,⟨Z1477,(R Z5243 u90 90),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R Z5864 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3092 124),Z7292,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1033,Z4386,Z1033,Z1033⟩,⟨Z1615,(R Z5382 u102 102),Z1615,Z1615⟩,⟨(R u49 Z2529 49),Z6456,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z7479,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3613,Z7605,(R Z323 u8 8)⟩,⟨Z1200,Z4921,Z1200,Z1200⟩,⟨Z1964,(R (R Z5504 u86 86) u126 126),Z1964,Z1964⟩,⟨Z2804,Z6828,Z2804,Z2804⟩⟩,⟨⟨Z615,Z3847,Z7719,Z615⟩,⟨Z1362,(R Z5030 u102 102),Z1362,Z1362⟩,⟨(R u43 Z2217 43),(R Z5646 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2880,Z7197,Z2880,Z2880⟩⟩,⟨⟨Z968,Z4258,Z7850,Z968⟩,⟨Z1509,Z5293,Z1509,Z1509⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6160,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3121 45),Z7418,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z4436 u90 90),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u96 (R Z1674 u80 80) 96),Z5414,(R u96 (R Z1674 u80 80) 96),(R u96 (R Z1674 u80 80) 96)⟩,⟨(R u49 Z2576 49),Z6585,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,Z7506,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,Z7533,(R u65 Z32 65)⟩,⟨Z1151,Z4488,Z1151,Z1151⟩,⟨(R u43 Z1789 43),(R (R Z5439 u86 86) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2662 124),Z6740,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z3694,Z7647,Z406⟩,⟨(R u72 Z1246 72),Z4951,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2050,Z5535,Z2050,Z2050⟩,⟨Z2834,Z6870,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z726 16),Z4056,Z7755,(R u16 Z726 16)⟩,⟨Z1408,Z5207,Z1408,Z1408⟩,⟨(R u43 Z2243 43),(R (R Z5730 u102 102) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,Z7237,Z2942,Z2942⟩⟩,⟨⟨Z998,(R Z4316 u86 86),Z998,Z998⟩,⟨Z1584,(R Z5326 u86 86),Z1584,Z1584⟩,⟨(R u49 Z2491 49),Z6334,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3234,Z7440,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3555,Z7567,(R u65 Z125 65)⟩,⟨Z1167,Z4552,Z1167,Z1167⟩,⟨Z1856,(R Z5459 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z6788,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3759,Z7669,(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),Z4970,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u72 Z2085 72),Z5577,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2850,Z7098,Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4104,Z7783,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1445 96),Z5228,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2300 45),(R Z5817 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7260,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1020,(R Z4354 u86 86),Z1020,Z1020⟩,⟨(R u96 Z1603 96),(R Z5347 u90 90),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2516 113),Z6416,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3295 124),Z7457,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z176,Z3589,Z7588,Z176⟩,⟨Z1188,(R Z4668 u126 126),Z1188,Z1188⟩,⟨Z1885,(R Z5488 u86 86),Z1885,Z1885⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨Z565,Z3816,Z7696,Z565⟩,⟨Z1321,Z4993,Z1321,Z1321⟩,⟨Z2197,(R (R Z5625 u90 90) u102 102),Z2197,Z2197⟩,⟨Z2867,Z7167,Z2867,Z2867⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4220,Z7816,(R (R Z932 u66 66) u86 86)⟩,⟨Z1490,Z5254,Z1490,Z1490⟩,⟨(R u109 Z2325 109),Z5978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3096 124),Z7402,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1037,Z4396,Z1037,Z1037⟩,⟨(R u96 Z1652 96),(R Z5388 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2549 113),Z6477,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,Z7487,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3637,Z7614,(R u72 Z333 72)⟩,⟨Z1208,Z4928,Z1208,Z1208⟩,⟨(R Z1969 u6 6),(R Z5510 u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2810,Z6842,Z2810,Z2810⟩⟩,⟨⟨(R u45 Z634 45),Z3866,Z7732,(R u45 Z634 45)⟩,⟨Z1371,Z5043,Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z5658,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2884,Z7205,Z2884,Z2884⟩⟩,⟨⟨Z981,(R Z4264 u90 90),Z981,Z981⟩,⟨Z1515,(R Z5305 u126 126),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6188,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),Z7422,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1094 u69 69),(R Z4444 u90 90),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5420 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6590,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z7511,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3473,Z7521,(R u1 Z5 1)⟩,⟨Z1102,(R Z4451 u90 90),Z1102,Z1102⟩,⟨Z1742,(R Z5426 u86 86),Z1742,Z1742⟩,⟨(R u113 Z2614 113),Z6614,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3654,Z7629,(R Z352 u69 69)⟩,⟨(R (R Z1225 u8 8) u32 32),Z4938,(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2018,(R Z5517 u90 90),Z2018,Z2018⟩,⟨Z2818,Z6850,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z660 109),Z3876,Z7737,(R u109 Z660 109)⟩,⟨Z1387,Z5053,Z1387,Z1387⟩,⟨(R u107 Z2232 107),(R Z5683 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2889,Z7217,Z2889,Z2889⟩⟩,⟨⟨Z986,(R Z4284 u102 102),Z986,Z986⟩,⟨Z1526,(R Z5313 u86 86),Z1526,Z1526⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6298,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3173,Z7427,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7538,(R u1 Z43 1)⟩,⟨Z1156,(R Z4506 u126 126),Z1156,Z1156⟩,⟨(R u107 Z1828 107),(R (R Z5446 u86 86) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2669 124),Z6758,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,Z7652,(R u65 Z446 65)⟩,⟨Z1266,(R Z4957 u86 86),Z1266,Z1266⟩,⟨Z2057,Z5552,Z2057,Z2057⟩,⟨Z2839,Z7049,Z2839,Z2839⟩⟩,⟨⟨(R Z772 u80 80),Z4066,Z7765,(R Z772 u80 80)⟩,⟨Z1413,(R Z5213 u86 86),Z1413,Z1413⟩,⟨(R u43 Z2251 43),(R Z5748 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2971,Z7244,Z2971,Z2971⟩⟩,⟨⟨Z1003,(R Z4326 u86 86),Z1003,Z1003⟩,⟨Z1589,Z5333,Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z6348,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,Z7445,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7573,Z141⟩,⟨Z1177,(R Z4616 u126 126),Z1177,Z1177⟩,⟨Z1864,(R Z5474 u86 86),Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6794,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3765,Z7679,(R u43 Z531 43)⟩,⟨Z1310,Z4978,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5586 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2855,Z7125,Z2855,Z2855⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4120,Z7789,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z5235 u90 90),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u45 Z2312 45),(R (R Z5826 u102 102) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),Z7270,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1025,(R Z4368 u86 86),Z1025,Z1025⟩,⟨(R u96 Z1608 96),Z5358,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2521 113),Z6433,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3307 124),Z7464,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3596,Z7597,(R Z191 u66 66)⟩,⟨Z1193,Z4696,Z1193,Z1193⟩,⟨Z1890,(R Z5494 u86 86),Z1890,Z1890⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6819,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u16 Z582 16),Z3825,Z7703,(R u16 Z582 16)⟩,⟨Z1326,Z5008,Z1326,Z1326⟩,⟨Z2204,(R (R Z5631 u90 90) u102 102),Z2204,Z2204⟩,⟨Z2872,Z7190,Z2872,Z2872⟩⟩,⟨⟨Z945,Z4236,Z7833,Z945⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨(R u45 Z2331 45),Z6007,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3101 124),Z7410,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1044,(R Z4416 u126 126),Z1044,Z1044⟩,⟨(R u96 Z1660 96),Z5399,(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨(R u113 Z2554 113),Z6518,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,Z7493,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z7526,(R u1 Z14 1)⟩,⟨Z1110,(R (R Z4462 u90 90) u126 126),Z1110,Z1110⟩,⟨Z1755,(R (R Z5431 u86 86) u90 90),Z1755,Z1755⟩,⟨Z2647,Z6692,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z385 72),Z3675,Z7635,(R u72 Z385 72)⟩,⟨(R u72 Z1233 72),Z4943,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2041,(R Z5524 u102 102),Z2041,Z2041⟩,⟨Z2822,Z6854,Z2822,Z2822⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3880,Z7743,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1391,(R Z5195 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2236 107),Z5701,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,Z7224,Z2893,Z2893⟩⟩,⟨⟨Z991,Z4296,Z991,Z991⟩,⟨(R Z1541 u32 32),(R Z5318 u86 86),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u16 Z2455 16),Z6306,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3181,Z7431,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z7544,(R u1 Z89 1)⟩,⟨Z1160,Z4520,Z1160,Z1160⟩,⟨Z1841,(R Z5450 u86 86),Z1841,Z1841⟩,⟨(R u124 Z2674 124),Z6780,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z475,Z3721,Z7656,Z475⟩,⟨Z1278,(R Z4961 u86 86),Z1278,Z1278⟩,⟨Z2066,(R Z5561 u102 102),Z2066,Z2066⟩,⟨Z2843,Z7073,Z2843,Z2843⟩⟩,⟨⟨Z776,Z4076,Z7774,Z776⟩,⟨Z1427,(R Z5217 u86 86),Z1427,Z1427⟩,⟨(R u107 Z2272 107),(R Z5792 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7249,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1007,(R (R Z4338 u86 86) u102 102),Z1007,Z1007⟩,⟨(R Z1593 u32 32),Z5339,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2509 113),Z6366,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3262,Z7450,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3575,Z7578,(R Z164 u8 8)⟩,⟨Z1181,(R Z4632 u102 102),Z1181,Z1181⟩,⟨Z1875,(R Z5480 u86 86),Z1875,Z1875⟩,⟨Z2742,Z6800,Z2742,Z2742⟩⟩,⟨⟨(R u107 Z548 107),Z3793,Z7687,(R u107 Z548 107)⟩,⟨Z1314,(R (R Z4983 u90 90) u102 102),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5597 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,Z7138,Z2859,Z2859⟩⟩,⟨⟨Z904,(R Z4196 u86 86),Z7793,Z904⟩,⟨Z1467,(R Z5240 u90 90),Z1467,Z1467⟩,⟨(R u109 Z2316 109),Z5843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3087 124),Z7283,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1030,Z4376,Z1030,Z1030⟩,⟨Z1612,Z5369,Z1612,Z1612⟩,⟨(R u49 Z2525 49),Z6438,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,Z7470,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z318,Z3602,Z7601,Z318⟩,⟨Z1197,(R Z4716 u126 126),Z1197,Z1197⟩,⟨Z1944,(R Z5499 u86 86),Z1944,Z1944⟩,⟨Z2796,Z6824,Z2796,Z2796⟩⟩,⟨⟨(R Z612 u80 80),Z3830,Z7709,(R Z612 u80 80)⟩,⟨Z1333,Z5025,Z1333,Z1333⟩,⟨(R u43 Z2213 43),(R Z5642 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,Z7194,Z2877,Z2877⟩⟩,⟨⟨Z960,Z4252,Z7839,Z960⟩,⟨Z1503,(R Z5287 u102 102),Z1503,Z1503⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z7414,Z3105,Z3105⟩⟩,⟨⟨Z1067,(R Z4426 u90 90),Z1067,Z1067⟩,⟨(R u96 Z1669 96),(R Z5410 u126 126),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3413,Z7502,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7530,(R u65 Z26 65)⟩,⟨Z1148,Z4470,Z1148,Z1148⟩,⟨(R Z1781 u66 66),(R (R Z5436 u86 86) u90 90),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R Z2653 u60 60),Z6735,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3682,Z7643,(R u72 (R u70 Z392 70) 72)⟩,⟨(R u72 Z1237 72),Z4947,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2047,(R Z5530 u126 126),Z2047,Z2047⟩,⟨Z2830,Z6863,Z2830,Z2830⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3884,Z7747,(R u78 (R u70 Z717 70) 78)⟩,⟨Z1400,Z5203,Z1400,Z1400⟩,⟨(R u107 Z2240 107),Z5720,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2928 113),Z7229,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z995,Z4310,Z995,Z995⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z5322 u86 86),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R Z2485 u80 80),Z6314,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3211,Z7435,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z7563,(R u65 Z116 65)⟩,⟨Z1164,Z4540,Z1164,Z1164⟩,⟨Z1851,(R (R Z5456 u86 86) u102 102),Z1851,Z1851⟩,⟨(R u49 Z2688 49),Z6784,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3739,Z7663,(R u78 Z486 78)⟩,⟨Z1299,(R Z4966 u90 90),Z1299,Z1299⟩,⟨Z2081,Z5572,Z2081,Z2081⟩,⟨Z2847,Z7087,Z2847,Z2847⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u32 32),(R Z4092 u102 102),Z7778,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u32 32)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5222 u90 90),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u107 Z2277 107),Z5807,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7256,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1017,(R Z4348 u86 86),Z1017,Z1017⟩,⟨(R u96 Z1600 96),(R (R Z5344 u90 90) u102 102),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2513 113),Z6410,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3267,Z7454,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3582,Z7584,(R u72 Z172 72)⟩,⟨Z1185,Z4652,Z1185,Z1185⟩,⟨Z1879,(R (R Z5484 u86 86) u102 102),Z1879,Z1879⟩,⟨Z2751,Z6806,Z2751,Z2751⟩⟩,⟨⟨(R u107 Z557 107),Z3799,Z7693,(R u107 Z557 107)⟩,⟨Z1318,(R Z4987 u90 90),Z1318,Z1318⟩,⟨Z2177,(R Z5607 u90 90),Z2177,Z2177⟩,⟨Z2864,Z7142,Z2864,Z2864⟩⟩,⟨⟨Z908,Z4206,Z7812,Z908⟩,⟨Z1487,(R (R Z5245 u90 90) u126 126),Z1487,Z1487⟩,⟨(R u109 Z2322 109),Z5865,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3093 124),Z7398,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1034,Z4388,Z1034,Z1034⟩,⟨Z1616,Z5384,Z1616,Z1616⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z7483,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3620,Z7608,(R Z325 u8 8)⟩,⟨Z1201,(R Z4922 u86 86),Z1201,Z1201⟩,⟨(R Z1965 u6 6),(R Z5505 u86 86),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨(R Z616 u80 80),Z3848,Z7721,(R Z616 u80 80)⟩,⟨Z1365,(R Z5032 u102 102),Z1365,Z1365⟩,⟨(R u43 Z2222 43),(R (R Z5648 u90 90) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,Z7198,Z2881,Z2881⟩⟩,⟨⟨Z970,Z4260,Z7851,Z970⟩,⟨Z1510,Z5294,Z1510,Z1510⟩,⟨Z2382,Z6174,Z2382,Z2382⟩,⟨(R u109 Z3143 109),Z7419,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z1090 u86 86),(R (R Z4438 u90 90) u102 102),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u96 (R Z1675 u80 80) 96),(R Z5417 u126 126),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R u49 Z2579 49),Z6586,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3439,Z7507,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3506,Z7534,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1152,Z4494,Z1152,Z1152⟩,⟨(R u107 Z1815 107),(R (R (R Z5441 u86 86) u90 90) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2663 124),Z6742,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3696,Z7648,(R u1 Z414 1)⟩,⟨(R u96 (R u72 Z1247 72) 96),(R Z4952 u86 86),(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨Z2051,Z5536,Z2051,Z2051⟩,⟨Z2835,Z6871,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z729 16),Z4058,Z7757,(R u16 Z729 16)⟩,⟨Z1409,(R Z5208 u86 86),Z1409,Z1409⟩,⟨(R u43 Z2244 43),Z5739,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,Z7238,Z2946,Z2946⟩⟩,⟨⟨Z999,(R (R Z4318 u86 86) u90 90),Z999,Z999⟩,⟨Z1585,(R Z5327 u90 90),Z1585,Z1585⟩,⟨(R u49 Z2492 49),Z6336,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3235,Z7441,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,Z7568,(R u65 Z126 65)⟩,⟨Z1168,(R Z4592 u102 102),Z1168,Z1168⟩,⟨Z1857,(R Z5460 u86 86),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6789,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3760,Z7673,(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1305 u90 90),(R Z4971 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u72 Z2093 72),(R Z5579 u126 126),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2851,Z7103,Z2851,Z2851⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4106,Z7784,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5230,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u45 Z2301 45),(R Z5818 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),Z7261,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1021,(R Z4356 u86 86),Z1021,Z1021⟩,⟨(R u96 Z1604 96),(R Z5348 u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2517 113),Z6418,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3296 124),Z7458,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z177,Z3591,Z7590,Z177⟩,⟨Z1189,Z4672,Z1189,Z1189⟩,⟨Z1886,(R Z5489 u86 86),Z1886,Z1886⟩,⟨(R (R Z2781 u102 102) u126 126),Z6811,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),Z3818,Z7697,(R u16 Z570 16)⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨Z2199,(R (R Z5626 u90 90) u102 102),Z2199,Z2199⟩,⟨Z2868,Z7168,Z2868,Z2868⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z4224 u102 102),Z7817,(R (R Z933 u66 66) u90 90)⟩,⟨Z1492,Z5257,Z1492,Z1492⟩,⟨(R u109 Z2326 109),Z5984,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3097 124),Z7403,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1038,Z4402,Z1038,Z1038⟩,⟨(R u96 Z1653 96),Z5389,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,Z7488,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3639,Z7619,(R u72 Z334 72)⟩,⟨Z1214,Z4932,Z1214,Z1214⟩,⟨Z1996,(R Z5512 u90 90),Z1996,Z1996⟩,⟨Z2813,Z6843,Z2813,Z2813⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3868,Z7733,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1381,Z5047,Z1381,Z1381⟩,⟨(R u107 Z2227 107),Z5659,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,Z7206,Z2885,Z2885⟩⟩,⟨⟨Z982,Z4266,Z982,Z982⟩,⟨Z1516,Z5306,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6218,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),Z7423,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1096,(R Z4446 u90 90),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5422 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z6597,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,Z7512,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z7522,(R u1 Z7 1)⟩,⟨Z1104,(R Z4452 u90 90),Z1104,Z1104⟩,⟨Z1743,(R Z5427 u86 86),Z1743,Z1743⟩,⟨(R u113 Z2616 113),Z6616,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3658,Z7632,(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R Z4939 u90 90),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2020,(R (R Z5519 u90 90) u126 126),Z2020,Z2020⟩,⟨Z2819,Z6851,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z3877,Z7738,(R u109 Z663 109)⟩,⟨Z1388,(R Z5056 u126 126),Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z5689,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2890,Z7218,Z2890,Z2890⟩⟩,⟨⟨Z988,Z4288,Z988,Z988⟩,⟨Z1528,(R (R Z5314 u86 86) u90 90),Z1528,Z1528⟩,⟨Z2435,Z6300,Z2435,Z2435⟩,⟨Z3176,Z7428,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7541,(R u1 Z44 1)⟩,⟨Z1157,(R Z4508 u126 126),Z1157,Z1157⟩,⟨Z1833,(R Z5447 u86 86),Z1833,Z1833⟩,⟨(R u124 Z2671 124),Z6760,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3715,Z7653,(R u65 Z449 65)⟩,⟨Z1267,(R (R Z4958 u86 86) u102 102),Z1267,Z1267⟩,⟨Z2060,Z5554,Z2060,Z2060⟩,⟨Z2840,Z7050,Z2840,Z2840⟩⟩,⟨⟨(R Z773 u80 80),Z4068,Z7768,(R Z773 u80 80)⟩,⟨Z1415,(R (R Z5214 u86 86) u102 102),Z1415,Z1415⟩,⟨(R u107 Z2269 107),(R Z5789 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u60 60),Z7246,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z1004,(R Z4328 u86 86),Z1004,Z1004⟩,⟨Z1590,Z5335,Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z7447,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3570,Z7574,Z161⟩,⟨Z1178,(R Z4624 u102 102),Z1178,Z1178⟩,⟨Z1866,(R Z5476 u86 86),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z6796,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3767,Z7682,(R u107 Z542 107)⟩,⟨Z1311,(R Z4979 u90 90),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5587 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z7131,Z2856,Z2856⟩⟩,⟨⟨Z883,Z4190,Z7790,Z883⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z5236 u90 90),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u109 Z2313 109),(R Z5827 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3082 124),Z7274,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1026,(R Z4370 u90 90),Z1026,Z1026⟩,⟨Z1609,Z5362,Z1609,Z1609⟩,⟨Z2522,Z6434,Z2522,Z2522⟩,⟨(R u124 (R u96 Z3308 96) 124),Z7465,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3598,Z7598,(R u1 Z206 1)⟩,⟨Z1194,(R Z4702 u126 126),Z1194,Z1194⟩,⟨(R u45 Z1892 45),(R Z5495 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z6820,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z589,Z3826,Z7704,Z589⟩,⟨Z1327,(R Z5010 u126 126),Z1327,Z1327⟩,⟨Z2206,(R Z5633 u90 90),Z2206,Z2206⟩,⟨Z2873,Z7191,Z2873,Z2873⟩⟩,⟨⟨Z957,Z4240,Z7834,Z957⟩,⟨Z1498,(R Z5266 u126 126),Z1498,Z1498⟩,⟨(R u45 Z2332 45),Z6008,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3102 124),Z7411,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1063,Z4418,Z1063,Z1063⟩,⟨(R u96 Z1662 96),(R Z5401 u126 126),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u113 Z2555 113),Z6520,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,Z7497,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z7527,(R u1 Z16 1)⟩,⟨Z1113,(R (R Z4464 u90 90) u126 126),Z1113,Z1113⟩,⟨Z1756,(R (R Z5432 u86 86) u90 90),Z1756,Z1756⟩,⟨(R Z2650 u60 60),Z6696,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z3677,Z7639,(R u72 Z386 72)⟩,⟨Z1234,(R Z4944 u102 102),Z1234,Z1234⟩,⟨Z2043,Z5525,Z2043,Z2043⟩,⟨Z2823,Z6855,Z2823,Z2823⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3881,Z7744,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1394,Z5196,Z1394,Z1394⟩,⟨(R u107 Z2237 107),(R Z5703 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2898 49),Z7225,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z992,Z4298,Z992,Z992⟩,⟨(R (R Z1543 u14 14) u32 32),(R (R Z5319 u86 86) u102 102),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨Z2456,Z6308,Z2456,Z2456⟩,⟨Z3182,Z7432,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z7545,(R u1 Z91 1)⟩,⟨Z1161,(R Z4524 u102 102),Z1161,Z1161⟩,⟨Z1847,(R (R Z5452 u86 86) u126 126),Z1847,Z1847⟩,⟨Z2677,Z6781,Z2677,Z2677⟩⟩,⟨⟨(R Z481 u14 14),Z3722,Z7657,(R Z481 u14 14)⟩,⟨Z1279,(R Z4962 u86 86),Z1279,Z1279⟩,⟨(R Z2072 u8 8),(R Z5565 u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2844,Z7076,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z784 16),Z4078,Z7775,(R u16 Z784 16)⟩,⟨(R Z1434 u32 32),(R Z5218 u86 86),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5797,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨Z1008,(R (R Z4340 u86 86) u102 102),Z1008,Z1008⟩,⟨(R Z1594 u32 32),(R Z5340 u90 90),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2510 113),Z6402,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z7451,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3578,Z7579,Z165⟩,⟨Z1182,(R Z4636 u102 102),Z1182,Z1182⟩,⟨Z1876,(R (R Z5481 u86 86) u102 102),Z1876,Z1876⟩,⟨Z2748,Z6801,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z551 107),Z3794,Z7688,(R u107 Z551 107)⟩,⟨Z1315,(R Z4984 u90 90),Z1315,Z1315⟩,⟨Z2155,(R Z5603 u90 90),Z2155,Z2155⟩,⟨Z2860,Z7139,Z2860,Z2860⟩⟩,⟨⟨Z905,Z4200,Z7795,Z905⟩,⟨Z1468,(R Z5241 u90 90),Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z5846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3089 124),Z7288,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1031,Z4378,Z1031,Z1031⟩,⟨Z1613,(R Z5371 u126 126),Z1613,Z1613⟩,⟨(R u49 Z2526 49),Z6442,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,Z7475,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z320,Z3606,Z7602,Z320⟩,⟨Z1198,Z4720,Z1198,Z1198⟩,⟨Z1949,(R (R Z5501 u86 86) u126 126),Z1949,Z1949⟩,⟨Z2797,Z6825,Z2797,Z2797⟩⟩,⟨⟨(R Z613 u80 80),Z3842,Z7710,(R Z613 u80 80)⟩,⟨Z1360,Z5028,Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R Z5643 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,Z7195,Z2878,Z2878⟩⟩,⟨⟨Z962,(R Z4254 u86 86),Z7843,Z962⟩,⟨Z1506,(R Z5288 u102 102),Z1506,Z1506⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),Z7415,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1068,(R Z4428 u90 90),Z1068,Z1068⟩,⟨(R u96 (R Z1672 u80 80) 96),Z5411,(R u96 (R Z1672 u80 80) 96),(R u96 (R Z1672 u80 80) 96)⟩,⟨Z2574,Z6556,Z2574,Z2574⟩,⟨Z3417,Z7503,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,Z7531,(R u65 Z27 65)⟩,⟨Z1149,Z4480,Z1149,Z1149⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5437 u86 86) u90 90),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R Z2654 u60 60),Z6736,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3683,Z7644,(R u72 (R u70 Z395 70) 72)⟩,⟨(R u96 (R u72 Z1244 72) 96),Z4948,(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨Z2048,Z5531,Z2048,Z2048⟩,⟨Z2831,Z6866,Z2831,Z2831⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3885,Z7750,(R (R u78 Z720 78) u80 80)⟩,⟨Z1403,Z5204,Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R Z5726 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2934 113),Z7234,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z996,Z4312,Z996,Z996⟩,⟨Z1572,(R Z5323 u86 86),Z1572,Z1572⟩,⟨(R Z2486 u80 80),Z6316,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3220,Z7436,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,Z7565,(R u65 Z117 65)⟩,⟨Z1165,(R Z4546 u126 126),Z1165,Z1165⟩,⟨Z1852,(R Z5457 u86 86),Z1852,Z1852⟩,⟨(R u49 Z2694 49),Z6785,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z489,Z3756,Z7665,Z489⟩,⟨(R Z1301 u90 90),Z4967,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u72 Z2082 72),(R Z5575 u126 126),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2848,Z7091,Z2848,Z2848⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4096,Z7781,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5223,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5810,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7257,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1018,(R Z4350 u86 86),Z1018,Z1018⟩,⟨(R u96 Z1601 96),(R Z5345 u90 90),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3272,Z7455,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3585,Z7585,(R u72 Z173 72)⟩,⟨Z1186,Z4656,Z1186,Z1186⟩,⟨Z1883,(R (R (R Z5486 u86 86) u102 102) u126 126),Z1883,Z1883⟩,⟨Z2754,Z6808,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z558 107),Z3800,Z7694,(R u107 Z558 107)⟩,⟨Z1319,(R (R Z4989 u90 90) u126 126),Z1319,Z1319⟩,⟨Z2178,(R (R Z5617 u90 90) u102 102),Z2178,Z2178⟩,⟨Z2865,Z7144,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z4208,Z7813,(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1488,(R Z5246 u90 90),Z1488,Z1488⟩,⟨(R u109 Z2323 109),Z5960,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3094 124),Z7399,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1035,(R Z4392 u102 102),Z1035,Z1035⟩,⟨Z1618,Z5385,Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z6460,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,Z7484,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3632,Z7609,(R u72 Z331 72)⟩,⟨Z1202,Z4923,Z1202,Z1202⟩,⟨(R Z1966 u6 6),(R (R Z5508 u86 86) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2807,Z6839,Z2807,Z2807⟩⟩,⟨⟨(R Z617 u80 80),Z3854,Z7728,(R Z617 u80 80)⟩,⟨Z1368,(R (R Z5034 u102 102) u126 126),Z1368,Z1368⟩,⟨(R u43 Z2224 43),(R Z5649 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,Z7200,Z2882,Z2882⟩⟩,⟨⟨Z979,(R Z4262 u90 90),Z979,Z979⟩,⟨Z1513,Z5297,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6176,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),Z7420,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R Z4440 u90 90) u102 102),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u96 (R Z1676 u80 80) 96),(R (R Z5418 u86 86) u90 90),(R u96 (R Z1676 u80 80) 96),(R u96 (R Z1676 u80 80) 96)⟩,⟨(R u49 Z2588 49),Z6587,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3460,Z7508,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,Z7535,(R u1 Z37 1)⟩,⟨Z1153,Z4496,Z1153,Z1153⟩,⟨(R u107 Z1818 107),(R (R Z5442 u86 86) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2665 124),Z6749,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3707,Z7649,(R u65 Z434 65)⟩,⟨Z1254,(R (R Z4953 u86 86) u90 90),Z1254,Z1254⟩,⟨Z2052,Z5537,Z2052,Z2052⟩,⟨Z2836,Z6872,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z732 16),Z4060,Z7759,(R u16 Z732 16)⟩,⟨Z1410,(R (R Z5209 u86 86) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2246 43),Z5743,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2965,Z7239,Z2965,Z2965⟩⟩,⟨⟨Z1000,(R (R Z4320 u86 86) u90 90),Z1000,Z1000⟩,⟨Z1586,Z5328,Z1586,Z1586⟩,⟨(R u49 Z2495 49),Z6342,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3236,Z7442,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,Z7569,(R u65 Z127 65)⟩,⟨Z1174,Z4596,Z1174,Z1174⟩,⟨Z1858,(R (R Z5462 u86 86) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6791,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3761,Z7674,Z512⟩,⟨Z1306,Z4974,Z1306,Z1306⟩,⟨(R u72 Z2094 72),Z5580,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2852,Z7104,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4108,Z7786,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1447,Z5231,Z1447,Z1447⟩,⟨(R u45 Z2307 45),(R Z5819 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),Z7263,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1022,(R (R Z4362 u86 86) u126 126),Z1022,Z1022⟩,⟨(R u96 Z1605 96),(R (R Z5350 u90 90) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2518 113),Z6422,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7459,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3593,Z7593,(R u72 Z184 72)⟩,⟨Z1190,Z4676,Z1190,Z1190⟩,⟨Z1887,(R Z5490 u86 86),Z1887,Z1887⟩,⟨(R (R Z2782 u86 86) u126 126),Z6812,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z3820,Z7700,(R u16 Z576 16)⟩,⟨Z1323,Z4998,Z1323,Z1323⟩,⟨Z2201,(R (R Z5627 u90 90) u102 102),Z2201,Z2201⟩,⟨Z2869,Z7169,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z4228,Z7819,(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1493,(R Z5260 u102 102),Z1493,Z1493⟩,⟨(R u109 Z2327 109),Z5992,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3098 124),Z7405,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1040,Z4404,Z1040,Z1040⟩,⟨(R u96 Z1655 96),(R Z5392 u102 102),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,Z7489,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3641,Z7623,(R u72 Z335 72)⟩,⟨(R (R Z1222 u8 8) u32 32),Z4933,(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨Z2003,(R (R Z5513 u90 90) u102 102),Z2003,Z2003⟩,⟨Z2815,Z6844,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3873,Z7734,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1382,(R Z5049 u126 126),Z1382,Z1382⟩,⟨(R u107 Z2228 107),(R Z5661 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2886,Z7213,Z2886,Z2886⟩⟩,⟨⟨Z983,Z4268,Z983,Z983⟩,⟨Z1517,(R Z5308 u126 126),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6220,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3153 u126 126),Z7424,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1097,(R Z4448 u90 90),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5423 u86 86) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),Z6598,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7513,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7523,(R u1 Z8 1)⟩,⟨Z1106,(R Z4454 u90 90),Z1106,Z1106⟩,⟨Z1744,(R (R Z5429 u86 86) u126 126),Z1744,Z1744⟩,⟨(R u113 Z2617 113),Z6626,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3671,Z7633,(R u72 (R u70 Z382 70) 72)⟩,⟨(R (R Z1227 u8 8) u32 32),Z4940,(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2021,(R Z5520 u90 90),Z2021,Z2021⟩,⟨Z2820,Z6852,Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3878,Z7739,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1389,(R Z5193 u86 86),Z1389,Z1389⟩,⟨(R u107 Z2234 107),Z5698,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2891,Z7220,Z2891,Z2891⟩⟩,⟨⟨Z989,Z4292,Z989,Z989⟩,⟨Z1537,(R Z5315 u86 86),Z1537,Z1537⟩,⟨(R u16 Z2453 16),Z6302,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3179,Z7429,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,Z7542,(R u1 Z45 1)⟩,⟨Z1158,Z4510,Z1158,Z1158⟩,⟨Z1837,(R Z5448 u86 86),Z1837,Z1837⟩,⟨(R u124 Z2672 124),Z6762,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z455,Z3716,Z7654,Z455⟩,⟨Z1275,(R Z4959 u86 86),Z1275,Z1275⟩,⟨Z2061,Z5555,Z2061,Z2061⟩,⟨Z2841,Z7069,Z2841,Z2841⟩⟩,⟨⟨(R Z774 u80 80),(R Z4070 u90 90),Z7772,(R Z774 u80 80)⟩,⟨Z1416,(R Z5215 u86 86),Z1416,Z1416⟩,⟨(R u107 Z2270 107),(R Z5790 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2975 124),Z7247,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z1005,(R Z4334 u86 86),Z1005,Z1005⟩,⟨Z1591,Z5336,Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z6356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z7448,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,Z7576,(R Z162 u8 8)⟩,⟨Z1179,(R Z4626 u102 102),Z1179,Z1179⟩,⟨Z1867,(R Z5477 u86 86),Z1867,Z1867⟩,⟨(R u113 Z2726 113),Z6797,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3769,Z7683,(R u107 Z545 107)⟩,⟨Z1312,(R Z4980 u90 90),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5593 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2857,Z7133,Z2857,Z2857⟩⟩,⟨⟨Z894,Z4192,Z7791,Z894⟩,⟨(R u124 Z1459 124),(R Z5238 u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2314 109),(R Z5828 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3083 124),Z7279,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1028,(R Z4372 u90 90),Z1028,Z1028⟩,⟨Z1610,Z5364,Z1610,Z1610⟩,⟨(R u49 Z2523 49),Z6435,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 (R u96 Z3309 96) 124),Z7466,(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨Z300,Z3599,Z7599,Z300⟩,⟨Z1195,(R Z4704 u126 126),Z1195,Z1195⟩,⟨(R u109 Z1930 109),(R (R Z5497 u86 86) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,Z6821,Z2787,Z2787⟩⟩,⟨⟨Z593,Z3827,Z7707,Z593⟩,⟨Z1329,(R Z5021 u102 102),Z1329,Z1329⟩,⟨(R u43 Z2210 43),(R Z5638 u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2874,Z7192,Z2874,Z2874⟩⟩,⟨⟨Z958,(R Z4246 u126 126),Z7837,Z958⟩,⟨Z1499,Z5267,Z1499,Z1499⟩,⟨(R u45 Z2334 45),Z6012,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3103 124),Z7412,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1064,Z4420,Z1064,Z1064⟩,⟨(R u96 Z1664 96),Z5402,(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨(R u113 Z2556 113),Z6540,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3385,Z7500,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7528,(R u1 Z18 1)⟩,⟨(R Z1119 u6 6),(R Z4466 u90 90),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R Z5434 u86 86) u90 90),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2651,Z6698,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z389 72),Z3679,Z7641,(R u72 Z389 72)⟩,⟨(R u96 (R u72 Z1235 72) 96),Z4945,(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨Z2044,Z5527,Z2044,Z2044⟩,⟨Z2827,Z6857,Z2827,Z2827⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3882,Z7745,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1395,Z5197,Z1395,Z1395⟩,⟨(R u107 Z2238 107),Z5704,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),Z7227,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z993,(R Z4306 u126 126),Z993,Z993⟩,⟨(R Z1544 u14 14),(R Z5320 u86 86),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R Z2483 u80 80),Z6310,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3183,Z7433,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z7553,(R u1 Z100 1)⟩,⟨Z1162,Z4528,Z1162,Z1162⟩,⟨Z1849,(R Z5453 u86 86),Z1849,Z1849⟩,⟨Z2681,Z6782,Z2681,Z2681⟩⟩,⟨⟨Z483,Z3733,Z7658,Z483⟩,⟨Z1292,(R (R Z4964 u86 86) u126 126),Z1292,Z1292⟩,⟨(R Z2074 u8 8),Z5567,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2845,Z7078,Z2845,Z2845⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),Z4080,Z7776,(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5220 u86 86) u126 126),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u107 Z2275 107),Z5798,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),Z7253,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1009,(R Z4342 u86 86),Z1009,Z1009⟩,⟨(R Z1596 u32 32),(R Z5341 u90 90),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u113 Z2511 113),Z6404,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,Z7452,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3579,Z7580,(R Z166 u8 8)⟩,⟨Z1183,(R (R Z4644 u102 102) u126 126),Z1183,Z1183⟩,⟨Z1877,(R (R Z5482 u86 86) u102 102),Z1877,Z1877⟩,⟨Z2749,Z6802,Z2749,Z2749⟩⟩,⟨⟨(R u107 Z554 107),Z3795,Z7689,(R u107 Z554 107)⟩,⟨Z1316,(R Z4985 u90 90),Z1316,Z1316⟩,⟨Z2175,(R Z5604 u90 90),Z2175,Z2175⟩,⟨Z2861,Z7140,Z2861,Z2861⟩⟩,⟨⟨Z906,(R Z4202 u90 90),Z7796,Z906⟩,⟨Z1471,(R Z5242 u90 90),Z1471,Z1471⟩,⟨(R u109 Z2319 109),(R Z5858 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3091 124),Z7289,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1032,Z4380,Z1032,Z1032⟩,⟨Z1614,Z5372,Z1614,Z1614⟩,⟨(R u49 Z2528 49),Z6446,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,Z7477,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3608,Z7604,(R Z321 u8 8)⟩,⟨Z1199,(R Z4732 u126 126),Z1199,Z1199⟩,⟨Z1955,(R Z5502 u86 86),Z1955,Z1955⟩,⟨Z2801,Z6827,Z2801,Z2801⟩⟩,⟨⟨(R Z614 u80 80),Z3843,Z7711,(R Z614 u80 80)⟩,⟨Z1361,(R Z5029 u102 102),Z1361,Z1361⟩,⟨(R u43 Z2216 43),(R (R Z5645 u90 90) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2879,Z7196,Z2879,Z2879⟩⟩,⟨⟨Z967,(R Z4256 u86 86),Z7844,Z967⟩,⟨Z1507,(R (R Z5290 u102 102) u126 126),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6152,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 Z3115 45),Z7417,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1083,(R Z4434 u90 90),Z1083,Z1083⟩,⟨(R u96 Z1673 96),(R Z5413 u126 126),(R u96 Z1673 96),(R u96 Z1673 96)⟩,⟨Z2575,Z6568,Z2575,Z2575⟩,⟨Z3418,Z7504,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,Z7532,(R u65 Z31 65)⟩,⟨Z1150,(R Z4484 u102 102),Z1150,Z1150⟩,⟨Z1784,(R (R Z5438 u86 86) u90 90),Z1784,Z1784⟩,⟨(R u124 Z2659 124),Z6739,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3684,Z7646,(R (R u72 Z404 72) u80 80)⟩,⟨(R u96 Z1245 96),(R Z4950 u126 126),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2049,(R Z5534 u102 102),Z2049,Z2049⟩,⟨Z2833,Z6869,Z2833,Z2833⟩⟩,⟨⟨Z724,Z3886,Z7754,Z724⟩,⟨Z1407,(R Z5206 u126 126),Z1407,Z1407⟩,⟨Z2242,(R Z5728 u102 102),Z2242,Z2242⟩,⟨(R u113 Z2937 113),Z7236,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z997,(R Z4314 u86 86),Z997,Z997⟩,⟨Z1583,(R (R Z5325 u86 86) u126 126),Z1583,Z1583⟩,⟨(R u49 Z2490 49),Z6332,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3232,Z7438,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,Z7566,(R u65 Z118 65)⟩,⟨Z1166,(R Z4548 u126 126),Z1166,Z1166⟩,⟨Z1853,(R Z5458 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6787,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3758,Z7666,(R u78 Z492 78)⟩,⟨(R Z1302 u90 90),Z4968,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u72 Z2084 72),Z5576,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2849,Z7092,Z2849,Z2849⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4100,Z7782,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1444 96),Z5224,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2299 45),(R Z5812 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7258,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z1019,(R Z4352 u86 86),Z1019,Z1019⟩,⟨(R u96 Z1602 96),(R Z5346 u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2515 113),Z6414,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3278,Z7456,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3586,Z7586,(R u72 Z174 72)⟩,⟨Z1187,Z4660,Z1187,Z1187⟩,⟨Z1884,(R (R Z5487 u86 86) u102 102),Z1884,Z1884⟩,⟨Z2756,Z6809,Z2756,Z2756⟩⟩,⟨⟨Z559,Z3811,Z7695,Z559⟩,⟨Z1320,(R Z4990 u90 90),Z1320,Z1320⟩,⟨Z2196,(R Z5620 u90 90),Z2196,Z2196⟩,⟨Z2866,Z7149,Z2866,Z2866⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4212,Z7814,(R (R Z931 u86 86) u90 90)⟩,⟨Z1489,Z5253,Z1489,Z1489⟩,⟨(R u109 Z2324 109),Z5972,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3095 124),Z7401,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1036,Z4394,Z1036,Z1036⟩,⟨Z1624,Z5386,Z1624,Z1624⟩,⟨(R u49 Z2532 49),Z6476,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,Z7485,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3633,Z7611,(R u72 Z332 72)⟩,⟨Z1205,(R Z4924 u90 90),Z1205,Z1205⟩,⟨(R Z1967 u6 6),(R Z5509 u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2809,Z6840,Z2809,Z2809⟩⟩,⟨⟨Z618,Z3861,Z7729,Z618⟩,⟨Z1369,Z5038,Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R (R Z5652 u90 90) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2883,Z7201,Z2883,Z2883⟩⟩,⟨⟨Z980,(R Z4263 u90 90),Z980,Z980⟩,⟨Z1514,Z5303,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6182,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3147 109),Z7421,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z4442 u90 90),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u96 (R Z1677 u80 80) 96),(R Z5419 u86 86),(R u96 (R Z1677 u80 80) 96),(R u96 (R Z1677 u80 80) 96)⟩,⟨(R u113 Z2602 113),Z6588,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7510,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,Z7536,(R u1 Z38 1)⟩,⟨Z1154,Z4498,Z1154,Z1154⟩,⟨(R u107 Z1819 107),(R Z5443 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,Z6751,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z7650,(R u65 Z437 65)⟩,⟨Z1255,(R Z4954 u86 86),Z1255,Z1255⟩,⟨Z2054,(R Z5540 u126 126),Z2054,Z2054⟩,⟨Z2837,Z6873,Z2837,Z2837⟩⟩,⟨⟨Z750,(R Z4062 u86 86),Z7762,Z750⟩,⟨Z1411,(R Z5210 u86 86),Z1411,Z1411⟩,⟨(R u43 Z2247 43),(R Z5745 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u60 60),Z7240,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z1001,(R Z4322 u86 86),Z1001,Z1001⟩,⟨Z1587,Z5329,Z1587,Z1587⟩,⟨(R u49 Z2496 49),Z6344,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3237,Z7443,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,Z7570,(R u65 Z128 65)⟩,⟨Z1175,Z4604,Z1175,Z1175⟩,⟨Z1862,(R Z5463 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2718 113),Z6792,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3762,Z7675,(R u43 Z519 43)⟩,⟨Z1308,Z4975,Z1308,Z1308⟩,⟨(R u72 Z2095 72),(R Z5582 u126 126),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2853,Z7109,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4114 u126 126),Z7787,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1448 124),(R Z5233 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2309 45),(R Z5823 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),Z7264,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1023,(R (R Z4364 u86 86) u126 126),Z1023,Z1023⟩,⟨(R u96 Z1606 96),(R Z5351 u90 90),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u96 Z3299 96),Z7460,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3594,Z7594,(R u72 Z185 72)⟩,⟨Z1191,Z4680,Z1191,Z1191⟩,⟨Z1888,(R (R Z5492 u86 86) u126 126),Z1888,Z1888⟩,⟨(R (R Z2783 u86 86) u102 102),Z6814,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u16 Z577 16),Z3821,Z7701,(R u16 Z577 16)⟩,⟨Z1324,Z5003,Z1324,Z1324⟩,⟨Z2202,(R (R Z5628 u90 90) u102 102),Z2202,Z2202⟩,⟨Z2870,Z7171,Z2870,Z2870⟩⟩,⟨⟨Z936,Z4233,Z7828,Z936⟩,⟨Z1494,Z5261,Z1494,Z1494⟩,⟨(R u109 Z2328 109),Z6005,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3099 124),Z7406,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1041,Z4408,Z1041,Z1041⟩,⟨(R u96 Z1656 96),(R Z5393 u102 102),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),Z6502,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3355,Z7490,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3652,Z7627,(R u72 Z336 72)⟩,⟨(R Z1223 u32 32),Z4936,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2006,(R Z5514 u90 90),Z2006,Z2006⟩,⟨Z2816,Z6847,Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3874,Z7735,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1383,Z5050,Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z5675,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2887,Z7215,Z2887,Z2887⟩⟩,⟨⟨Z984,Z4270,Z984,Z984⟩,⟨Z1519,Z5309,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6232,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3169,Z7425,Z3169,Z3169⟩⟩,⟨⟨Z1099,(R Z4449 u90 90),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5424 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),Z6599,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z7514,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35005 ok35005)
