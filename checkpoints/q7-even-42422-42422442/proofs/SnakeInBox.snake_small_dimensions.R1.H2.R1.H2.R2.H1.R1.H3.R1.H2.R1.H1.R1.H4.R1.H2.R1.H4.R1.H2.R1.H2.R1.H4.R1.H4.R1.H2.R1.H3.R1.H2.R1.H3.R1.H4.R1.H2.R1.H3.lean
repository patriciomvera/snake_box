import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s18585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084261376612771282968) (lf 57349) (lf 57349)) (node (lf 130854635831471) (lf 7527136373262611120182) (lf 130854635831471) (lf 130854635831471)) (node (lf 53331750412361) (lf 2818883620) (lf 53331750412361) (lf 53331750412361)) (lf 3227955)) (node (node (lf 44533509398543) (lf 8855446045267516456984) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 1080980467258097748) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 882808885621522474) (lf 5973385241) (lf 5973385241)) (lf 3277173)) (node (node (lf 1269787) (lf 1008898681950601256) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 792708304429465608) (lf 35738356244511) (lf 35738356244511)) (lf 16175145129) (lf 11677368366)) (node (node (lf 57727112241189) (lf 837764097147093036) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561924391109) (lf 828740400520183822) (lf 116561924391109) (lf 116561924391109)) (lf 2007229) (lf 7084261372214724771856))) (node (node (node (lf 4764852231) (lf 6862963498122637312024) (lf 4764852231) (lf 4764852231)) (node (lf 62125695672337) (lf 7822284280641524072506) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573325) (lf 846773490995822628) (lf 123709085573325) (lf 123709085573325)) (lf 3260741)) (node (node (lf 88520417976457) (lf 7822194193255813709854) (lf 88520417976457) (lf 88520417976457)) (node (lf 135252279746710) (lf 14161281066) (lf 135252279746710) (lf 135252279746710)) (node (lf 614427) (lf 846777889042399282) (lf 614427) (lf 614427)) (lf 95667175669776)) (node (node (lf 103364428988556) (lf 864783495888109608) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216607263) (lf 8560226073697495678984) (lf 69823216607263) (lf 69823216607263)) (lf 110621361578709332299202606) (lf 102266795671606)) (node (node (lf 128105521225897) (lf 8855446056262632734764) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 846758097832935444) (lf 128106595147913) (lf 128106595147913)) (lf 3293449) (lf 6862963493724590800912))) (node (node (node (lf 900812294652559497) (lf 83571339853848) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 132503030849681) (lf 7822320312737077985344) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609772716176) (lf 1098979471933243428) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3539279)) (node (node (lf 10182981059645083369476) (lf 819742002056183838) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 127557509644330) (lf 12416639145) (lf 12416639145)) (node (lf 1040479) (lf 8781505966376422457404) (lf 1040479) (lf 1040479)) (lf 123155503644696)) (node (node (lf 10805829785) (lf 1080956278002286632) (lf 10805829785) (lf 10805829785)) (node (lf 35738356260921) (lf 846753699786424332) (lf 35738356260921) (lf 35738356260921)) (lf 16175194321) (lf 131954281152576)) (node (node (lf 33538124898341) (lf 1080963973643681844) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893214411) (lf 7010609506107596963860) (lf 13893214411) (lf 13893214411)) (lf 3424537) (lf 1080943082922737680))) (node (node (node (lf 81604190059559036492267526) (lf 8855301930079440338968) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11289668611578937106450) (lf 8265060189303468556360) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 974871) (lf 936852081955274790) (lf 974871) (lf 974871)) (lf 3440993)) (node (node (lf 10330573011789929414664) (lf 918821193858514974) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004373065261210) (lf 8781280757807751200776) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 7047258181) (lf 11274715176)) (node (node (lf 55528894308389) (lf 1080958476085526572) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 846753699786539020) (lf 106115557171377) (lf 106115557171377)) (lf 2023607) (lf 6346364587667236257808)) (node (node (lf 61026184060943) (lf 109959619084340) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 130852622024746) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3162407) (lf 864770301748576272)))) (node (node (node (node (lf 155655) (lf 711652312464211992) (lf 155655) (lf 155655)) (node (lf 130854635823246) (lf 864791192469504054) (lf 130854635823246) (lf 130854635823246)) (node (lf 62127843434513) (lf 103358119854116) (lf 62127843434513) (lf 62127843434513)) (lf 3424567)) (node (node (lf 10035389073414974177288) (lf 6715371534432717832222) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299813) (lf 950373879711924232) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101272277) (lf 828759092217921584) (lf 15101272277) (lf 15101272277)) (lf 3219847)) (node (node (lf 12550660251) (lf 7379517376979811090472) (lf 12550660251) (lf 12550660251)) (node (lf 35738356146207) (lf 6936768480020026228744) (lf 35738356146207) (lf 35738356146207)) (lf 7449960523) (lf 123156980039726)) (node (node (lf 31338833174537) (lf 8265042159511796252716) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 6936804512115580141582) (lf 1630279) (lf 1630279)) (lf 115457101795695841518534718) (lf 711647914417700880))) (node (node (node (lf 40133852274697) (lf 7822194189957278826520) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446929) (lf 900822188511789114) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858284177) (lf 1071953475719790628) (lf 114912858284177) (lf 114912858284177)) (lf 3408201)) (node (node (lf 114910844559501) (lf 819741997224329246) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953558581) (lf 122608163455012) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1098979471933243442) (lf 1728715) (lf 1728715)) (lf 116557896908816)) (node (node (lf 10551960982613777399830) (lf 8265042157312772997160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372719) (lf 6936615359831718608908) (lf 106115691372719) (lf 106115691372719)) (lf 131957436039342) (lf 12214845494)) (node (node (lf 127555698294953) (lf 1080959575597154350) (lf 127555698294953) (lf 127555698294953)) (node (lf 128106595131529) (lf 792714901499232276) (lf 128106595131529) (lf 128106595131529)) (lf 3211535) (lf 7822194185559232315408))) (node (node (node (lf 1155085) (lf 8855256894083166552088) (lf 1155085) (lf 1155085)) (node (lf 106114751733905) (lf 8265060184905422045248) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 1071960072789655588) (lf 64327135043605) (lf 64327135043605)) (lf 3539285)) (node (node (lf 1237015) (lf 8855274911780210950174) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1004406082808283184) (lf 12416524441) (lf 12416524441)) (node (lf 1826975) (lf 8781587031169715273788) (lf 1826975) (lf 1826975)) (lf 92369580261406)) (node (node (lf 106113677910161) (lf 7527055302971760164908) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592313) (lf 882782497342275596) (lf 4362592313) (lf 4362592313)) (lf 16175145169) (lf 116561923440716)) (node (node (lf 26941055082509) (lf 1008908577555300404) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 10737762340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3359007) (lf 819734305474789392))) (node (node (node (lf 113810124972175) (lf 8855337958876459368472) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579237) (lf 8855392028460266979400) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777863) (lf 828759092217905194) (lf 1777863) (lf 1777863)) (lf 3228003)) (node (node (lf 10330573028832560971784) (lf 1008893186406088734) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738222026805) (lf 846764700003172360) (lf 35738222026805) (lf 35738222026805)) (lf 6778560549) (lf 11275321384)) (node (node (lf 10773348923201055662084) (lf 7527091331768779194412) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 869299194305052832) (lf 7674692288364302270476) (lf 869299194305052832) (lf 869299194305052832)) (lf 16443580633) (lf 7084234350616960499728)) (node (node (lf 34637770743823) (lf 954876376337989684) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 855780696961564720) (lf 114912858267791) (lf 114912858267791)) (lf 3309863) (lf 8265042144118633463824)))) (node (node (node (node (lf 4630585349) (lf 7600815246673852039192) (lf 4630585349) (lf 4630585349)) (node (lf 26941189365777) (lf 927841587252805686) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 101158828195876) (lf 62128917192781) (lf 62128917192781)) (lf 3350935)) (node (node (lf 79724190736521) (lf 8855193846986918133790) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 116008006533134) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 8560118009296671146032) (lf 1843417) (lf 1843417)) (lf 3441023)) (node (node (lf 12684845197) (lf 8264979106917989695528) (lf 12684845197) (lf 12684845197)) (node (lf 34638576148511) (lf 6936804508817045258248) (lf 34638576148511) (lf 34638576148511)) (lf 1679533) (lf 12482723892)) (node (node (lf 26940786647049) (lf 8855355984270085161004) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 8560136005003482988558) (lf 1646665) (lf 1646665)) (lf 7584096321) (lf 7527028265980833103888))) (node (node (node (lf 79791760605869319544422404) (lf 8855220865286147522584) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751783085) (lf 927843786276061242) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 114354578407460) (lf 132506252353741) (lf 132506252353741)) (lf 3342667)) (node (node (lf 114910844690577) (lf 918821190502875166) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339772715033) (lf 122608163455014) (lf 31339772715033) (lf 31339772715033)) (node (lf 1663131) (lf 1098981670956531762) (lf 1663131) (lf 1663131)) (lf 92369177608216)) (node (node (lf 88521357615247) (lf 8855355982071061905448) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911243935) (lf 87970325757964) (lf 105015911243935) (lf 105015911243935)) (lf 62129856913457) (lf 113262180548666)) (node (node (lf 10994520702001000833034) (lf 900815591442022446) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7969930299079227113608) (lf 846758097833050132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3408145) (lf 8855220860888101011472))) (node (node (node (lf 11611021453) (lf 7527109335172172431384) (lf 11611021453) (lf 11611021453)) (node (lf 7084346957107568115856) (lf 8855365002464456196160) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134704470204565) (lf 96760379080742) (lf 134704470204565) (lf 134704470204565)) (lf 3539287)) (node (node (lf 2080563207) (lf 7600923336363444011038) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399019) (lf 1071972722408276028) (lf 34638710399019) (lf 34638710399019)) (lf 123709958062288) (lf 102265185058846)) (node (node (lf 12953329809) (lf 783720901618548780) (lf 12953329809) (lf 12953329809)) (node (lf 4362575921) (lf 846753699786473484) (lf 4362575921) (lf 4362575921)) (lf 1085498367650955440) (lf 123159530176596)) (node (node (lf 11879686285) (lf 918839882200645684) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 103364830920740) (lf 14027432133) (lf 14027432133)) (lf 3490079) (lf 8264979093723850162192))) (node (node (node (lf 113260302041231) (lf 8855355973274968883224) (lf 113260302041231) (lf 113260302041231)) (node (lf 33538661834773) (lf 8855446073854818779212) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023635) (lf 936845484885409834) (lf 2023635) (lf 2023635)) (lf 3228009)) (node (node (lf 88520954912905) (lf 7084333443002902364200) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548475) (lf 792708304429416456) (lf 1548475) (lf 1548475)) (lf 1908841) (lf 102266124582956)) (node (node (lf 10846928735012546469894) (lf 8855256905078282829868) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 46734412161093) (lf 8781532961585907662860) (lf 46734412161093) (lf 46734412161093)) (lf 135256306679992) (lf 7822104113566684741648)) (node (node (lf 61027123585063) (lf 1080980466318344244) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297806) (lf 846777895753318456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3244331) (lf 8265060158517142978576)))) (node (node (node (node (lf 4630814725) (lf 756688308737998872) (lf 4630814725) (lf 4630814725)) (node (lf 26941055115281) (lf 1080963974583681078) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 127550328487972) (lf 53331750363153) (lf 53331750363153)) (lf 3506497)) (node (node (lf 88520417992841) (lf 6715389548831227346974) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015777091735) (lf 116008409137172) (lf 105015777091735) (lf 105015777091735)) (node (lf 761883) (lf 8560136023695180660784) (lf 761883) (lf 761883)) (lf 3178881)) (node (node (lf 12684796045) (lf 7527136365566029725736) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705567) (lf 8560136001704948105224) (lf 69823216705567) (lf 69823216705567)) (lf 69826572574767) (lf 13825065012)) (node (node (lf 57727112224777) (lf 927836089694666796) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 846764700808478740) (lf 57729796874249) (lf 57729796874249)) (lf 3252619) (lf 756683910691487760))) (node (node (node (lf 92369178460297) (lf 927825091356950552) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318524493969) (lf 1008908579568877626) (lf 97318524493969) (lf 97318524493969)) (node (lf 132506252353681) (lf 855785088431357988) (lf 132506252353681) (lf 132506252353681)) (lf 3359055)) (node (node (lf 1220629) (lf 86869874737182) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 116011093688362) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 8781496956978144444472) (lf 6510321741) (lf 6510321741)) (lf 100065759117336)) (node (node (lf 8191075032088930599054) (lf 927833890671411240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 864796144299262110) (lf 76968632811532) (lf 864796144299262110) (lf 864796144299262110)) (lf 7584161841) (lf 109964048269376)) (node (node (lf 1417261) (lf 8855446057362144362542) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 6936804515414115024916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3277077) (lf 900799095143563280))) (node (node (node (lf 17043571204107) (lf 7379562404179991855128) (lf 17043571204107) (lf 17043571204107)) (node (lf 8855301943827497287824) (lf 954868682575216704) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 729111) (lf 101158828261414) (lf 729111) (lf 729111)) (lf 3490139)) (node (node (lf 12282224791) (lf 7527172388865490616350) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124557991190806554) (lf 6493884492663606050824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 876645) (lf 131951999451166)) (node (node (lf 8265006124671624741008) (lf 918828887084269612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421873) (lf 6789194529629104635916) (lf 106115691421873) (lf 106115691421873)) (lf 1675403389523623988) (lf 15033417824)) (node (node (lf 26941189349391) (lf 918844280247222324) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 103364830920742) (lf 1695823) (lf 1695823)) (lf 3227941) (lf 7527136352371890192400))) (node (node (node (lf 26939175854093) (lf 927825094578389016) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 954876379156611150) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023575) (lf 103358119952426) (lf 2023575) (lf 2023575)) (lf 3244399)) (node (node (lf 119309428007049) (lf 8264925063722461151272) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548461) (lf 792708304429432840) (lf 1548461) (lf 1548461)) (lf 13282128667113555558440) (lf 113261241024556)) (node (node (lf 1384489) (lf 7600896322462261133356) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 846754799298052110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523833403) (lf 6198817656675055681552)) (node (node (lf 131404458762415) (lf 7379535399074901999670) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523156041) (lf 936852087324147772) (lf 44535523156041) (lf 44535523156041)) (lf 3457327) (lf 1008885489824694288))))) (node (node (node (node (node (lf 155653) (lf 7379409281792660979736) (lf 155653) (lf 155653)) (node (lf 130853696299150) (lf 7600923349557583544374) (lf 130853696299150) (lf 130853696299150)) (node (lf 62127843434569) (lf 96760244781092) (lf 62127843434569) (lf 62127843434569)) (lf 3277107)) (node (node (lf 26939175837705) (lf 1008889887871205400) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 1080987064327864416) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 936852081955274794) (lf 6510288969) (lf 6510288969)) (lf 3252619)) (node (node (lf 3959676955) (lf 1080956277062271016) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 846751500763217928) (lf 69823350956091) (lf 69823350956091)) (lf 132506789159081) (lf 100067235512366)) (node (node (lf 31339370061863) (lf 7527172396562072010796) (lf 31339370061863) (lf 31339370061863)) (node (lf 13691846853) (lf 846754799298101262) (lf 13691846853) (lf 13691846853)) (lf 16779215036) (lf 7379409277394614468624))) (node (node (node (lf 1122313) (lf 7379472332187444281368) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 8855301948771138011194) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595533) (lf 855780690384781348) (lf 132505178595533) (lf 132505178595533)) (lf 3293509)) (node (node (lf 97316510998665) (lf 8264916051025648255006) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107989974287310998) (lf 14160314404) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1007643) (lf 855785088431358002) (lf 1007643) (lf 1007643)) (lf 9664102416)) (node (node (lf 103364831641740) (lf 7527172394363048755240) (lf 103364831641740) (lf 103364831641740)) (node (lf 106115691405495) (lf 8781587002582412951560) (lf 106115691405495) (lf 106115691405495)) (lf 132507191861423) (lf 105565330604086)) (node (node (lf 128104984289417) (lf 1008900882987483180) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 855765297221894164) (lf 128107132035269) (lf 128107132035269)) (lf 3178765) (lf 7379472327789397770256))) (node (node (node (lf 1006739467) (lf 7084369463003828371480) (lf 1006739467) (lf 1006739467)) (node (lf 106114751766697) (lf 8265042170506912530496) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 855787287454646308) (lf 696403) (lf 696403)) (lf 3375445)) (node (node (lf 10182981059645284720644) (lf 7084387480700872769566) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639129) (lf 130856044576810) (lf 12416639129) (lf 12416639129)) (node (lf 778271) (lf 7674728343549600366652) (lf 778271) (lf 778271)) (lf 131951596797976)) (node (node (lf 10805829777) (lf 783720896652492844) (lf 10805829777) (lf 10805829777)) (node (lf 35738356260913) (lf 855760899175383052) (lf 35738356260913) (lf 35738356260913)) (lf 16175194289) (lf 12885934144)) (node (node (lf 24741897609229) (lf 100064014286900) (lf 24741897609229) (lf 24741897609229)) (node (lf 13826097355) (lf 7674692292762348781588) (lf 13826097355) (lf 13826097355)) (lf 3473689) (lf 79173293342736))) (node (node (node (lf 81605370723237347941498886) (lf 864774699795087384) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289920815357227335731) (lf 8855355999663247949896) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 103367511432038938879508502) (lf 1044938474622779430) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3514795)) (node (node (lf 10330573028832560988180) (lf 927828393113272350) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 137451571470490) (lf 6936615357632695353352) (lf 137451571470490) (lf 137451571470490)) (lf 7047258149) (lf 105564391079976)) (node (node (lf 55528088969221) (lf 94566456131628) (lf 55528088969221) (lf 55528088969221)) (node (lf 106115288670369) (lf 6936804511016068513804) (lf 106115288670369) (lf 106115288670369)) (lf 16577896681) (lf 684626311687372816)) (node (node (lf 34637770743847) (lf 927853678659469364) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 96767761072176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3211559) (lf 7527172381168909221904)))) (node (node (node (node (lf 9518817189505810874372) (lf 756688303771942936) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1450033) (lf 8265042165009354391606) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 127550328455204) (lf 53331750395977) (lf 53331750395977)) (lf 3506487)) (node (node (lf 10035389090457605750796) (lf 7084306415907579953182) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325524299797) (lf 116007872315404) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564368585) (lf 846773490995839024) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 10805797005) (lf 8264961092519480180776) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956079) (lf 7674638242969750470664) (lf 69823350956079) (lf 69823350956079)) (lf 7449960491) (lf 131953073193006)) (node (node (lf 57728185999399) (lf 8855337969871575646252) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 7010609502809062080526) (lf 5302198343) (lf 5302198343)) (lf 8523751521) (lf 6420223621556246741008))) (node (node (node (lf 40134926016521) (lf 8264916047727113371672) (lf 40134926016521) (lf 40134926016521)) (node (lf 91880723694654925561987088) (lf 8855355991966666555450) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353743) (lf 101158828261412) (lf 132506252353743) (lf 132506252353743)) (lf 3424585)) (node (node (lf 97317584773257) (lf 837756396002246686) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339772813353) (lf 134154579509284) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 855787287454646322) (lf 2056403) (lf 2056403)) (lf 123154966773776)) (node (node (lf 10551960982613777399822) (lf 8855337967672552390696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 6493920523659648335884) (lf 106115691372703) (lf 106115691372703)) (lf 16040706222) (lf 105565599039546)) (node (node (lf 127555161366664) (lf 8265006131814288850990) (lf 127555161366664) (lf 127555161366664)) (node (lf 128107132035209) (lf 846758097832984596) (lf 128107132035209) (lf 128107132035209)) (lf 3244303) (lf 8264916043329066860560))) (node (node (node (lf 42334217707533) (lf 819738703521300504) (lf 42334217707533) (lf 42334217707533)) (node (lf 132504104607913) (lf 8855355995265201438784) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632900) (lf 1098981670956531748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3359063)) (node (node (lf 2080579607) (lf 837756400565698590) (lf 2080579607) (lf 2080579607)) (node (lf 864792845495894168) (lf 116012436029490) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843297) (lf 9002947960054632546364) (lf 1843297) (lf 1843297)) (lf 94568603549726)) (node (node (lf 123708011454623) (lf 7822203208151649861676) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592305) (lf 792710503452721164) (lf 4362592305) (lf 4362592305)) (lf 16175145137) (lf 123158993305676)) (node (node (lf 33538393350157) (lf 1080966172666970164) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249052440094493458444) (lf 96767761055780) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3408159) (lf 7084387473004291375120))) (node (node (node (lf 113811198713999) (lf 900803496814116888) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638579221) (lf 954873080621727816) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023641) (lf 846773490995822634) (lf 2023641) (lf 2023641)) (lf 3342691)) (node (node (lf 88520954929289) (lf 1080950780444147742) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064504365) (lf 855771899257929736) (lf 33539064504365) (lf 33539064504365)) (lf 7449944167) (lf 95669054717996)) (node (node (lf 10773348927599102173188) (lf 7600878308063751618604) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 869298094524989600) (lf 8560136003903971360780) (lf 869298094524989600) (lf 869298094524989600)) (lf 16443580601) (lf 7379382255796850196496)) (node (node (lf 61027123585067) (lf 1080977167783411764) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 101165807632434) (lf 131405666967695) (lf 131405666967695)) (lf 3326247) (lf 8855337954478412857360)))) (node (node (node (node (lf 2483134469) (lf 7822176175558769311768) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622097) (lf 8265096208204882935862) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 103358119886884) (lf 53331750395921) (lf 53331750395921)) (lf 3375425)) (node (node (lf 88520417992845) (lf 756691607272882206) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638307680295) (lf 950362884998135822) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777865) (lf 7010609521500759752752) (lf 1777865) (lf 1777865)) (lf 3473791)) (node (node (lf 10805747853) (lf 8855274917277769089064) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705591) (lf 7674674271766769500168) (lf 69823216705591) (lf 69823216705591)) (lf 16107798700) (lf 12885426228)) (node (node (lf 57727649128485) (lf 918828890439909420) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 8781496933888400261134) (lf 57729796874309) (lf 57729796874309)) (lf 211114689167424) (lf 7822176171160722800656))) (node (node (node (lf 110511187435657) (lf 864774695634239512) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524526737) (lf 8265096210403906191418) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556881) (lf 130849266090020) (lf 123709085556881) (lf 123709085556881)) (lf 3375437)) (node (node (lf 6493974569610265067656) (lf 927828389891833886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737953542185) (lf 116010288283690) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056347) (lf 7010609525898806263864) (lf 2056347) (lf 2056347)) (lf 94568200896536)) (node (node (lf 105014166282395) (lf 918826691416653864) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015642808479) (lf 87970325807116) (lf 105015642808479) (lf 105015642808479)) (lf 7584211025) (lf 123157785346106)) (node (node (lf 10994736881380318609451) (lf 8855355985369596788782) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8560226109437932765320) (lf 855765297222008852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3440913) (lf 819734300642934800))) (node (node (node (lf 13758505101) (lf 8264979098121896673304) (lf 13758505101) (lf 13758505101)) (node (lf 8855301943827497320616) (lf 927847084810944576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1098997070630109380) (lf 828759092217905190) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3359067)) (node (node (lf 3691241495) (lf 7822284265248361283614) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 1044951124778221630) (lf 33539064487979) (lf 33539064487979)) (lf 123709958062240) (lf 105563719991326)) (node (node (lf 15100813457) (lf 819749693805723692) (lf 15100813457) (lf 15100813457)) (node (lf 4362543153) (lf 855760899175432204) (lf 4362543153) (lf 4362543153)) (lf 7852679219) (lf 131955623329876)) (node (node (lf 103365905588364) (lf 927847081589604404) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724033677) (lf 134151156957220) (lf 114912724033677) (lf 114912724033677)) (lf 3522847) (lf 8855274904083629555728))) (node (node (node (lf 113261375783055) (lf 918817895323631640) (lf 113261375783055) (lf 113261375783055)) (node (lf 64325524299827) (lf 1008918475173527628) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728663) (lf 1044931877552914474) (lf 1728663) (lf 1728663)) (lf 3309929)) (node (node (lf 101715094446217) (lf 7379481348182792060968) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 846751500763168776) (lf 12953559213) (lf 12953559213)) (lf 62129453998121) (lf 105564659515436)) (node (node (lf 10847144912193109426215) (lf 819749698637578284) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 55530505183301) (lf 846764700405825550) (lf 55530505183301) (lf 55530505183301)) (lf 135256306548920) (lf 8264825971336519286800)) (node (node (lf 61026049777679) (lf 116556688949300) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 855785095008075832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3260715) (lf 8855355968876922372112)))) (node (node (node (node (lf 1006706695) (lf 6420241640352802766872) (lf 1006706695) (lf 1006706695)) (node (lf 62125695672361) (lf 7379562422871689527354) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 130849266024484) (lf 62127843385361) (lf 62127843385361)) (lf 3547567)) (node (node (lf 97316511015049) (lf 6862963501421172195358) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505339063) (lf 116008409186324) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 8781496952580097933360) (lf 680011) (lf 680011)) (lf 83572547584016)) (node (node (lf 87971266199692) (lf 7600923341861002149928) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638307647519) (lf 8781496930589865377800) (lf 34638307647519) (lf 34638307647519)) (lf 69826438094895) (lf 15033172020)) (node (node (lf 57728186064937) (lf 8265096202707324796972) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 792714901499183124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 3318163) (lf 6420241635954756255760))) (node (node (node (lf 109961364504713) (lf 954846689523826712) (lf 109961364504713) (lf 109961364504713)) (node (lf 132503030849705) (lf 1080966173606936634) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855378520966094717072) (lf 936849882931986468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3408207)) (node (node (lf 46732801122323) (lf 6863008537417445982238) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719529) (lf 116011227922474) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 9002857885863061717048) (lf 6241820749) (lf 6241820749)) (lf 102264782405656)) (node (node (lf 8191210140627843104918) (lf 954855488435683368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144030826654) (lf 792710503452672012) (lf 864796144030826654) (lf 864796144030826654)) (lf 62129454063665) (lf 113262583201856)) (node (node (lf 26941055131685) (lf 1008901982499110958) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 7010591491709087449108) (lf 1663051) (lf 1663051)) (lf 3293461) (lf 918813493921480720))) (node (node (node (lf 17043571204103) (lf 7527136356769936703512) (lf 17043571204103) (lf 17043571204103)) (node (lf 8855301943827363070096) (lf 8855446067257749012544) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 680007) (lf 846777889042399270) (lf 680007) (lf 680007)) (lf 3318163)) (node (node (lf 100066162573463) (lf 8855337962174994251806) (lf 100066162573463) (lf 100066162573463)) (node (lf 104466222637210) (lf 6936606350433440595976) (lf 104466222637210) (lf 104466222637210)) (lf 942181) (lf 10604232734)) (node (node (lf 29140078370853) (lf 927836086473228332) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691389105) (lf 6936768482219049484300) (lf 106115691389105) (lf 106115691389105)) (lf 2007253) (lf 16107159664)) (node (node (lf 61026184060971) (lf 954873077803057204) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 130852622024742) (lf 61028331806735) (lf 61028331806735)) (lf 3260709) (lf 7600923328666862616592))) (node (node (node (lf 44531361898509) (lf 8265096191712208519192) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538930286629) (lf 8855446074954330406990) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002143725928598) (lf 104457765797930) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3285391)) (node (node (lf 7969822190145161576596) (lf 8855220874082240544808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 846751500763185160) (lf 1564735) (lf 1564735)) (lf 13282160193960348811304) (lf 123156845821996)) (node (node (lf 26940786663461) (lf 7822257251347178405932) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 78068144455694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2056379) (lf 6346391609265000529936)) (node (node (lf 131403519221903) (lf 7822257256844736544822) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 1044938478381236284) (lf 53331750412365) (lf 53331750412365)) (lf 3178801) (lf 1080943083862753296))))) (node (node (node (node (node (lf 548869) (lf 7526983234382605828120) (lf 548869) (lf 548869)) (node (lf 1071961176731410574) (lf 7822284278442500816950) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 44535523123217) (lf 3355754532) (lf 44535523123217) (lf 44535523123217)) (lf 3359031)) (node (node (lf 44531361882121) (lf 1080947481909264408) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 116007603879944) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 1044938474622779434) (lf 6510288921) (lf 6510288921)) (lf 3449251)) (node (node (lf 1302683) (lf 92367432876072) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 936823494652805128) (lf 35738356211743) (lf 35738356211743)) (lf 15638012073) (lf 102266258800686)) (node (node (lf 26940786663433) (lf 7600959372857044434988) (lf 26940786663433) (lf 26940786663433)) (node (lf 14228717765) (lf 855761998687059982) (lf 14228717765) (lf 14228717765)) (lf 8523800687) (lf 7526983229984559317008))) (node (node (node (lf 40133315338245) (lf 7527046284777389129752) (lf 40133315338245) (lf 40133315338245)) (node (lf 62126769446953) (lf 864793391492759610) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 936845484885409828) (lf 123709085573321) (lf 123709085573321)) (lf 3342661)) (node (node (lf 114908697043081) (lf 8855211861385427648542) (lf 114908697043081) (lf 114908697043081)) (node (lf 135252682399894) (lf 14160379940) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608356753915930) (lf 936849882931986482) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 102264245534736)) (node (node (lf 1302559) (lf 7600959370658021179432) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 9002947931467330224136) (lf 106115691405487) (lf 106115691405487)) (lf 16108085454) (lf 123157516910646)) (node (node (lf 128105521160329) (lf 1080958477025542188) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 936830091722522644) (lf 114912455598217) (lf 114912455598217)) (lf 3244301) (lf 7527046280379342618640))) (node (node (node (lf 2885787659) (lf 7527091320773662916632) (lf 2885787659) (lf 2885787659)) (node (lf 106114751766673) (lf 8855337980866691924032) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 936852081955274788) (lf 1745107) (lf 1745107)) (lf 3391829)) (node (node (lf 14295441557) (lf 7527109338470707314718) (lf 14295441557) (lf 14295441557)) (node (lf 12953526441) (lf 134154579509290) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 8560172059089269456956) (lf 1843423) (lf 1843423)) (lf 1080947480969371672)) (node (node (lf 12953329823) (lf 6862972516317008347180) (lf 12953329823) (lf 12953329823)) (node (lf 4362592317) (lf 936825693676011532) (lf 4362592317) (lf 4362592317)) (lf 132507192074449) (lf 131954818023496)) (node (node (lf 33538124898317) (lf 900822184887795764) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 9002857866071852417044) (lf 1679437) (lf 1679437)) (lf 3490073) (lf 6863008529720864587792))) (node (node (node (lf 81605370723245044522893318) (lf 7600959361861928157208) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11289920815357093109778) (lf 8855365006862502707272) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1777875) (lf 1071960072789655590) (lf 1777875) (lf 1777875)) (lf 3539297)) (node (node (lf 84628054252196339615170568) (lf 8855392005370522796062) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 137451705688218) (lf 7674485120582419595272) (lf 137451705688218) (lf 137451705688218)) (lf 7852564549) (lf 123156577386536)) (node (node (lf 10773132750418941878276) (lf 6863008545114027376684) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 869299194305118384) (lf 7010609501709550452748) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577896633) (lf 6715299469142098378768)) (node (node (lf 25841409253391) (lf 1080976068271767604) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 828759099197292592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3227943) (lf 7600959357463881646096)))) (node (node (node (node (lf 872488965) (lf 7379454317788934766616) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 900819989488533558) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843418185) (lf 96760244813860) (lf 62127843418185) (lf 62127843418185)) (lf 3391803)) (node (node (lf 10035389090457605750792) (lf 7379454321087469649950) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 792710505801580556) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777877) (lf 6936804530807277813808) (lf 1777877) (lf 1777877)) (lf 3359103)) (node (node (lf 12684894363) (lf 819747499614322728) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956063) (lf 8560081958509419560968) (lf 69823350956063) (lf 69823350956063)) (lf 1974477) (lf 11677974574)) (node (node (lf 57727112241161) (lf 900814491930394668) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 7231970431693979353102) (lf 13893181639) (lf 13893181639)) (lf 8523751489) (lf 756683905725431824))) (node (node (node (lf 40134926082057) (lf 8855211858086892765208) (lf 40134926082057) (lf 40134926082057)) (node (lf 91882494649641645491159056) (lf 918836587021303866) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178595473) (lf 103358119952420) (lf 132505178595473) (lf 132505178595473)) (lf 3457353)) (node (node (lf 114909770817673) (lf 864777994169122846) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772813337) (lf 14160314406) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 936852081955274802) (lf 1728667) (lf 1728667)) (lf 9664708624)) (node (node (lf 10551960982613777367054) (lf 900812292907139112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691307167) (lf 7010429357724455305228) (lf 106115691307167) (lf 106115691307167)) (lf 1974385) (lf 109963645616186)) (node (node (lf 127555698237576) (lf 8855301942174068244526) (lf 127555698237576) (lf 127555698237576)) (node (lf 128107668906121) (lf 6936768486617095995412) (lf 128107668906121) (lf 128107668906121)) (lf 3293455) (lf 8855211853688846254096))) (node (node (node (lf 81000834017446539126980612) (lf 7084387477402337886232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030800529) (lf 918839885556187200) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762089264516544363790356) (lf 96760244813862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3424599)) (node (node (lf 3691192343) (lf 7379562407478526738462) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 950373883201585212) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 8781695117560772362300) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 10603626526)) (node (node (lf 12953329817) (lf 8264925065921484406828) (lf 12953329817) (lf 12953329817)) (node (lf 35738222010417) (lf 76969169731596) (lf 35738222010417) (lf 35738222010417)) (lf 16174948529) (lf 13691240524)) (node (node (lf 33538124849165) (lf 102263037575220) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432139) (lf 10737827876) (lf 14027432139) (lf 14027432139)) (lf 3440927) (lf 7379535378184181071888))) (node (node (node (lf 113811198828687) (lf 7600977376260437671960) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325255864371) (lf 1080973870188331080) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777815) (lf 855780690384781354) (lf 1777815) (lf 1777815)) (lf 3178857)) (node (node (lf 101715631349911) (lf 783718697629237288) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559227) (lf 74769341120520) (lf 12953559227) (lf 12953559227)) (lf 7047274535) (lf 11543150636)) (node (node (lf 10773348927599370608644) (lf 7822239236948668891180) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 565315) (lf 8781496932788888633356) (lf 565315) (lf 565315)) (lf 15638143161) (lf 7526956208386795044880)) (node (node (lf 61026049810447) (lf 113258154016820) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 103364830920754) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162411) (lf 900799098767605776)))) (node (node (node (node (lf 2483200005) (lf 8264898033328603856920) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688721) (lf 954863185017077814) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 104457765732388) (lf 62127843418129) (lf 62127843418129)) (lf 3440961)) (node (node (lf 97316511015053) (lf 6420241643651337650206) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855638) (lf 1004406080526581774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777817) (lf 7231970450385677025328) (lf 1777817) (lf 1777817)) (lf 3506559)) (node (node (lf 12684894357) (lf 837761898123837480) (lf 12684894357) (lf 12684894357)) (node (lf 34638576082975) (lf 7231970428395444469768) (lf 34638576082975) (lf 34638576082975)) (lf 1957999) (lf 13422362676)) (node (node (lf 31338833158153) (lf 7822347323339725979692) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 87970862628884) (lf 44535120437257) (lf 44535120437257)) (lf 3187075) (lf 8264898028930557345808))) (node (node (node (lf 110512261177481) (lf 900803493190074392) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030849709) (lf 8855392020763685584954) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 134148203626532) (lf 132506252353737) (lf 132506252353737)) (lf 3391821)) (node (node (lf 7674638247921714299016) (lf 954849988058710046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737953542169) (lf 14160379946) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126021966727823514) (lf 7674692312553558081592) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 95667712540696)) (node (node (lf 105014166282391) (lf 8265069178910537269288) (lf 105014166282391) (lf 105014166282391)) (node (lf 864796144299327662) (lf 792721504743063564) (lf 864796144299327662) (lf 864796144299327662)) (lf 7584210993) (lf 131953878499386)) (node (node (lf 10994736874783114616842) (lf 927837189206294574) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8560262138234951729288) (lf 936830091722637332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3457297) (lf 837748699420852240))) (node (node (node (lf 112161729937549) (lf 8855274908481676066840) (lf 112161729937549) (lf 112161729937549)) (node (lf 8855234388183685070992) (lf 8265096213702441074752) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098997070630109332) (lf 846773490995822630) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3391835)) (node (node (lf 10671562903) (lf 8855301933377975222302) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 1071972722542493758) (lf 34638576115755) (lf 34638576115755)) (lf 123709957996704) (lf 112160789856286)) (node (node (lf 15101075617) (lf 837764092583641132) (lf 15101075617) (lf 15101075617)) (node (lf 11806208975238779568176) (lf 936825693676060684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2007157) (lf 14228111444)) (node (node (lf 1433647) (lf 1080969471201902644) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 10737762342) (lf 14027432077) (lf 14027432077)) (lf 3178789) (lf 837748703984304144))) (node (node (node (lf 1187857) (lf 8265069170114444247064) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1080976069211586636) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 1071953475719790634) (lf 2023623) (lf 2023623)) (lf 3342697)) (node (node (lf 101715631349897) (lf 7527055300772736909352) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559213) (lf 936823494652755976) (lf 12953559213) (lf 12953559213)) (lf 13282160193960349040680) (lf 109962706092076)) (node (node (lf 10847144907794660253702) (lf 7379535393577343860780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 46734143692805) (lf 78068144439310) (lf 46734143692805) (lf 46734143692805)) (lf 135255501242552) (lf 8855121781696298680336)) (node (node (lf 91277957943850287122169870) (lf 131949851967540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 855787294031331388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3309867) (lf 8855364976076177129488)))) (node (node (node (node (lf 2617319431) (lf 774702702281457688) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605713) (lf 7527136375461634375738) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192721) (lf 96760379080740) (lf 62128917192721) (lf 62128917192721)) (lf 3195205)) (node (node (lf 97317584773263) (lf 7379472335485979164702) (lf 97317584773263) (lf 97317584773263)) (node (lf 104465954168982) (lf 116008409251860) (lf 104465954168982) (lf 104465954168982)) (node (lf 679963) (lf 7674701315354766327856) (lf 679963) (lf 679963)) (lf 86871082516496)) (node (node (lf 103364831690900) (lf 8265006128515753967656) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216672815) (lf 7674701293364533772296) (lf 69823216672815) (lf 69823216672815)) (lf 110620845065368920025317422) (lf 16107044916)) (node (node (lf 57727649128457) (lf 8855392013067104190508) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 81367216193556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 3326211) (lf 774698304234946576))) (node (node (node (lf 109962438246537) (lf 1008889885857579032) (lf 109962438246537) (lf 109962438246537)) (node (lf 106114751783057) (lf 7527172407557188288576) (lf 106114751783057) (lf 106114751783057)) (node (lf 8855446076609906966672) (lf 1044936275599491108) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3440975)) (node (node (lf 46732801155093) (lf 7084369466302363254814) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 116011630624810) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 7674701319752812838968) (lf 794719) (lf 794719)) (lf 105563317338136)) (node (node (lf 8191210140627843104910) (lf 8855446054063609479208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 860289795624386718) (lf 76969169682444) (lf 860289795624386718) (lf 860289795624386718)) (lf 7583965233) (lf 116561118134336)) (node (node (lf 33538393350187) (lf 1080959576537169966) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 7674674278363839266836) (lf 5302231115) (lf 5302231115)) (lf 3375385) (lf 927820693310439440))) (node (node (node (lf 25840603766799) (lf 7600923333064909127704) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 1080969472141819968) (lf 32439284441139) (lf 32439284441139)) (node (lf 974919) (lf 1044936275599491110) (lf 974919) (lf 974919)) (lf 3375457)) (node (node (lf 1253401) (lf 900806795349000222) (lf 1253401) (lf 1253401)) (node (lf 137451705696443) (lf 7231754255613330292744) (lf 137451705696443) (lf 137451705696443)) (lf 876647) (lf 94569274638376)) (node (node (lf 24741763391493) (lf 954857684640104492) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115691389089) (lf 7010555458514021908492) (lf 106115691389089) (lf 106115691389089)) (lf 2023543) (lf 5829855753602429288464)) (node (node (lf 26941189316623) (lf 1008916274136809524) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 96767761055786) (lf 61028197523471) (lf 61028197523471)) (lf 3309861) (lf 8265006115321614434320))) (node (node (node (lf 26939175854089) (lf 8855392002071987912728) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538930286613) (lf 1080977168723214414) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288981) (lf 846777889042399274) (lf 6510288981) (lf 6510288981)) (lf 3342703)) (node (node (lf 7969822186296669536392) (lf 783718702595293224) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 936823494652772360) (lf 35738356244535) (lf 35738356244535)) (lf 13282160193960214593576) (lf 131952938975276)) (node (node (lf 31338833174565) (lf 8264979109117012951084) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747322053) (lf 846754799298068494) (lf 117111747322053) (lf 117111747322053)) (lf 2056437) (lf 711647909451644944)) (node (node (lf 131404458745999) (lf 8264979114614571089974) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 1071960076145508412) (lf 62127843434573) (lf 62127843434573)) (lf 3244337) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 90119) (lf 8855148807692109463576) (lf 90119) (lf 90119)) (node (lf 1071961176731410574) (lf 8855301946572114755638) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53331750412305) (lf 101158828163108) (lf 53331750412305) (lf 53331750412305)) (lf 3408183)) (node (node (lf 44533509398537) (lf 6420223629252828135454) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538661720085) (lf 950362884595482632) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973286937) (lf 1071960072789655594) (lf 5973286937) (lf 5973286937)) (lf 3187075)) (node (node (lf 1532059) (lf 6863008542915004121128) (lf 1532059) (lf 1532059)) (node (lf 69823350956087) (lf 792708304563732488) (lf 69823350956087) (lf 69823350956087)) (lf 131957033337000) (lf 105564793733166)) (node (node (lf 57727649128487) (lf 7822320301741961707564) (lf 57727649128487) (lf 57727649128487)) (node (lf 14228750533) (lf 6936768483318561112078) (lf 14228750533) (lf 14228750533)) (lf 8523735103) (lf 8855148803294062952464))) (node (node (node (lf 22541666230281) (lf 7600833261072361553944) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695639569) (lf 8855337977568157040698) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178595529) (lf 1044931877552914468) (lf 132505178595529) (lf 132505178595529)) (lf 3375433)) (node (node (lf 114909770817677) (lf 774706005782396958) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 116011093688356) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 1071957873766367282) (lf 2056415) (lf 2056415)) (lf 105562780467216)) (node (node (lf 10551960965571011592206) (lf 7822320299542938452008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 720654015100207116) (lf 106115691405471) (lf 106115691405471)) (lf 16108085422) (lf 131953610063926)) (node (node (lf 101166882300040) (lf 918829986595897390) (lf 101166882300040) (lf 101166882300040)) (node (lf 128107668906181) (lf 1098959680723779604) (lf 128107668906181) (lf 128107668906181)) (lf 3293453) (lf 7600833256674315042832))) (node (node (node (lf 2885804043) (lf 8264961083723387158552) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607917) (lf 900825487046672448) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1044938474622779428) (lf 1744981) (lf 1744981)) (lf 3473749)) (node (node (lf 14228324501) (lf 8264979101420431556638) (lf 14228324501) (lf 14228324501)) (node (lf 12953526425) (lf 950362887279837232) (lf 12953526425) (lf 12953526425)) (node (lf 1827023) (lf 8560226102284798001212) (lf 1827023) (lf 1827023)) (lf 10201579544)) (node (node (lf 15100813471) (lf 7379481350381815316524) (lf 15100813471) (lf 15100813471)) (node (lf 35738356228145) (lf 846753699786440716) (lf 35738356228145) (lf 35738356228145)) (lf 132507191877809) (lf 13422805064)) (node (node (lf 33538393350181) (lf 927843783054671924) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 7231979442191768993812) (lf 44535388872717) (lf 44535388872717)) (lf 3522841) (lf 8264961079325340647440))) (node (node (node (lf 96217938927759) (lf 7822320290746845429784) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538930286643) (lf 927851482857455688) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827033) (lf 96760379080746) (lf 1827033) (lf 1827033)) (lf 3195235)) (node (node (lf 10330573028832560988168) (lf 954849990877544478) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548349) (lf 7674512142180183867400) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 131952670539816)) (node (node (lf 10773348927599370633253) (lf 7379517379178834346028) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 869299194305118368) (lf 7231970430594467725324) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577798329) (lf 6862873421732043227152)) (node (node (lf 61026049810471) (lf 112158642372660) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 846773497706807344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3260711) (lf 7822320286348798918672)))) (node (node (node (node (lf 2483101701) (lf 7527028270378879615000) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 918834387998048310) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 3355787300) (lf 44535388905489) (lf 44535388905489)) (lf 3522875)) (node (node (lf 10035389090457605734408) (lf 8264898036627138740254) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 950362884863918092) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 7010591507102250238000) (lf 15101272265) (lf 15101272265)) (lf 3383707)) (node (node (lf 10403094669) (lf 7379535391378320605224) (lf 10403094669) (lf 10403094669)) (node (lf 34638576148527) (lf 936823494652870664) (lf 34638576148527) (lf 34638576148527)) (lf 1974445) (lf 12214255668)) (node (node (lf 31339370061861) (lf 7600977387255553949740) (lf 31339370061861) (lf 31339370061861)) (node (lf 13826064583) (lf 7674692289463813898254) (lf 13826064583) (lf 13826064583)) (lf 8523620417) (lf 7084306408210998558736))) (node (node (node (lf 79791760605864921497911300) (lf 774702707247513624) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524526761) (lf 8855364999165921312826) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 104457765797924) (lf 123709085556937) (lf 123709085556937)) (lf 3539273)) (node (node (lf 114910844559497) (lf 900806791724957726) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953558553) (lf 116011093688358) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 1071960072789655602) (lf 2056395) (lf 2056395)) (lf 86871619387416)) (node (node (lf 86441664369572064459407374) (lf 8265060171711282511912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309487) (lf 7231790286609372577804) (lf 105015911309487) (lf 105015911309487)) (lf 7584211049) (lf 112162668904506)) (node (node (lf 32438747504683) (lf 864786794422992942) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 828743699055132692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 3375377) (lf 774698309201002512))) (node (node (node (lf 9887797121270128132100) (lf 7379535382582227583000) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607889) (lf 7822347334334842257472) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632852) (lf 103358119886886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3490135)) (node (node (lf 2080563219) (lf 7527136360068471586846) (lf 2080563219) (lf 2080563219)) (node (lf 34638710399027) (lf 1004417078730031164) (lf 34638710399027) (lf 34638710399027)) (lf 123709622460577) (lf 100066161770526)) (node (node (lf 15100813465) (lf 8855220876281263800364) (lf 15100813465) (lf 15100813465)) (node (lf 4362575929) (lf 828739301008556044) (lf 4362575929) (lf 4362575929)) (lf 132506789224625) (lf 123159127523406)) (node (node (lf 12685025453) (lf 900825483422728244) (lf 12685025453) (lf 12685025453)) (node (lf 13758980237) (lf 101165807632420) (lf 13758980237) (lf 13758980237)) (lf 3473695) (lf 7527109330774125920272))) (node (node (node (lf 95668115996815) (lf 8265060162915189489688) (lf 95668115996815) (lf 95668115996815)) (node (lf 33538661834789) (lf 8855365009061525962828) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728711) (lf 882802288551657514) (lf 1728711) (lf 1728711)) (lf 3211625)) (node (node (lf 101715094462601) (lf 6715398561528040243240) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 74769609555976) (lf 12685107373) (lf 12685107373)) (lf 7449927719) (lf 100067101294636)) (node (node (lf 30239724216359) (lf 8264961094718503436332) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 7231979437793722482700) (lf 614467) (lf 614467)) (lf 135256306680024) (lf 7600743184681767469072)) (node (node (lf 34637770711055) (lf 1008922871206674484) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 134151156957234) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3195179) (lf 7600977371862391160848)))) (node (node (node (node (lf 4630683653) (lf 8855193843688383250456) (lf 4630683653) (lf 4630683653)) (node (lf 35737416605737) (lf 1008906380545622070) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 114354578341924) (lf 62128917192777) (lf 62128917192777)) (lf 3473729)) (node (node (lf 114908697059469) (lf 774706000816341022) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 950363984509779982) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 7674692308155511570480) (lf 761931) (lf 761931)) (lf 3539327)) (node (node (lf 12684894349) (lf 7379562412976084877352) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705583) (lf 7674692286165279014920) (lf 69823216705583) (lf 69823216705583)) (lf 69826572574799) (lf 13690830900)) (node (node (lf 57728185999397) (lf 8855364991469339918380) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 87970862743572) (lf 57729259970569) (lf 57729259970569)) (lf 3195139) (lf 8855193839290336739344))) (node (node (node (lf 110512261243017) (lf 918817891967991832) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783081) (lf 954865384040333370) (lf 106114751783081) (lf 106114751783081)) (node (lf 132505178546321) (lf 846777889042399268) (lf 132505178546321) (lf 132505178546321)) (lf 3457357)) (node (node (lf 3422724115) (lf 1080950779504132126) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 116010825220138) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 8560136028093227171896) (lf 6510321749) (lf 6510321749)) (lf 10200973336)) (node (node (lf 105014166282383) (lf 8855364989270316662824) (lf 105014166282383) (lf 105014166282383)) (node (lf 864796144299327646) (lf 846764700271607820) (lf 864796144299327646) (lf 864796144299327646)) (lf 7584161873) (lf 12483280954)) (node (node (lf 10994736881380318601226) (lf 954858786970566702) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8560262142083443769480) (lf 1098959680723894292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3522833) (lf 864770297587728400))) (node (node (node (lf 1171471) (lf 837753102030815256) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 729159) (lf 1044931877552914470) (lf 729159) (lf 729159)) (lf 3440987)) (node (node (lf 12282175639) (lf 864777998329970718) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 5460866824533992112136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 843877) (lf 123155906297886)) (node (node (lf 106113677861009) (lf 900814488306352172) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421881) (lf 792710503586988044) (lf 106115691421881) (lf 106115691421881)) (lf 1675403390463279156) (lf 131956428636256)) (node (node (lf 26941189349415) (lf 105561572507700) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758931085) (lf 101165807632422) (lf 13758931085) (lf 13758931085)) (lf 3195173) (lf 7379562399781945344016))) (node (node (node (lf 9346855575561) (lf 8855364980474223640600) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 8855392031758801862734) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 101158828261418) (lf 1630359) (lf 1630359)) (lf 3162479)) (node (node (lf 119309428072601) (lf 7600842277067709333544) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581245) (lf 1044909887320260616) (lf 1581245) (lf 1581245)) (lf 108807456308923179341512744) (lf 112161729380396)) (node (node (lf 10847144912193109417990) (lf 7527109346167288709164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681079912863791333380) (lf 792711602964299790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 134155989614776) (lf 684626316653428752)) (node (node (lf 105015240155279) (lf 7084387493895012302902) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 882808891795603516) (lf 1712209) (lf 1712209)) (lf 3326251) (lf 8855446040869469945872)))) (node (node (node (node (lf 2617368583) (lf 6715389545532692463640) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 7600923351756606799930) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 828759092217905188) (lf 114912858317001) (lf 114912858317001)) (lf 3227973)) (node (node (lf 114910844559503) (lf 7527046288075924013086) (lf 114910844559503) (lf 114910844559503)) (node (lf 135252682408119) (lf 1098994317488193556) (lf 135252682408119) (lf 135252682408119)) (node (lf 1007691) (lf 7674728336952530599984) (lf 1007691) (lf 1007691)) (lf 94567664025616)) (node (node (lf 103364831690892) (lf 8855301938875533361192) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216672799) (lf 7674728314962298044424) (lf 69823216672799) (lf 69823216672799)) (lf 110621361578709332567638062) (lf 1032244)) (node (node (lf 101716705222793) (lf 954857687458938924) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 828743699055018004) (lf 114912455614601) (lf 114912455614601)) (lf 3547567) (lf 6715389541134645952528))) (node (node (node (lf 109962438312073) (lf 1080947480969248792) (lf 109962438312073) (lf 109962438312073)) (node (lf 132504104607919) (lf 7600959383852160712768) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906933904) (lf 1071957873766367268) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3457359)) (node (node (lf 46732801122309) (lf 8264961087021922041886) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107875993) (lf 116012436029482) (lf 101717107875993) (lf 101717107875993)) (node (lf 778319) (lf 7674701321951836094524) (lf 778319) (lf 778319)) (lf 113259898847256)) (node (node (lf 8191210140077751713934) (lf 1008898683964227624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 828739301008506892) (lf 1581121) (lf 1581121)) (lf 16175194345) (lf 123158187999296)) (node (node (lf 26941055131661) (lf 918834384642424884) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 9002839851673342902292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3408153) (lf 1008885487811067920))) (node (node (node (lf 43432789811215) (lf 7822284261949826400280) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284424723) (lf 7600977402648716738632) (lf 32439284424723) (lf 32439284424723)) (node (lf 581655) (lf 855787287454646310) (lf 581655) (lf 581655)) (lf 3408225)) (node (node (lf 10330428896601853558792) (lf 8855355976573503766558) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065261210) (lf 7674476113383164837896) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 13060808272824844976194) (lf 95668786282536)) (node (node (lf 55528357437477) (lf 1008900880973856812) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 7231916387398939181068) (lf 106115691323553) (lf 106115691323553)) (lf 8523800631) (lf 6198790635077291409424)) (node (node (lf 61026184060967) (lf 1080973869248479284) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 103364830920746) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3326245) (lf 8855301925681393827856))) (node (node (node (lf 44531361898505) (lf 954846692342661144) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524332597) (lf 1008922873220038740) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973385289) (lf 855787287454646314) (lf 5973385289) (lf 5973385289)) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 927833887449972776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244527) (lf 1044909887320277000) (lf 35738356244527) (lf 35738356244527)) (lf 16175145161) (lf 11543756844)) (node (node (lf 22542605918217) (lf 8855274919476792344620) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 792711602964348942) (lf 116561924391109) (lf 116561924391109)) (lf 2056381) (lf 6862900443329807499280)) (node (node (lf 104465417232526) (lf 837769594705231926) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535523155985) (lf 1098981673909780540) (lf 44535523155985) (lf 44535523155985)) (lf 3162419) (lf 6346391613663047041048))))))
set_option maxRecDepth 524288 in
private def p18585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fc31f4ae58052039a56fc43909a92a2605e80e089b7041426d4a5f885a0fca346c5610ae51a0e21884d08bff0bb42ff466b80520382334c48308321332333c06b19bd174e30d85d28c9712cc2c146458b9a0a54304c6850c11180e33085c18d0a1702300c57b05e2160a2ffc57b0b0517ee23185bd0d1e192a2f9c68f0c0a0a522e4c0cd0622114a26fc4bd0206133432e868f01960c5426f45778aee1722229c485097a040c2f2812886fb0df4229434d97e60d345f445ef8172038a2f6c44508a5134e0a984d28bcf14fc28945e585ba038a2f0c0cb036117660a18cd28b8b0b9c2c145bf89e20a9c2ba4173896e110c0658485098605ca2ddc25d1955058e23e8443019602f40948163089d169e15682948aef1a3c32e44df8b9204a226dc4c90656036409d4161892a0582228c2b508a1059e240844302cd1366331861889af13140a78ce488a3110c24080cb017a038c2de85bf0d1e1a2c2e486450252126422743a78ac20b3e24984ff0ae90986262849104c10996347868c84c7039c13e80e084c30554269425f898a134a0d9c38d076d06c62618301020604a20b9c44f0c8a1a2c2e585bf0cbe049c070807f099905c6345862882cf113c07181658c8a1a2c2df41638c8a1a2c2e5416181ae03ea0afc6630ba105762e4868f0c25013e2468572800f12142664005803205a2001c00516162bd400181bb1609000e003800315f9002633185c4800f15dc5874003800a2c2c57a817b161e000c58e8293000e07540b285d50d0e17842ff817100120982003c003163a001c587400580062c745878005000f0b54582400595fa2c145878007164a154c57a827700062c740ea829304c6180c33d85e70be6013c57281fb1646142c2778004809f011c00f8cfb036d001e027800700062c740ea8b0f15ea2c1416a8afd02ba0a4c2f8868302bd05760018b1d161e0b540ea815c82bf136c26b85e50c0205cc0b08262809f000c58e81d5161e137457e8293009e2c8c0fd8b0515ca0b5400f81770bc61a242f7815d836216ea027c50b1609001e2288af50b022c5c00381c11609001e5878af504de000c58e82cf03aa05b42ea86870bda06cc582400582ee001c0db400383aa2bd40b38b05000606ec0e081c302be2c2c58b8adf03ee07e457e8ae5164605f40c080470a1613bc5898b21009e06dc2f886830cd215ac5878b25000a154c26f404f95ea2c1400181bb1616059c57e8181164207e459184ef0a1607dc5728047003e070c56f81c1162e057c0ae81d5161e16045928553000a137c33586110bd616740bb825f00150016544836d163e0f5c1c18387074e046422a400382ce2bd400186830be217ec585817b15f9000e0b38b0f15ea1764334804f000607e457e8b2302fa060428584ef16262c8467982770aa600140b64003809e18042ec816715ea2c2c0c7819316262c845878af50ad62c9413b855302da000c00a801304ca2b9c56f82d30b4d013e3008167161e2bd426d84e702c22c940278ae7016e099416985ba809f2bd42738b2509d22c7c0b3816309b2075467183c507ae2b7c022804e82cf2bf40b38667162d059e5828b0f15ea09bc0e081668ccf2c3c57a866714be059e5828af502ca059c2ea8ae50d0e07f46678b228ccf2c145878af503762c2c0fb81f915ca2c8c28584ef0fde17842f186870d1217543338cef0b022c94273855302d6001600284de99df2c3c57a8a5f84ee297a2fdc1f90bf607540fb81b5008e2b920b2caf519de05946788b16999f142c6674cf98a1607b402381b499df33bc57a4167803e079467e817509ae13740b38cf919d933f62f085e30d0e1a242ea85ef02ce13646764cef99de05942288b2499db011c0f281b4999f079c2778cec83632bd40e08ccf03622c8c02381fb15c933ee26e817699f3187c2ea46238cb6188a67bca650ba933d61e784b499e715ac592437986da11241bc4ccf8a16333a678caf5002a004c573811915bd114657a8019002a004c58f8ae715be11445374cef89ce0a240b34a638a7e141a2bbcaf504de09dc53145718ae211ac2bb46718d0619c2676c5e10bda05d400381b4997b15ec17145fb8a162c8a2cbc597001508b62fd822c94df0f5c1c3437b86da1394224837a8b8f039c2cfc59f0b8d188631086818cf61a02027c04f0369299634385e08b3316642f245fb8bc21a1c2fd4a63962e297e2c08b248feb178c3f9c6890bdd16ee2c08b168b37166c2dd461f8d0e17b22d3c119162d169632d85a68b47122c22a404f809e17b22cac5a50d06187a027c5950b46013a3f7c01f03ca05d23f5c5af0fcb1a3c2e4440d820e15ec17882e087fb0ff43f987ef081a0fe43fa43fd94be1fbc3f583fd0fc9297e52f8a6307fe299252fc4150812297a1a7c34f197a0d1465a434f86920d3c65f47f38836103c2028a6e8fdf1fbc3f984030fc533ae00e84ed02e933a640d8943017a252a316c67f0c592bde0c3817b15ed339e2628ce58922134a66ec10502710ee62638cdc87670ee423483b299c711441c344fd8d16191227dc4fd09ae13ea1e4c3bd0791338624784c5084a134266fc4c7071a0f0420f83ee99bb0e341f9442f898a10bc2684cdb81ce0b762e4868f0b790b6e16e84b305b5336615482fd19af097414a4cd5819a02f40724cd3820a04ea668c0d30251333e0f582d10365) (ReplayFast.packedGroup 6 0x59c14f83651ac6092c36e80270d1202f46748953061e25520b3c4b7054e180c0b38d43882602f44ac4d3f9a7e350c3d0879d063e02f46b7c2ad08a535b6209841913051a5606584b7088612f43d689a512e225fc2af8579063e346c08185cb0b9a1f940af864d0c62197434a83bb071235442c483f7080e14541f689969ad70bdc6b4c57b1acf041c1714d63896e032c6b18d5f1aa2172c20984fd089e02f44b0850d12b1357e0658d5e9ac7197432f87e509fa04b46b1844e85770aec12583649acb00ac0464d6380ba33a26acc98d12a21064328805d0cca16dc0464d55864235626a8c4b7091534563f2865d0ca105ce37981550de634ec0b98d151056266c69c8989028a228c6a886f312de268c065802905be25f468d85cd0b82038405e895e85bf0bdc083857b06460b7a6a8c029028a228c4d18d5512fa346c2e685c119aa257a68acd631a2a162c4cf4d158de605cc68a8d3b096e162c6a3898d1a86105c01486510cba198433287e50b8216dc15e82f70196038405c80bd1aca35444b14d65820e0c8c09083650092082c0474d159a7634546b1c58b105d34562c58d151a8e26344cf898112e6105c25b8d2f1a41358606582fb0652357e680812d020601744a24d5d931a346c4ba4d4d857a35326adc31b1ab301740964603854e0b1430186dc82e7124c0b94d57862a04aa0b9c6f302e61bea6aac5ff0aaa354c4af41738b1634ec6aa899f105e350c6a38d15057a15844c0857312c6040c2aa80bd02e535564178d3b1a2a267c6a18d4712e6260425b841d02060c4424585771a0134562ff8555133e350c25b841d0916258c32f80bd1a29354e06580bd055a038c0b385bd09321f946674d519a3625526a7cd3d1a86346c3d04d4d846e0d9268fc05f1a3e0f8a6a5c5050ae9180e01380070c06032c6a4c1451131351e0a288a69a8b017c0934d1b8206346a6a1c1510f5d35060a887609a7f05443cf4d3d82a205143bd4d3b9a7620a4242899a9a77120423e882a9a7305443d547a9804e180a312c6250bbd18de0a887a88897017c5e743c989760f2431b844a9a47348c0934d378fca04aa062c0c508a934d61c683ec81f711e407d4d3380be04aa698c38b0d0d34be2bb848a9a5b11a423b80fc9a57104c2454d2988f203fa693c0d501fd349622784fd0cbe122a691c45f07c1348618881031a25347e25081269a3b0e3421e45f384ba17ca68dc3191a01346606682ad01c9345e2e086749a2b13f42274d118716017c68886748d131a242274d118c560e72687c63f0b9d05960b280de99d70ccc15146758b9a18f433a4cd5819a0ab40734bcf87160f82592c49109a1191e2bf84b48c6f18dc32344898912097a57bc49109a519f627e862b0b82113c070855508be19f252fc3c107d91a3e25083e08d17041c178811c8d1305940704687877a0f7a342c4750ae919fe0b2844c8cfb34441ce467b879a12d227cc66d09f117b62ad85ec8cef0e341d746038562180a33ac4bf1a1d058e25b81628cd3157c59244df890a137a228c4c308a1198e2408cd48cb7085c5e74659898e297a328c4bd0cd10016274800489a71314269461b830a2bda1bbc18d19d504ae261812a86db0db41bb43e1897e0f82227c443089d112e221844a825f130c09741278986049a096c4c302591626260858887cf12fc1f343e5897e0f921efc4bf07bd0f8e25f83e28c1f186c307464f8cc619422cec6630b39165e34485968c3b1a2430e45d78d12175a31bc67f0c6d16d633f85b48c631a14318464d8d161932308c68f0c9d0efe30883be8caf184433e46558c2219d2312c6110c4916b632d85ac8b43196c2d045b98cf616e2329c6870ced129632b84a48ca31964252464f8ca61292326c6550949118e32884628c631934231459d8c9e118a1dfc631077d002e2ce800a9a27034c094c4c302511336242848b897a13321bec48b06f933f608281410277035409d4cdd892a33f20b0c2c302c10dee00b837a99a7132466e44d5898a1352268c4c509a10fbe26383ee87e3131c1f843ed898e0fb21f9c4c707e50fd626383f489b713246694139899204e209dc4c9027504f6264813c891f051426d442f891e10ba56fc4c502a62b7a688c4f10ae104fe264813e8bb313242ec4d0f824e12841f04603819a001e24284bd01ce180c0034d0d8a1a0e0a229c0cb08a5342e24984ff0add342605680409a0f131c1c6847a9a0b18342e54d03874211ea341c2b1019a059a31ac4c50d0505c61c583c9073605c431a4d018986032c094462b8d0a18aa2e8c53f0ae113662e884d906a933fe01687a299fb1584161857499f718e4313444d88861132679c02b011d33c61c5839c99df02e422ac48d08a933962e68609052d334606580e2999f130c18f8cd097e7130c18d8cd097d318b42e145b78c3616da2d9c5c10b6518e63478638979f089411187ac81d3009c015882281bf03a422c80de964b0c7458f4b238b82185222ac44508a90df6222837c964311b423c8572878712d428683c2871f11ec2b784ff071d11562ad8454963f05bc14b4b1d884e0ee22fcc67f0bf10a7e11f8364853b0a7423c829e9627032c0b34b0f849e0daa585c1031609168e22285a2960b0a5416b86070c1b1a2c3064afd88860dc422546058d1e181257ac4c5086a123c2684ae784de2f3a349c6930c7f)) (q (ReplayFast.packedGroup 6 0x12dc22786430fca34021a6c109099232ba1a1c34d06820d0c5f2488985f22222586c143020a3582325c64b023d2bfe60e8bbf04d22e9a576c54d09a9186e5768b0d0c36302c0c88afe96ab2d145aa4d8d804e001a6bdc24b06d534ce6bd8c2c995f15ec25a4b97863234ca586caed161a309c0bf8c56931326240944b95972e09dc5ca4ca784ba363261fc519186730cc6538c3f04de32e2653c26904ce3122619cc33194e09ec6574db3864a0da233bc4270ced0cbe19782a29b63156c30047c98faa0c443e44daf8b161f4a6d6c97f0b1626026d5c1a304a936a60818d009b4f194c33648c5860623126d2c02f1b4716842ee4d8f8346153c12d4ac98a96096a558c3ab00792aa66c788d693ef0c644fb488980a2047a2abcaa9159205ec55843218642224c18d890c86430c8418e88888aa7139c2a9855691770c3418383031175230e18f8313118536863c78d9f8f2a163c3cc4d9d803a32926c7c3111449360e1ea8d709aff0eac21f4d75803e07cc6524d51898e14fc2924ca589de05d249bc407083a24da639c65d187711f46a843fb923a246c1fd8918986305d427b8c198caa17aa5dec4950ae92ed627584e31afe004c0b44ba5974a2ebc1438c2a974b09c41378b9e96c30bc46c145ed8bda2ef461d8275194917b62f68bb5050230c22f6c26904d62e922bbc48d0bd90ea61d483848917115c22f848b0aee04a257cc3a907052bc617b824f1ae92bb65788193030e06745764af195e206640c08af895e3363c5784b4d969a321462381bb19312d365a681bd038e30625a6cc27038231ca59ecb3d16c231e40e68b4c96c307040e18b60967b303c61681c516792d165a28c4503862da25a2c1c503822d125aacc8316aa073460b4d9b985e0b446074d998302061c6104d9782aa097a078c0f1007136566368c230382324a692c47d1a49364e6c986ec931311f44c44d938dde09743784d9188421342647cc89191e0b546344d8f831a300a6c6c2ab1855307660e8d8d186a0a145ce4d8d85060a045db4c1d99522ebc1468c2a96af307459e81bb16ad30760e181bf1839319e5a68c670392303a6c5cd8b082610744384d8b8eea10443b64d89828a36021f1c3e31b0f125c2454d5f828a357a6c2c2db0e21126e2e7863f0b9a130c02f838b0c62126c1f04d83820e047a298cbfb0a622ff26c0c105023d35fe27b86550bbd0b4e1698bdc967735fc59d827504e22f426bfcb9717da0a1c5e64d059a0a0b5a312c62506d935f663c8d7b8376322a6bcc14505ee35de082811c9aeb05441b44d7389ee00bc339c5a10ce535c61f5843c9adb2d2c69048a9819a032c4544d6180ce04f25ccc43309a92d2e0af860a96772e641378b948bcb034c2f28d128397072c6b08b3b18d607345a54d61837607240e38b50967707040e18b5a8397072c6108b3b038a30320e5cd611672072c6094d61837e06f45a04d5f85ee0da2589c4b71625357606585e51a0135666a0811e9a9f12ec2274bff97fe0fba6a4c4b7089d2ffe0fe83ec97a72ffc5e94d418a1a143c02a4bff9a8209cc6a44bef819a038a5e9cbff17a62fba226c37108992f4e1378bd29a930a245e64d419a822fb26a3c42b09a9350613b8bd09a7b10c426a46958626157c34a4d3982aa135267fc38d084e0eda05ac05301690e9e15e83a6931315dc6a8468d804e037a33ec02719fd197e15e868c85bf105c4c642cf87d610fa0b9c5050881058e379815502c5059e2a684d082c705cc3798167028a34ec15e856102c62684415899b1a72228c4d182cf05be032c4c4897d12be00a468d80bd0b9a18de2e080e082c7059c2b082bd05ee05140b188291a8220b43ff882f096e0b3c16f88231042194408183190cba1f94095805d10360a7e194829e82c7059c2b082bd028a34ec0b186371142267c4ce80cb059e0b7c4ae898712f600a468d8103063215e42e585cd0c1a1704131c0e104c6039c15dc26b05ad058e2b082bd02a20bdc0a284b702c60b3c16f82bb1a7a227444b84190052194405e865f0cfa198215dc2bd0ac20b3c25b80cb1a8e0aec3f2865d1aa21944209850d13050aee06582bd0ac20b3c6b08d5d053e0d9415d84190052357c10586dd000e356418c82b712a9351e25b8d4f0f3a1e8c2e585cd0fca02f427e85c10cba038422683951aa1058e25b84bd0ac20af43d688a5134a0b7c4bf8d1b02060c643f2865d0ca2262c249857312c215540b14167828a34ec0b3882b1146032c4d1896f133634ec6b5897d1a3617342e0895f1a7f02f415680e282cf05140b387ff105e207c18f855f01a620a425b8d6b104220740818d210af209742e585cd0c1a13f430482d7052a09fc13e844e82cf05140b388a1133e25b418f855f019635ac4bd895d1a360ab412e864482cf05146b581671a92351c44d80cd0abe0c4c44b80bd055a1a5612e80e30c070a542e8c6050b79059e0a281511ad60bdc34a8d3f02ce0bec1ae833d0ba215f43014d438a46108e21183f08c0715c4286850109fe152436e804101d235b400145d18b0614342aa85d11a02040c4b289811aa625522e8c4b70b961f9427e865d089e350c6a8416782a235ac34a8d3f096e0bdc0b3857d0a1a174430183651ac7152c2b8460386c6180c1fb84130832154427f89828ba314342e8860308261bda0b3c0cb096e0bdc2c1850d0aaa) (ReplayFast.packedGroup 6 0x116422f848b0b1e28442c88cdd14fa13c428084ff12723774533448b8fca34845298a030b16337452884f10a0213fc48d8ddd147d11366f7800b029a0edc50f858f14610f8e1f183190602294a1f1ca1f061a28c21dbc00b029a37bc06283b718760f8c226850d18e6163c241c59115010f8e51b858f14410ede005814d0cba3784226865d1bde002c0a68de107c60eda226c31906020c441f18a08883f18e43f28d1e8447088c6b243e38586158417d80d705450ede69289f714490e6e69288ba86fb11f46a4437588fe11321b7c091007905c6202849a824f12046a940e189021a22067c3f902e1009601482628017002c363850d001627e409284cb00ea056419f80cb090a0bdc012837d019e17342e787e50b8217e432e80e119be34d428880570a2a058c0fa8127083a26f46f281fd06ca0b1415e8a18824f107c69a8cdf18762a044db82211bca07f464e8c7105a2325a070c0e1083a37aa070c7e50cba173c2da8493090a30ec5408a7900be361c1f183890a6a02340118027127614141db80d187a20ed2067c37d0196040c6ab8d21024e015c02f8cdf14fa284453c89b5083a353425b893913da0adc6c64025824a132c03a81590a1a002c4fc8def1bf2009406787e50cba30ec3aa40cf9bf2009417b8d571a4236a44d882fb019e0af414e40cf890a032c4fd89c30c6e30ea012c4850196123422a855b0172197c01285cd0b820384668802913c20ab45064025891a156c32f8d210e51002e4fc8103024a132c03a8159067e162c2bc831905ee14343a2800b004a21f423e84b701a221dc1e08cdf1a6a0e3420f851100ae14540b1812b0b9e174c2fc869703ea1624418855f1bca2ffc067884881a30c64081805f080e2e5a012c00b024a132c03a815913f2162c286874505ee0c642bc833f1a36172c2e685cf0ba618342e085f90d2e00941e08cdf1a6a0e3420f851100ae14540b181f50b12157c3a98dcb135227046f28bff019f0af41b240259a3617342e085cb0c1a00942038a771b9627aa012c0cb0632040c4c4875280170494265807502b227e42c5850d0e8a0c642bc8103078a130c65686c510fa21a4221847d096e106424186510916262432e866108c2034406787e504ca184431585890256142402c836f00160dd4012839a995b0c642bc858b0206032c2428d1b0b96173430685c1195a1064014898904c627c2656cd1b0b9a17042e5860d14d2372c4ef474585ee1154246855b0aee0df405c865f0a220f443a2883f109220b443482eb04ba106465647458196121468d85cd0b8203840148744972f2e5c2458d868907120c0818df3172d372e24283190af2040c05e8bbf1b96334215dc2eb0575117622e85889be7106402f8df293f337bc39b858b1bde143439a437d8ab60df24d8c029004e27e44d88d4d125937e620e841914d937de246855b0cbd1a1623486849beb37d42c785910ff537d63f0858b0fbd31ce6fa858b083a294c6398a589beb294452b840718e737c46394df38716361a6f8c4071bc137be083857b1bdb0bc417146378cc202f431b4deb880e29f2493c5010ae91e4e3c98029124d37a62de80e69bcf0ac43344de599be07ec69a4a19928228646f1c0270562039a6f0c6390fca017c347c12d0256117c347408b80ba022a20bc4170fae107452244178832105c3ef4dd1878237441fa4ddf843a088c36e44238782108a213c3c1084d350e02b8a158782350a4fdc9fb1a36285268fc05f1a3e117c1f24d578206355a6eec02b073934d61e0841f1a6935361948d4c9bb700a40464d878b9e1f9431f865d1b0e0f820fac31503e934ae25c8d2a9a47017c69141f5842206bc0fa43e38b9e1f9431f865d07c5355e02e8d56962702f45894d2984661bca235c46b1a51376611c81a68bd7195c2f54dd781a60c140964d25861a34926eac301061a28a21a3c1851b390d061a0834717cd33961a18bf4963f0e2c1fc839a8637034c18d8b1e97e7034c18d8bf302de33926dfc3d307011916322812a843f196c6df821f0f2d374e0818b969a630fe46984dd188de12d269bcd370c251dae3b58409083621923b5c76b08061dba6e7c38b1a1d27de18f89f69a1f017c1de8d0e857f088c49e40fd81ae0afc07e4dcd820e0bc40904dcb84fe09b416b4d0f825a343c6e5408b8426022a6e5c3ff07c1112e20783bd08952ee601181aa974b103c04746458fd6022a22dc4c3077a017c1ff8dbd024e116c32685ca8bcb0ef46da44298196179468982710c890ee621483b890272e9461b8ca104ea2ee23b8c81300561dc2252c631094916ce2d9808c9b93372418c8311142d372651c831f13f9371e235846d05411f2602f83e08f8b1f2418c831f0f89371643f837110d5363e0658d4488cf119c25a4be58aaa2f9268ec15105ee2c3a4fcc9f91a362832213c4271b1d0ece1da8d1d0765370e1f883f5071a11026e0c05d0255001e25c80069a4b0c1418089fe917722ec69288ca9b7f196c10e86dc9b7b0ef402f81271a1e0f8210fc225043e1b726ddc2f91ad136e6453899900be1eba6dbc0c7023903ee23580fa9a4b0c046924db5888612ec3264d8f8a4634d26b0c0d90666136a226c4bb0899356e29282009a4b0bf418188c0995f02bc6c748c3860e230a5f2c4b71a490efe0698d5a86df0dbc1df4663855a198a5dfc0bd090a))) (q (q (ReplayFast.packedGroup 6 0x22743bd8db100520d0c45045e98de616342f48bc58c0236c42aa8127133917a60668b2515ea10e43008db10aaa049c35485e9130d209617d881f105a2bd421c84310856208c3b08825104e0e2c5de83310ffe034c687445192c620bc67386f308a22ef60a3833688a30bec19888a70c0236c42aa8451133d2ede1628b058fde1bea4dec0b9017a11544cd47ef8de6163c37f4673817202f422a899e885310a458245e98b0a18722d6c01b072e00bc33984fa80c3079400f87ef00c216b42f449ad8a86144a1d1c3a3140d06de4d689b90b1e26f2031c04703da0f6c03181b6974f195427d455989da13dc60c87ee875b028c1b781fb075a34d402a4017802e15621bcc01706f12e7e0778038875b07dc1d64b97830213b400f8c308b470e0c2d18386966713b44fd474586c206843a24b3196622f240e68bde966307140e18bd0835b06b459981bb166106b60e481bf179100de01b81ac96f7037c591cb2306a92a06180810315011a3e31d85cb0d1d2cd624985610582352a097c0d30abe0c7c0974ae5871610141f24ac989ae1c6c38f858f00661c4a184c21919e5022e18487eb01150c261848dc082bb0d540ae85e095030ad453dc0bd1ab91e4e06582b90329116622c861d04161e4a512c3170a3615e42c4452987d614a250cc1f10b0e23f2508c17d16f5187e532861f0fde13746764a0d83460e842834a078342141a501c14119a527ee0ba8c1909e927e618680cb1a1d131e2638dd09383072c0e986f2936f0e0c2bb494d915e0dc445a412f82e204ba10fc21f0de6086e10d891f04421e3a10dc21904361f7a4a3c1050da522565e58bdd03862cd20d8c94d0362135c40d41b1929a339c0a388950196054c3cd82610de6250c15a89b7128a0c040d882e90b9a1f942e086130c3a0d544a3822915ea253a4dbcdb10c0225444a589b58aaa0c342284195804e120466d8da8831306540c48c08936331840be8c44935309cc06b493b851230aa49cc93904da0a0c6164939986e09dc65040f781ee03b423d48bb81e6067c04d8038911310ac592486789221f9e0a3825e882f036420b45858716121c06584c30b7a167c3f286391a0234c424e858508c51e4e153836a8ee30aa426c8d12868702f41568164868333941a1834117e1156627285588c4318843c9802d004e1f9a310c77110cd156622483790c421562424c3db0a661d4e5288a7b0b1e29f23a2c1cf15910a2e5f3817b17b109c613887450ea60a241378bb684e321241388c4b04f230b2138c271051630d2424cb9d174209cc5d347538e8a2ec413b8bc48e8b0a34143827519610eb601c8cfd00e103e607c83ad00810cf6008833d005d17d60238cf900c7018c2d685f48d13138c0b54651855e2fba30ec48715c917e625c8413099914262af80d302060bac2bc825d1609136e0a18cd288d7041409f416582ca0dd21d9c36d076611021b6c4930922110219ecda300090a8e08180d3062204ba006c01b001a01dc01740ff89c20ddc1b6861d0bc503ee0cf80f50071035e06b8c35196209ec65440d781ae312c1348cba81af099c1378c408067053417b82c706d600cc12384da80670bdc07d857d1ace00cc0a682c706ce0dac26b869301ae1ccc07f8231065208dc37d87250dca0bac12e82ab194103fe3ac8527187e1c2206bc4d7006603ec34982f70afa359c0a682c706ce0dac2c5873701fe0cf406b8d890ca2142207fc58b06d608c411b86ff0bf21ba207dc03305ee053426b8bd30d2500ce17b814d058e0d9c1b5849501f617fc2c185730ae212cc23580ff0a0a047c01981d104aa0cb4151871c81ff12541638507046e068c693833c81f71c742be82f7029a0b1c1b3836b092a03ec6b382a301aa362419680ff03a2028c6d542a38e6a0b1c1b3836b067a08c411b86fd0bf21b9a07dc57d05ee359c26b8757058e053415180fb01721554062875306fa190c3f28cdd0e4e1d6c17b83670e6a1a2419686d90206333a344c2c7029a337417b836706d60cf43448d890a13074428446938e36162c38f46518e521c3438f86510e6d1a2639387350e161c74328c1af05d6097463c463782b6329a308c2eb04ba056c61645f982b60bac5e8433d81ae0cf2284c4d70dfa1bec2c586fe89b70bdc163814d06d608fc58783670a1a152c66e805509b62d8419e44db80aa3622250c01f03ba05d224dcc1f187a061c603448d973e09e4620448b820a04f214bc55f052d118608281431111117e6e2887288b310646ed43e7882634bc1df413988ee04e2095c12d0256117c23084a109460f9c3498588882f051c26d43e3858a35ea151c2c7177907d62ad85fe81af0b1c06b8561054104a608183010255002e22c812900ea37bc005814d07c6040c06285110de614341618c3b083a105c52e8cdf1a6a15e418c80570a2a04ac2e785d30bf21a5c0fa8589135a15742af848d01ae0a8a161ca590b16295a151c2c305451166005814d0cba1f9422c8d2109151236504858b140d122e39183b781ae15841db44599bde002c0a683e3944a162c2868a228547337c69a81fd054504a60058129080e10741f1858f083a101c2868a7c889b0aa41aa43e3829a143452843b785860a82094c00b029a0edc0948c3b07c6163c0628a7887c7031452741299bde002c0a683b707c6197433087e50c5611340818d210252) (ReplayFast.packedGroup 6 0x25ec68d85cd0b9e17042da82f7053e2c3c4a586a900ba116216fcdf7133e162c4ce40e1867e111c0b180e106460bdc16f4323905e162c41642df81c60d9c19482fb05da36b408180cb13120fdc19185550cbe11a424982df0b16262c20584011322265c2938a5e85bf0b7c4d24323977e25842c5896281c30bdc1d380e3067e111c0b182ed096e0a7c1b58b0f07c6358c36e855501c2206c41088230ec234546ab40e1896e111c065867d01c233a405e89550f3a255c20c84de85db0bb4191836682af055c58743dd89720f9a1c4c2af06e72c8c30e434b98ba064c629433b83122bea170c4fd06f9040662a8b8703ca31aa074c371019d038e17080e309ae038c59283f719ce0d2c2c6810109220cec36e82a715ee051c1c48635136e03a444f889d0ffe2284016889702cb02f40b240e981c6339c08082a7067612441a5858d164a0fdc57b8147071218d44db842b0dba0c3407486a90ec21e9c3d287a308fe032c016858501cd03a636e8ddf01d20dcc4118985130e032c6f084811bd10dce1b9882700be37842d7822286e7032c1b9805f131e26540b280bd12b50e2636e898b114a196c41687ad01960dcc02f8389132d0d2e19f810101c6124419d82a7131a339c59283f715ee051c26b87af114e20bc6ef834b01960dcc6dc83899b22144a170c0e3040f0984379410181c62bd4071842f0a25038e37d87ef054e0b1c15e86fb05c2038c44c8953103e25cc242810119a216f43f28d1b1ad62592080c0b9017a11544b640e381c60b1c35940e38df60b8415380e3114e258c33985c91ad62602071c6fb05c2081c163833b054e162c071810084cb0c7c2af80cd0af2097421440e38abe0b1c19f82a701c6099405c845502c616ec3764265863e157c0668485097a17246688d5d0b7a17042cf8499093a128c3f282650cc2118c0968589099a0e2402b83dd0a2a0fdc1f987a712f2265c1928af081c703342428897114a1dec2ff848b15e2038c44d82fb0be616f22ffc0b9017a115445041018abe033424286dd0bfe16f407186eb01720cfc36e845502c60bdc08e85bb02022fcc44b46eb8172115467445ff819a1f94302879b1bce35ac4a2420786761b7437580cd12d216f42e087e50c0a19842fc82070bfe162c6f3894f0a1a25222ffc951077e229a103c6eb019a0cec36e89690b7a170433085f9054e1f94302879b0f42081c4b188a703ea17fc4cf85551625081e192833b0dba25a42e086610bf216f42cf80cd054e162c2af87a9063e081a3d4c89f0a1a2292103c2650fca121425e8df11a0204b424c849d0946015c6c684630b120fdc1c4851507e6081c11f89968f431f944c0889b12ee162c18f8df112fe04b46a189788f37348445388970abe25aa375c2bd058e0cec36e82a7105e1ea43ff881d0b16157c18f831b105a206c24589591041122e19f81f502c62092170c6fb058e122c37f86b306761b7417086eb019a25a42e889428dd70af437742e1857a1bbc242858b06761b742af80cd1286182c30480090dd61a443cd879d0f5a0b846bc87a10172289468c87a7004619f424984ff19fd250e2af82a70cd2250c170894512d70c4c66b46eb8676162c37e824f090a0af436e80090dd61bb41708d7902de364c05c8c0518a2064468c4969890a03346f1448b92d21bfc196833b0b16122c5868d5f047e1eb2245c2c70d660cb436e8027028a122c6af8d7911762baa4b4c2bd0dfe0b8437883130ddd0b862bd832702120bb41704967819a379c5a58d5492bb35ac4be495984ba256218dc31b16960efa412c2ed104925666b68294904b08fc6d947a9903e034c3ff468788261ea22ddc2f71675114669b83548863123c451433b85820cea1a5c82f01961bcc4c681250c6a134426983f708561ebc2188db906960dca19dcbb709ae0cea1a1c2fd0b750cee16286f3176e124419d82a70fce11443438343112e1ffc45080cd090202f4328840d0b7a229c44d86050abe33621a1c2a706760b143798bb708a20d0c206882f12c6267c4c0879f89022a021a1c4910fce134c3438b250b1a10342af80d30f3e17a44bd87a112fe208457a863512ea25dc01483428bd3157c06983050bd11e7e40e89610f3a25544ae8af50856346c240895702e2256a343c953103e25b444c84811502259430089b512e51146379845112e615dc2c6872715ea3432228c4910fce097c22886870b1a258c45383051b6211544c0811505d216ea343c961105a22944d28db1019a0c342af897f0bd30ba42bc85b384ba2c2a228c49115ea18d44db44318f5e26344c98dcf133110a6081842886e700a42d9861c86770b14160837303aa0cd419d857b021237b21b9c2fb02f20a9c16282c105921bcc5db84cb19ce2c940d883f708a2163441285e912a625840668af5087210c421589570f3a25644ad8487071600a430e83bd0b7a170c30286390c5a0a5c34383e1163e0e74277801f06e627ea2f4c6f30b1a339c59285e912e22bd421c84310856259c3cf896912d60e2c4fc8147113117a66738bbd0de6163459282fb066217a42188bc48bd31bcc2c68b250bd2260c5f78bc5978a22925f7cb2515ea10e421589850f4e36c401483431329260e4c8842b131d17a606686f30b1a2c941fb85e91322227c57a843913061e9430e8de10b7917a6379858d164a17a44528af50872)) (q (ReplayFast.packedGroup 6 0x2a820b5c1c90026147c55b8ac50ad62b042228581157203240e68a8b14de2af42d6816b033e350412d416b957a2b04271846f08ca2a141da8199072e169c0b589dd139e177c2c88ba68b4f169c55c45ad80ea02a404a80a3157e2a445428537033216b2290c0f51541072655980c903922a2c29085ba8b7b09dc55a45bb9572071c06445a784de2ad21d7c0b1154100fe2378465007e00e405283ae8b3f0e441cb8399157a36fc55f4585803601f40174521822e2a8228fc5210a3d15760508aa087030f441c0455380ee020c5488aa10a122aca009c01500262a6c5458113154114861348ab48a3f0a9c238847305422ad455682910e1d119e23284668a3313bc6ba85eb0a39145623f8afc8a1304dc0fb809d00dd09fe13f841508221fa213fc7e3083a298206bc27f1272035a13fc9a904fd0cae28581e71b3a1fd40da41bf8656142460f81bf182114260e481c318d106b60d6889489e7073c12b40ff83da17d2008c01101fd13961888508831f00640c744df89721a1a26ec2a90bd1126e13b855281f702ac07d4379812201ba07cc1a501f10d2e27283788427084c10886f286471214668419b861a27da0c7c4e90c4a00120c1c18f0646126c0c1818b184d063e0cd834b031e065c62b419b980e300c0cd8c0a864705ec0c0832289b7362c3b98881082a21ba266c4cd17b6076c5ea44cd83be075c5f040898cca16dc04444bd89e633c225bc31101a626220cac0cb0329129e6da868e8947321c63a81c7183512766418c71038e305a24cc103019636f21f2c05f0af210241f24025890e0092246c1031b1d116622c8c1d04da09dc2464171828617640b88cd28897112c6118c15037e2d0a13fc0d704fe24ec49c427f81ae09fc49c448f94222e0222ecc2b191206ec63b445b8196116a1f2c5d30d2e173c31f8517063211741f2448b892218d2097c2c1025d118e12e82fd1945041e083833688b3307457f826b04ea310222bc4ab094e11ea225c44b0392070c636444b96ba06ec5a944478a3e13742904433860228ea16fc0cb05bd10c632b85f687c714546e1414b8296098419683578e1a162c384414b865a052c385432b96b22cfc0dd8b4e82970cac0a58357065a1f9c6a3846d00e6334a1f0c38b06e20ef458f8cfb07c10cae0a2832d08620f8c195870c87c70c9c1968704865700cc19686b5065a0d5c350832d06560bdc1f18703090a0cb42af80cd086625a44768d79055a17ba219c32d05f616f42e086050cc20ac42fc850d134d10c6196870886af0bdc218814906ae0dac162843286af10c4124824506ad10ce230835688630cac196870288532bcc0c28c0886af0c9c19680c90dbe1c141ab86110e010d5e1ab86370e01100617b8db687930ccc20b432f80520592191c17d1921088e2b082c104450bb616085748563033412e85a6855701a426d42238922249a0d8c0d5140505c6033833481c333dc1bb40c98192219c070412f81b2158467540e38aaa0f22064c6cb01c2124406480e30c6a1bda096c05f025d038e37f80c901c6163409640e385da1bfc26080e10922038c4168991019610bc6c884d11316265c1fb8433090e0e2c3d6802900be344433a84f10aea15740b88631093a3512064c0c9036204b437f80e10b1a2bdc3d641b181920c8c34f40c981c203241e281b115ea26da0d8c6ff05561bcc2c686fc8193032437f80e109222c946cb86f30b1a088c0d8802901c22c9437f84911b2e1bcc2c681b1056226744b08165856a0592158c0e1164a10ac37c41b181c206c415842238dfe03842488d970de60c3459283f713f20e9c6f084570b7a1bd437f80e10922365c379858d15ea26744b08207856a02f466841b195ea10ac4c240c98dfe03840648af5040e03842c684d71059032607080c909ae208a064c0c90dfe03842488b2509ae365c41386f30856163441640c9881e112c32085d30b6e0324096c2ab0de5032602f86ff01c2124426580e30b1a0c346eb8223025204b409586dd0192146c0d884010ac20cbc2ba850112fd100607084d7103d0f9e243866a874f0e2c4fc432395be038218dc05f080a0e2c0658d170c390bb626b80e085bf121c0148d10856303844c58ce1132d0aae13080e181c21bec01987ee83eb0eac220416f82a20daa0b1c2ad04c90386582833f02de058c0fa833f02de058c070814508aa02e437d86ff0de21bb435986cb062635ba0b7c2f701c2038c0b782ab06460b7c2c58961055a35ac15842df9ad6258c15680e305630ac46d642ab82de038c1b380e1134620ac4af89a1055a0aac0d8832512fa0ac612e8bea855720ac4de82ad019a157c17d851905560a5412e895c855720ac17d860b0c12002434885890af225f40fa83271a763344451416f81c60d9c1b580e1161e092c11f8d630dba156c0b789a31056257c3d581b113360334158802705be19a20b7c5550dba0bb4417881b103a1d842af816f05560c6c3ff83271042097462c42ed8dba0bb44a58ce9096e1a0a170c2e10c0d0bb636e816f05622f5a16fc5d10cc5038607086ee853f2fac5738bf081c30b7c07080e3091e229c3ff858b114a37dc1d38d1d112e228444e877b0bfe0a7c20c8be485bf0384218896e81c3038437d429f8ac22c8415040e18dde038414f8df7133d0a7e07082df067e038c6fb83a702c620a44c382ed0196) (ReplayFast.packedGroup 6 0x992009c321002623ba0b6c9050b1605ae673890082cf183c3244089811230ea09fc2a908c503862988be681a31fb4533805f11b9030e0e181c5154d0116022817f03860caa060c2b308a102de24983b0815b0edc392409f89da138c4fd4015802a2bea04cc049038634a44e04073850230ba026c07715f5005600a8c62807f07940f68c648063074c017c1cb01910066584818d193100560cc8c08802723f418f8886801b2a8c222851f156e0034009816b1535004e55080131522005400c8ac109c6003428f8ab701ea00bc0cf80ab06c601041c88aad030213b400f84e70baa177c532865502ea13dc0ea852d04b100be0098a91002a00645608ab30326139c2ea8a65155a006e27684a08027006c562801500322b0400680130a3e2adc0178031154203d401f8ab30326139c2ef865500760e445568539008500fe28f8ab7001a03d4009802f00322b040dc8465033e0d8c020803f07222a2c02681fb15862ab40c0852f17690136039867704b100c628f8ab7001a0054070801915822acc0c9803109cd00be04d80910b02074a00dc02f002606e400a80191582138c146816d0bba188c006801b00622af41a58393157e02b45504031809a2ab200dc02f00360032017c0130372005400c8ac109c60a340b6800d0a3e2adc0178abd155a01340cf8030809b0064560800d0bbe19542228ab3070a0e441d280430a762afa018c00d0a3e00c455b404389c6060427684f6805f004c0dc801500322b04271828d02da176c2dc8449018202dc55a4019801a004c0dc851f156e11140d283a9157a0064274802f00862a6c2b58ac508920a340b685dd0c46166c1a58391008203740614043801a111428f816b156d00c62908038805f0034017844507522af4550851f156e004c00681c915362a2c03a8019037202b40558099157e074c54883c70b02010c562804d0b2a0dea017c55d0019006e0558aa0801b00c455f8a85001a2a4403f801b001e00bc1c880d11b4a139a017c01300622afc542800d152201fc00d81b9005e2af41ca8257067900be2228384801b00bc55984f3150a00340178ab3155a05fc04f800f09ce175453284ab0a3e2adc0d0854b04b1027e0178ab30a3e169c55b4031805e2acc28f8ab7001a0684542800f0a9e00c404f8aad02fe139c2ea8a650956169c12c4031805e2acc28f8ab70b4e2a14548801b001a00bc559854f0a3e2adc0d08167001e004c0dc81cd04b2034455084e70bba16841298abd00620e440ef4031801e12b4254846f08e600c40c780dd078a056421e813f03f20fd2129c54f0745073601783af1565034612b8a84801b2a14560800d07320e0455f400d95822a14007819909ce177c32a84e301a22afc006849b158503460e68a85005e2acc00980850689003656081cd00ea2a14007819909ce17742d0802f1566059c222846f08ca151c0688a91001a2a2c1e98441070e0ed2068c02f1566151c56081cd00ea059c237846507d635c4068843e839b2a14007819909ce17742d085a5005e2acc0b380130372073455f84eb15860d1c2a38a850722094c5458529078a01340218a91013e0b3a294c391075e1102275ca85001e138c0cc84e70bba16842ef8655039a2afc1c0849b89d614bc27b41cd87320d1a017ca85039a2afc043800f0322139c2ee85a1088a2ab400e802f07220e541c28abc839b2a14007819109ce176c34081cd0702126c56041cd950a003c0c884e70bba16840e68a8b01060d1e017801d155907365428191001e139c2ee85a10b0a2a440b38097039a2b041e983470a8a35c21a3ca85068e2b0a1e9c01303720f4a0e6c191001e139c2ee85a10bbe19542ea8a6509c62ab400e84ed06ee00bc10a84f682cf2a140b381cd0a522b041c08a8502ce14a456084e31566003c0c884e70bbe195429c84f709da2ab21e9c3c507a6063c55e45299566003c0c884e70bb61a0424dc51f156e15ac55a849b15890d1e007819109ce175453281cf1559077e2a48506839f077c1a341cd88ca13420b3ca850026147c55b8167039e07340bc81a1045e2b0455684ed001e139c2ef86550bba168427181670026119426884f50a5e2b0c0e88a8b070200342948a90870311141c8839707022af20e7c46506c6097a0e6ca85039a073a273c0130372147c55b816909ce138c562856b158112ae0ea81fb1586367455641cf84b2004c12b84ab039e0d160e88a8a839f154c03b8abb152207ec561858712420d140e78ab889571e3c3cb858d0f31095e0bf8aac839b11940e64253888a167a0e4c44502d703cc06340e181f62a82009c16b0aaa072423884650026152c2b7401389562ae412b816b0aaa072428f8ab708e211942b781a10e8a094c07083af1586095c0e48013095211bc55f83ed0a661d4c1ed8a9109e7027455040e1935a281c33385248027072423284d104be02c42558ab904ae05ac28f8ab70026059c3a284f304b62b040ea8179033e16f40704011872e0042255c16b0aaa12ac2e2425782d615540e4851f156e12ac1b08582839b097c05884d082cf11940b340e1950a2ab4070868882d7147c55b8ac50b022ae400981c9088a11942b58ac109c603240e68a8b14de2af42d6816b19ce13441b1854d07aa096c12b89ad02f2067c0ea8ac3150a2ab4275852f003a27ea0b5c1c90a3e2adc0b585a786c6)))) (q (q (q (ReplayFast.packedGroup 6 0x28c12a825b075a0d6c104400189c613b4021866d0cde29942eb8175000205a20fac54903e9126e2a783ab093512760528ab0893702bc22044998902081a01ac0350a0606aa15fca4914aa0dc45214225844a0afc52d8227123908963fb82250fb906d628585ab0b5216643f98ca5036a05e40dc825a891b292420a87dc87470e8c51c82fd142d1226132880300561ff2241c02d0ef10996013826488e72384473837111b91126181877e885b0ef42164445918a2382219c449088a10cc52e446391b21e140148804886f10dc52683011459112646a88eb06062322222c30d0632288a21bc30d06322872216c4c30c9a172c31d8d2288232d8c61b81c318f910166248b6d0386321a201c029004e245a1ffcbfd03ce2f7a1fccb0900ee2e1a1f8c02900562062188c3110b650f8e2408a7a87c30ffc24c4061808e01821eec4e3172d0f4e180879285bf101416f43cb80be19121e3c857060220221dfc3db03e614621dacd0d0aed0ec61828770875f0c041d4cd01056a13621acc58d0d850cc62c6873485cb161c1ac42bf84520afa084c10906620b921a5c47f07f20f82159c2b306950e8e183830313f90e762a4856e872f16342c889ba86ef0c1c226436182b62e6a1aec94d11610d6615383548697085c1aa42939942316c1498cb2844b08a411287948293100c0a4408d80521014046432b8c9e186218ec17b18890b8e2e3862e8587015c1f142978abe0ac213cc2b70d1908b66e1843c840b12bc2c141dd87ca12320e3c41b090e00a402f82df0a5e106c1c58ae50c7a190431585b7073a14e404641c18382163c16141c1890629620aac14709a90526243802d097904f60aa8d3c80d3050c03441398396074c37640a78396074c36e4069814e148c0a48069027211dc06c831d095e12c409e82e3001e0cd20dec30705522eec61c8275194505260a1814882af1ba42c786e48293029c29182f700d204e423b80d9063a12c409e82f1066904e60348cd2814f01a421683f10cb212c409c400f801e0bdc163815680c70d640bd817f06b900be24e802f0382018a017c1491889006e54c8aa504f22aaa007c50f001d004e5ab8c66801f0bdc009800f02a2093c5e54013801e004c127802f01922d3419f852d00ea029c0de809116ea0d840c381dd003506f6053824f002600bc0648b4d001e0cfc296807515de06f40e381dd16ea024c5e441c7833a071a0dec24f0192003c1b040a7849e004c01780c9169a003c19f852d00ea06f40538af306c206740eb81c7845a0dda053c24f169a0cfc296807501220d2c5bc83611b32006e116801a801f093c009802f01922d3428680a7038e06ec0078391070632041c98397093a0294581400f802600bc06480a70376071c1278b4d0a5a0d640c984e300ea010c3368a6500362e0c0488b03001e0eba053c013049e0cac017820501922d3427180490a1a14b403a83a307520d7400783b107ee10e421b842d014e0e0c1b58369054e0bec1da8397075e0a5a1dacc95038231ba14bc929124a20344918909077a12e406683cb0c66181414b892c8763093c009802f01920ea41ae800f169a0e8c271850d0a5a01d41d883af06b10ec61c88399072e0e0c64f43af803a13b46b943a9849e2d341d1850d0a5a0284052809106b22f7427181c1170e018c2ac839107260e0c64a43a3849e06041ac435d96120704580420580260b141024347868e09d46be434b96f230840ec8c12868f2eb40dd8baa85a307040e382871751081612781a8805f093c01741e1990e07845c14013849e00bc0098d1c829312740de8c2480270b140094063990606ec64b4013849e032429f832b00c60e1c0a4809301420d7410282d1068e31546498b0902fe004a168cc2118122bcc1688c4280c7152429f80c90656093c03a834b0746052404980a106ba08141b08063037a305457782d1830a004a031cc0d18460b4403143a38a7e03241a5824f07450d2e12781c1038e2f7404980a106ba08141a543a3979606f45e4438797a22f7c0dd8be6870b372445f88c7062623a21c0c4bb0a290dee1bd8c3718fa06ec646437b86f631a40e38c1086f707040de8c1e86c3300460181bd18110d661ac8c4f037631521acc1c703823132031cb77181a30a46128c03003e142c031434b838e070463a8b01189a31b40bf8a18868f06ec63f84a3189e2c0c0c28a18865705441954345897e1792195c2f7049e0af41b5432183ba313a18fc00d15aa07b454b431d885a0fba18bc5350b110c3e29f8526859f15e408183191a0a346a14fc413126501ce14f807317650a7e134826b17450996014888c83931e5c3cc858b0f2905b62c5879882d707241ac816d048e090c12b816a84b3122426b80c684af0a7c12b8bed04f62f3212bc26904ce2f420b5c16b1206162c482425384a61e5c208879084a710742098930839b32cc6218269195507260b682f306cd05b66738231048e090c0b6819991f6063e47c858b11f905b61ad836105b605b412182bd031e0c5c187890c831f241c18e891482db0af40b68361020a074408f416d82da091c12182611122223c2c5889282db0a9c1188245048e090c16382611ad6063c0b68199121623e440a8795127e24441df855f0b9a182415841998b1620643cc88fd121a12141ee85111265063e3938817120624f44a08913090a) (ReplayFast.packedGroup 6 0x2fe209ac511026a03bc19d858d082a29ca077c59101dd005e0588047003e03ec12d81d1008e005c00a818b015322ec05440fb813a026c284401783ee011c12d81d10a2203ec00b843d0aba0db41f4806d01db15ac2b385830966115c08f80ed02b1005e65f843b19920794622858711762be42b58a4d178611546618ccb051a29641b8801681f703ec0bb841d091905de52d80ef88261512058c01f03ee0754296854b0a9a08d412080c9016214340778d9f0262331c5aa8c61188a138c59983ad003a2c5a098c50d0dca163c14f40ef923a1e3c48c8921082632fc2c38cc8816308d4120854b002a062c45d83ad015102be090810502b102a60f4807b81ea05640988120803f00fc00f807b013f06dc1cb854880f7139c2a580150a1e14a4128401f8412027c023801f16fa2de4274817d03022b8c5c48b910ace28345498a950ada11ec07782990595011e28f80470b22163449f4047927a163c4a0401f803e14c400f82330192027c1dc8047014602bc1ee88490809011e11980c9031213cc023853307ba02a405880658ad6192a023c4f3046603243a983db0a760f7200fc20900ca027c12d81d10372007c09a8177141a06d4023807b031a14cc5b641b5941a07620c6c03f00f607cc5b68b5109de0f6c2858cf9086214720bbc25b026a07440c4808504b6144411684af0ad6160a09ac0990b2203e62c687f8813337d43fb401f8412007c00a852900cb062c00a81e901ea056419982ca803f027c04c807504b6074400f84f318ca31245b68a0d02fa01ec0238cb917fa03d41cc401f813e026403a825b026a14cc00f8a0d03b2011e03a81e5159e2b3407c8567173e11ea00fc1d1009a007c0bf80771681007e0e8804d09de007c0428189037201d4104803f16060e4c02381b50be216640bb828f031a0f640328125066e15ac300418d80ea103a09ac1d100ea08240c68a0d026a076624d83ab079a156209ac07507e6076452881e5159e2b3402f80f90ace235423d813517f1063603a803f010a0134211818d168101360268b46884706e4277817f16060e4c28585f70cae14741ec840f8a2210f204cc09f01f6103c2798c49190e028c04c8b6c881f027c07d8233077203240ec83dd195e14ea1eec43b01462d520ecc53303b10ee61dc850681f737d43ee409f807e14b42a5854d0482027c5be8b9316f22e3c5c884ef09c6060407d8d9f0dca163c20384471b4e13d207dc91d08461e3a04fc2410a9a152c296803f01f616546cf809f18ca33346248cc907ba1064207850d125d027e296803f013e14b41ed84fb126a285458e892f081e24a227dc3db0b1e106422386790ce2166427d8d7518c51656296803f123a1e3c211809f98c23114663801f013d108e20984071232108c48d432186422ba207dc54b0316005407d81e887330eac68441d987b62942040c08103b22c220bac17515d10216042839886432dcc03f8bf880f301e4190456981420daa0ecc1d9192d07860f08be68ac7187c2ea4175966e01dc5b94085810a2da403b8b8e810b021403f8b28820305d408041858ac615a40c241878ace15b45cf81859a0600f200cc019030e061458c458582fa05ec64643f983220fe4610455d8312126c0c5455987ea10fa2a9cbd117b205f45f84549935e162c4d5454594ea292c2c78a708a7702c42844531802a14a605581e88a43062c1b181e883c7078c0cc451f923e24742c589208367124c0d9852a81070db404183b28a3300fc38544a1894226ca0f2c9b1196905ae121816b03ca23ea28ac18906c6142221dc43b162d14265ec8ae902fe2f4227bc35b06be13da281c35b06be062c0b544f7831205aa19dc7570e82163c3ad427f883609fa0c4c1890676316a0c4c4f702fe062461b44f795e605f458844f398ca31240bf8b1a89d703cc08e41ef8dc61b9c2c686e883cb0d7c0f5419783de07920c5c197031632dc0be8c4689d32de40bf8b7c887731140bf8c6087332c5c56d807b15c50e4e21d8b1a83cb0e6458a41e383c607920f7c393072a2c620f4cbd117b206045fd41e383d22df40f18b8283d307bc0f48c4e84d70a04616826b17410a061348281176107965c58c5f03ca31fa0c5c18b032d139e47888fd0b1e23e225ec70d0e12163c383418b8316060461b4471807e0ffe0f5850903e1063603b8af2802b00541ff8181031a2bca21dcb0319f22b8a1ffcc47163205fc63141f187fe2f620f5c1f103d631940f18c8683e331fc66081e718bd065e6318c09032e316a0f5c1f103d6313a0f9cb4700f62df20f6cc6115f601fc5be403f807e319462781ed16f900fe0f9803f03ce2e4a0f9cc8703e62e0a1fec43b07fa325a233c14d058e0daa1fcc17f16110c861fc8b5a8523323462a82911915076603f8b86832702940d5415182a205ec0c38c4682a330240c98c6280032f445fd800117b102ce0a880b283af119c238857482eb05d45c181d716f905d60ec8320810305d458b808115c507860f08b72895b15d42b0872683b7052c09b81da8623054c5cc40eb81a60c42041cce30add01f65cf803901d60daa03cc07d15b601e4571407d80fa020c59444ab80da05620cec19d030a318a214c13702b1078603e8ae883b707840ed81d917250646214819102f62bea251c0a117cd12863d88413137105d6043807d171d05a608584b48087)) (q (ReplayFast.packedGroup 6 0xc0d380fb06f1007600f800b006214441ea80c9005e0cec299853d19350006005820103aa007c09a800302f204dc0dc8037059210a400e81a500760e440708000803b0b24214817903561414220838315d22f645e88bf717f22f9c1ca801d010e0cf201bc01f0006002c09a81370402069c0d4850500760cec1db8dbb066e01b456483fd0a6a30ca00fc00b1a8200c2005c003001609341248239006d002e00f800b007e0ffc1ab870a807f00fc1ab8518806f11c404f401f803e07dc001822f019208dc0058061080a00340a8858700ce2d5401b83cd0e860d24055804500ea056466e8def073501d6097834d0746164419d4045834606845b18b1118b630dc0228c7c806f10f4220806d0a0a02ac0ac82c9006d019e299809914ba2a0c0778419080e29b469a875280c3000c117806107aa0152030c01f0016000c11b822f00c2019c0ac82c9022601c402a83cf14be01fc0d18d2c80cf08bc11b851300ea0f3c26481130676019c138809b0afa2b340b4409b8a6e14cc666407583420cec0898067186614cc2f64061803e002c001823703ee08bc030807480ff1a141f6807080eb10345fa8bfd17f214cc21940618a260f5c2bb806080cb00446634061820a33f46db401f800608bc064801f001a082411b800b00c2019428983cd07a215dc03f809b00ea056204dc4c9026612d42be85710592031c090400d801a030c547407f879a0684282843f07ea11a423b84750ae60a842be84c70266041a032c00b000608dc11780c9003e10145aa853306750186001822f019202ac00fc003045e002c0a68003046e082400f806102b2044c0858065034601d666e8def066d019624a80fd00c732f419b40618006002c1178237003e018c1048133099204940bc811300ca067c030406786761c7c2c6871280cb15c42be8513079e075c67a4063841204cc2648125046e08bc0bc81a302260186030851319ea0cec2be82710d2501865578a87152600345688acd09de01fc030401f800605e45fe8bd917be026c5fc401786422cec6fa87be8017002c001823b04960ffc25e400b800608ec125803f0979000e00f800b006201940b5800300c60662001c16b00ca01d40058031003e005c19f81d504060804033809701260244194832506d60a9c163817b17ce08ac2fe859902fa000c63081cf199105f629e893d1122250439389131206205c242816282f700bc5f3853d11222504393891309ca240a0b5c065001e005a032c00b003e01940b58199013a072410a86e682d7019400580310092007c00b82030402015c1948325065a07240b5851103920bec373816d127e242c497888f1222157c20a8d210af2040c2e986450d2e0c5a0b6c58b0dd105ae01880c900aa00c41ea802f02d624f41108533193505ae20e8419126e34d449540658a1e0192051c4670071019600580430061002e00f80170016093c11e84710331002e00b8157002e007c03280a3001609540b584f703d6063a005c01704620324202801f00ca02ac1af81510b0e24fc3cc833f0a26002c6c4889282a3310c63f81c316c9028e03281d1014605361ea85128147007c03281d104aa005c05380a306c62fe2051c017003e0194051835f014e32fc66485870dd1029e053893d0f2a102420a841b126a24bc6f28928814f029c20e816c814f094c3cb89370832379449540a386ce2f645ef8bf917fa07dc04dc50b0a660efc5b94065802e091c064823f0a9a007c23888f90f1601945aa84130832101c47a88f31a6a23da032c2470087143402a401f808600c403d8151008601ec04a8557003e029c0c38aaf02f62a9a00fc017008600c403d809500ca007c1b5836502fa029c0ed853506f204043d88219019214440fa84a10135019624e814c8087010c00b8245019201941b18509014602ae5988b3680cb062405585528087005c2908043002e06041b180648303005c00f8515067e154c1af81eb030205f42c3819103ca14cc0c68a8283230eac0ef417d98ca31240be8cb8831b161c3fd85930d32194c22383d9080e35fc0f241819966317c0be8c428087007c021801682ef00cc0204157806600e2021c1d104aa145402183ad04120d7c2a9415181420a2c5e8401f803e005a0a6c20304020cb41b7803900e20e845ff84b1029a13ac1b5401f8a1a143c007801f026f0154018401f8a96148200bc01f008e005c018801f026a01ec048811e826b0404101809e823f025403d849d0163026c0538225043e14f46fa84130a221512053c09500f6155c5638c551842061c2c240638202024c0f8401f802e018c00f80a70162143428780c909ce040404b8551005e055c27f891d1232102c48b40fb826e1332058c50f0192139c04e8213041e1e3a00fc01700c6007c08084bc813b315463581e71935018e00b820300c6029c04e806b012e143428780c9005e02a60ab83fa813b005c0318d41014d026e64b831d18c102560a88c551b32326203dc3f903223152031c0170406007e286850f0192072c00f809100a9007e1fc80631811005e00f801700f60ffc04f407b803e005c03d850f04a2025404e84e703d62d8408f8105067101ee2a58017003e005404d850f04a1005e00b80b1008e007c07d804704b60744288813500f610f42ae836d07d201b407680a9002903b6076855c80f710ec0f288bb00f6) (ReplayFast.packedGroup 6 0x226248825f022a10bc042408780c20f7a042c8dd05e2115451489e10f3e29aa041c56101030c6c2df82de80ff277c46d8a2700fb040c1d7407781960c141c4404d80ea10bc592849109160fdc210825f022a013452289d511aa294418d82df054e0ab427884ac809b0bc42198077009a23aa03bc2e705f21154064821d00fa01fc03b8a2f13d61e7c53b407780be01ac03b407f93be29a43cf8a2680fb236c47288b7005202f415a8b7a809b29b44fa804d14f901ee08183a880f30e6c02140778b5e023203ac1550fce041423284c5079a191a035c41f0b0e3782033c4870ade15cc27882a719e22fa406f4065855e033417e837280c3125c227405789022a22028c1030761013615a831a809316344e5404788fe040c0964043803a2aa4504403d8fc2000e0018780803b066c00e4037909a0c64400401d918622f200bc30d089100561868444802320fc45b8d1b139500363c487d50f861e7c354400b897603a2002c1af1601000e18c87ca8003000400580308003000c000805100a6144a000c0030002149c0088005058a002c0d480110016001400e82c5034d00160058031000a000c00580110002012400685111ae2005401b80231ae207f402b803d0a0a069457c8577067609fc1a78cc3057e02240e040158002000c002800d0a2235c401e800b002206ac0d3850505921494036815917f209fc19d400d800a0004001800b0022032400682c9070e12ac2924005801600c4001803d001600440bc8015002e06e42888047034a010c2208391074a001419d853918aa2e1c64a8c6b09da187c27084f8800b318c5c88c850ac60012021c0030022002c01e8015002e14440218047835605cc0404017800605340018011001600f400b80150087069401bc04d0675005e0a68080802b002c00881a90a0a00340ff81a7007606c41db8dbb066d0036008800b000606a428983d5034e000c064803d00160044282802f067600ec110841b083a0edc1488a0a8017000c00080150006000429380110006000411b8239045e07e401e80c9002e00dc021819f059202140ba800d02b21324005846b020a11b423c856f010615f433d4043819207e40a8841106920cec3a1858b0e7d00de00b8003002208dc11780c9047200f400081f90342068c2f38151010a0f442bb829d05b60cec01b81b107360e142c58742806f031c00540178006004411b822f047200f400081f9006e010c0cf82c9029a26b41eb83cf0aee14941f7847708d6031c0ac8016808708bc34289ad079e0f541f78524806f06840d18d510bce14941e783d507de11a423a846f0ae615f40b483208023010c01b80110006000402380950062019404b806080cb360c030c04d0dcd011e1878a6303fa14941c6836506d200c403583eb058e15ac01c80b702260f5c2d14043806e00440018001008e02541878525006201ac08f403780220194018800300c2011c021803700220294050804d06d60da416382bd0946040447d814b064a05f45fc4065800601840238037002202cc0328051006d01960018061008e00dc0088513016a0f54059404d809a14f429b8c9880c3010c0088094809b325c29c8cc6808700dc008800300020c3c53185250cce144c01fc05103a500de01f8011012a004400181c9006e00fc051807903c202041ea83b314de044c22a403f806e004400180011aa2298c292838d19be00fc03d80030dce05b4372403f83ea0fbc25484af0b0601f40c240378022000c02380950002000c2928a6319be011c008807b03ea02c2008c0010006004400ac1fb0a4d00460018001002a004411e85268023000c01b80150a420044281823103c500460008037002a000c29081c90086032412a81d5014e2d5400889ad009a05da008c9ad078a0f44030803f00ca01dc5be80111719019658181c315e501865a38b6b15b600445b34043800600dc00a85210392074412a80a702ae010a026cde50a49010e00081d104aa07544d683c507ae0f546618b1700ca07b200ac037000600542988046802b011c12d81d1031600540f480f501e2002a01bc00300020c3c6a88a6303f614946f2838d135a07441188233007a011c021856b006e126c10283ee806f159c1c68493006e021402680ed0a12018403b8a871a0e03dc06c82ca80c32d040bf8ada8087000418789ad0466000c118803d0aba079419d8415083a1d2a01fcb1900ee2e42001c50f0005001662380051989007e0898368800700042a180c90396000c00780428007143c01f80010a860184000801f0192150c29f80030a822d3401781ab0a1a06cc1c18197122e24b42c78928803f143c000803f0a86007c030c0310122350200fc0c90002150c29f80030a4600fc2a08031005e06ac28683fb0262007c6d04045820a041a01fc0010a7e150c01f81ab0a1e03242a180310a1a01540508386807f000429f8543012a143c064850d0a8200bc08084e70a4602a201ec0991bea03e43ee403789d22b8a00cc50109fe00f2001c01900063152005c0af0245000e00c819d15f50006001800b0062000401f8045006e04d2022c2c50ad2069a01fc5010326154201bc093006201441c380c8803f024c1c340018002002c00182c5034e06a400ec50508ce00ea000c01f0016000c09a801d0002027c0f5809d006e0b2421484cc806f002c04e81eb0062))) (q (q (ReplayFast.packedGroup 6 0xb9c67384d709221f9c178811508aa0be4064821d003a012c08b8b25006e002c00b401d93e621fc473807d146d005e26b8037002e00ac44240178ac2032410e804b09221f9c01b801704b62cd4160837f010a15d40148371195e2b7200bc04b165600ac05e89f48017158459283f709222bd4215822306fe01941f8804115ba117c2398371010229e2001cce7022a115417c82f109221f9c26b801505ce002c35480170ed21e043db87cb0006120468d82cf020602f42e583e309fa09b46a7401788aa1aa401b82e7002e1634024401788aa1aa40648b2515ea10ac00e833706fe005c3b1875d0ece13743b24017802e12ec2218481009a02f40168371178d0136260877d0f7a1ee43da87b31152040c1de838b0af2157c2524049809a1dd200ec0170976110c2608b2515ea10ac111801d00921dbc3ae87670ebe0ef4081857906560aca024c02d02ca0184241402d8f061e7c3e6401d8ec61df43de87b90f1a032c1b882b9005a01d2005c2f90192339c08b811505e212443f384d7002a00dc005802b0039011e01b802b8a5a144a00ec04b08aa2c94024801d066e2cb402b8af5085600ac023885f11a629045108a05090e058a023c0bd1002213442c885d008e210a02bc9d514ae02f4430404980961154592801106fe012452289d514ae21841b880bd165d01261fb842b04460104015804910be234c520806b149d012622184bb007a2004426808910b900f605e840315ad00ae41988ad139e01ac4e94011964a0fdc57a8b350436015a005c2f9019200540258ce7022a115408b82f109221f9c26b8b2505ce0874005839b066e2cb42c6801100561c9c024844d0c2e01642da803d00fd016640384dd10a901264ef88b700ee20fa015c04b043a15345ae401187ee2bd42128727011a004422680bd0c26201c6f08876802322dc00889cb13d6040c2e585790689002e01b82e70b1a032410e804b08aa2c94024800b00560164219887d00f6239202cc56107ee124411180410c42023c56c85b50a9e151c30b857505ca2b82015c83b116a27c44ed842b074e27a2005c37f043a012c1fb800b005610cc02f880710aa1b14434810306e2020c045864516be2cbc5b783091062016402d80bf017607e42cb8b49010e2dc202fc32f00fd00ae2b083f7092210ac11180410122017c23f837116be2b742a7802b0ade038c408405f898221944278803077a017c18185790206129a048c0bd065e2b5c01382650f3e243a005c00b13be20fc00887eb0079002e21582230122202c41c800b1069024625d8481012215e404983d30206116c47f4093891222cc1ae80cf115d02464e388ab074e2712024c0c9043a012c22a8b2507ee2bd42128b350866096c5468b2b0092023643e88e513e201ee03d8a34809312ec02480bd100e215443b80898af2040c2164049916e20fc02483d31205021e2f18d74810716c42da84fd0c2e0e041ba828506a9002e23f802b001501d624382e3163d0186243806080d700a41c5805f07c20d2c51040659452034446e8dd50206191200ac491006e0b9c592806509ae1f9c17882f9106e216c3b68873100a214400a80c90b1a040c26e821d10e22114215822310da203c033c05f018101966738491006e0b9c3f3811505e20be422a80c90e92019452688e113ce1e7c51640658902124403287d9119e274450e80cb086e02f40b181031a3628041f185cd0ac20a9c15b85c10aea24641f385051479019659284910b1a00540338af5085601943e787850f3e1eea032c48101ba087403282b5017a0d5430a85c1040e118c06f40659162019403b89d880cf279446f879f145501963dd89d91162278c04189be80c312ec05e83710cfe081a02bcaf519c2292c511843311aa29440258103079500f60148ba4806f135c18882f7085e0b9c01b80570ed21f5c2438b250922122c1fb84210fce097c3ef87db0f0204541c582f108aa1f2c3db86a9020602f43f0803d0a2e0b3c68d83e30b96173c13684fd0c7e021a02bc0370916015c3ba858d0eed015e248825f022a1f9c245803705e21154354804d0b1a0032026c7d30f821e7c3c34037885e013402b8859164a124424584210fce200442e805f10c2218c28b8ae50c82174c09582f1006d015e026842f05ce015c17882f9011203243b5849110ce339c08a8455045201842c688791012215c42083c710fe0e2c02f81031bc21a3c23f812908a20ec4321860d0b9e0a9c425863f0ac21f242b9849f092e155415d844e80c316344354057809a10bc17382f105f20224064821d164a122c4338ce707ee21a44428877100e10cc42a883f022a01ac6e9805f020615e422a86430b96173c228887d0c1a18fc23f82d705762f3c1368060809b10bc026806500ea02241788b250922339c1fb811508aa024401480670196071c5298a1f13a6293c68d82dd00ad019e24388d111ae22b446984bf0716145c22180bd00ce22f4066855f0bf63352033c38b090e1584033855501260524678808d1115024e31386290c7213f40434091919a286c52381dd147d022626284210782364426a8465021a191a032c04d10ce2c9424883f70842097c08a858d0112163417382f108aa01940e38a3113da1e7c53c40658052121c11488e31172239c46582b5017a019406f88c10b861584316814919e2224c046c4f105d9) (ReplayFast.packedGroup 6 0xbc08b810b006f32f439982e9000100be6e680310e660be4064801308aa09743a88725015a0b0436086e5017a085c1b0402d822a044c018401f800600c400b803719ce00fc00180310216053c0a98cbd000600c46a0800f005a2c9400182710aca15ac267801e805b003c022401f898a007c16081ab01b60cdc03c803b073e338423d80710a4a356c5698ad5063e14bc385401f8072186c0f74017805e000c018803d003e339c089801704d5007e01780030062007c387871f1b8e011c016851315be0152023c00f0e26143c020403d8006003c1bd80c90a1e00f4022c71f0e2601062c6871c807b000c0188813006f044c12c402f803e003c38d873f0eb21c94010802f005303241bd81bf0232160422c4021856a0edc360401f801e008400f80030e7e0aa400182f905e20324399825d08b9007e010801f051e003c014873f0eb20aa41bd80c9005f143c2c687568053003c0228029028e018a014c2590239008600f871b0006003c1478045004232f43884021801e0a3c1668867066d007e007801f0e361c4c00183411b0a053c35b82af05260d44647401f8042000c00f86fb0e7e1d6415481bd023206fa010c02106820aa4409811306f6074c064402185b61cac3a1825d06260734651827b185d007e001873f027e0bbc399400f85ee003a00ac5010351003e01e80210192003c17582610001003e00a803d001e0d6c1af8256801f003c01080c90396144c1ea802f1a72014c6b486a50e66107439a400f804203240078047003e0004007802101920d6c014826704de30440e28d41167d00a600780210192350459e401f801e0084064850d00aa072c1af8aec802b00f416d80150052007c1308732803f005400780210192143402a81cb003e2cf2014c0210192132c01b802905b6003c3528021019201042868d410e5e2cf4025826f1671010616d800f0d4a0084064850d1a821cbc0e584130a9a2d1200ac2db002a1cdc39a82610b161cca00ac03d004203241758015003e2cf428983d51a72000200fc01f007a008406482eb05aa0734621836304ea000412c8bc0803f00f401080c905d631e4609826904ea31f45d5836304b2000200ac03d0042032417581cb0082304c00f8014808334cc16a8d950376310a01ec03d0042032400780410d4601243888d850e021434193871700aa1b34037804b027201741af8b2680931a8c01080c9047e072c02a83d5027a00bc38d840708321c64213871480830084064800f00821c0411f80479a82072a020c00f0d46008406481d5035e084402086cd00de017418a8b8516fe2dd4125835b091e1b82020c00f020a05146ac403f8006051c6bb403785d60002019c351000100b61ea84d08057033469f40218056091401082f302dd00ae2878261006e00b46fb803304c20bd401080c7005500f61308036805b00f401682430066098428886a30e1e1c6c35b871709be1b8201ec2f504c20004019802101ae156c0638016805b098401680378e3e1c6c2c5871c805b008417a836b04c200ac08981d28057000400bc813002e09f41338b9c80430bcc0108245007d0086287802100560b1c08281450ab61002015cd6b05e600840a28d8104c207446af814b065a149c0008bd3099a015c38840218a1e0b1c15e82c504c2144401086d70d5e1b2434e86d509be1b3a010c2c50a22098415e82c705e635ac15381b90042115405c803900561c6c3ab86e50d821ccc39287590d56089c4b3802704ba1c241188b06805700b401580370b160c6422986c2806f1ba4363872909be1d32015c02b006e0c8c2e086610bf2162c515402d8f8a00b422980588043008401e8dc90082040c02480471a361734304804d07c60a5c509404d93de065448040478af2040c6e484c3110221bc43d8047107a034c2af825d052a181c3058609068a36d40af869110ea0eec15182c30b110126441893f032a29fa020cdc9146628e4488885313fa27240008127004e032c240855f04e6180c073403d808200f42c583190e4e034c2af8d210b9a182414a825d13ca20fc26f8902807b010402480cb009a243401e8a0e809b121469085cd0fca170432e89691a5624ca024c10309b6221443f84b7008d010601580370b16244c0248726806f245402689fe805721542c588568043130c35487c5088600ac3f887d10ff21dcc3e387bf020615e406584810abe010415886070c1618241a2815f0b3a1a441518021006d00ae3e2802d020601641f1802a80b31ddc2c5877480af0b4c5f1404d90ae1f5451680cd007901062bc825d0abe010415840499456137c3e94047908e162c42540438af2157c07540418c0e183416c403d8972104c6c6403781fe162201ac16706f900b66d787d480571f042c587c28053132c000401d849a00d200bc27b05010056168834680230ba41a1400d81aa05c2002c251041a0012005c30102b9000e130849109a6124400a8ce709ae1f9c17882f9022a045c06484550006002c43187e113ae296402580bd001a0cdc0218b2c801b03243f0804b08aa29644eb8863006e011c52e80110446010401e400b99ce045422a82f109221f9c26b800b001a1dda005cce7022a115417c80c9022e0bc424887e709ae0b9c025821d003a002c1cd8337165a005c404884110ae01444254017873602f445c89cd1386178415784d88017)) (q (ReplayFast.packedGroup 5 0x18542e0802b0ca233bc3aa40138b1e0edc0098141036233f439481f704ba2f8a009c2e90db6014439440018006163c38680030b1e0004009871f0db60ba400581030d8e0ec41db87288027000c2c780119bde1cda000c0110006163c6f784cb001e1c7c39b82e904ba000439482f901b2158406482a1035e0b04374815b181a2f240a182508023000c2c78def0996003c38f873705d20bfc00082f9019206bc63d8c0f066a056c06c8561005e1ba2001c00f002e000c008801b00261c4c43386d309ae1af46b4872b004a2bdc3534025820615e40658d1b0b96173430685c1004a1ce457a8ce10e820f9439d402d88aa1cf2009c013002e006c433802d0062163436c40318a9a2c92016c031002e006c0088013041600dc016803b0016122c4448b2515ee1cbc39884350d4a0e9c396403b8416135c56f86bb0d360ba408184dd0d72088c44486b100ce1afa01bc0310036005c0018013041600dc6b4833100170ad4174800a806f005c00d84d706b100c600b801b10ce1b34020848b11122c9426b843508721c5c38c86b70e2a0e9c351402f85820a82016c0031ad1006e007871f0022005c001801310ce1b6c00d8d690e6d006e3a1820b05d2040c1d484d70d8d004600b8003001e0bec16d801b0e3e1d0c39b801106021ca420b86da8037005c00182fb05b6003c00d872b06260c6439186d301b200862b082a48037000c17d82db06160c3418383030e0a1b441e48720802f003c39f8759002e0c3418583030dae1c24399857b0211005e38d800f0e7e006c3ac801304160084016801706aa18542e087250002045422a80ad0ac21d443608499017a1b5c0a180d90d560a8413c82c10dc900b600b855f00360d54000861305e21f9430287331a420ac436b81410d81008638d800f00260084147873f00361d6400082f10e66137436b8105005a1b0409d81b103ee0cd2016c55f04160ac4302861306ed008638d800f0e7e004c10587590036005c39280010b1a0be4178875701921ccc05685610d82002c36b8d6101b21c2415081af05821b94128815b00d21d3c295801f8a36306a00dc2e705d235a43994017855200843924013805a007c3ac80170036003c39f871b0026046408780368027003c39f871b16c200c439982f90b020c0c064844b0026163412e87570e4a02b414d80c71a160ed200dc02d003e003c39f871b0d161ccc174800105f203240d6801f0e36003c39f802d0d161ccc17480010eb204442c0857f0b1a1d5c22a87511a8200bc360879f017a1b5c26480690786006c54f8277153900be39987590e7e02b40b0800d09ba1b5a016c01f001e1cfc38d8017005a) (q (ReplayFast.packedGroup 4 0x1c4c06284550d7a1d0c06682ad090a02e434a40078002003c6f7872b000a1c8c3898003000e1cf406286bd055a004a003c72b0022040c092872304ba001c0058743066e15e40218c2f05ae0a0c01a400b800e1c8c069872b0022049412e8743066e157c6cd827b05120b8414a4007824a1c8c395825d0172001c14383371b35001e3958011024a1c8c3a1833700e6010a002c00f0002001c000800f076e1af42b087130006002c36980d90e860a8415282c106661b8c38380170d4e00e42c580270e82143c00280c8802f1c1c3a184610556032439d852b035e056c00f400b8006000400783b70d7a121438984cb024a032c08180111a02002c2e585cd02b218342e08013054e0adc371829d059a1d0c2bc82630046376419c40138022040c22983e3017200b2008c3190e85002e000800f076e1af400184850ac234042e685c10016156c22a80b919a20a9c027400b8002003c35e80030e261cf406380bd172a2efa003cdef0e55000600185910b1e1d6c001858f0002002c064821d0d5a085c1a9820b0e3e1ba401482c90a02007416086c70a1a06ac3a387290e9a008c20580cd000d002e000800309960be401940018006163c00880010006163c38f80130b1e005c36d800b0d8d005e3638485002e1ca406c83330041005e17482fd089a) (ReplayFast.packedGroup 3 0x3c0008713000600143918def0e56097400386d30992251c004849501aa050467e81b10e86003419a86a700da07dc39d84070b161d0400586e30022004c30d8d4101e6046a009c5670ad60e74565838e802300040078009000e1b4c0018cfd036237bc002833503ee1d0c2c5874100161b8c0068141092a349c00c818280170b2400a40098006003c000800b0e7a11f400287230e2637bc395825d0d7a031c15680bd175e0b2c39180cd055a1cac12e87430abe0c4c14a8bb30b16182c19a87410012140411d8bb901c9002e0078001000637bc39580050e46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18585 : (runProg 6 (evenMask 217) (s18585,get4 s18585 0) p18585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h90 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u14 := (R u78 Z671 78)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s18585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4927,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5664,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2054,(R (R (R Z7398 u82 82) u83 83) u85 85),Z2054,Z2054⟩,Z3557⟩,⟨⟨Z363,Z5047,Z363,Z363⟩,⟨Z1321,(R Z5859 u127 127),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R Z7598 u85 85),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3847⟩,⟨⟨Z618,(R Z5347 u90 90),Z618,Z618⟩,⟨Z1575,(R Z6806 u85 85),Z1575,Z1575⟩,(R u124 Z2672 124),(R (R u81 Z4370 81) u90 90)⟩,⟨⟨Z993,(R Z5463 u127 127),Z993,Z993⟩,⟨(R (R Z1779 u66 66) u97 97),(R Z7097 u85 85),(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,(R u126 (R u118 Z3202 118) 126),Z4774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4955,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1217,Z5711,Z1217,Z1217⟩,⟨Z2077,(R Z7425 u82 82),Z2077,Z2077⟩,Z3637⟩,⟨⟨Z390,Z5216,Z390,Z390⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6242 u16 16) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u45 Z2310 45),(R Z7688 u89 89),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u81 Z3994 81)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z5381 u127 127),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1592,Z6869,Z1592,Z1592⟩,Z2812,(R u81 Z4470 81)⟩,⟨⟨Z1033,Z5499,Z1033,Z1033⟩,⟨Z1873,(R Z7193 u82 82),Z1873,Z1873⟩,Z3357,Z4802⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z4990 u90 90) u127 127),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1237,Z5755,Z1237,Z1237⟩,⟨Z2101,(R Z7451 u82 82),Z2101,Z2101⟩,Z3688⟩,⟨⟨(R Z484 u14 14),(R Z5257 u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u124 Z1448 124),(R Z6430 u85 85),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7773,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u81 Z4102 81)⟩,⟨⟨(R u78 Z804 78),(R Z5414 u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1626,(R Z6937 u82 82),Z1626,Z1626⟩,(R u118 Z2869 118),(R u81 Z4574 81)⟩,⟨⟨Z1100,(R Z5594 u90 90),Z1100,Z1100⟩,⟨(R u109 Z1918 109),Z7257,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3434,(R Z4834 u90 90)⟩⟩,⟨⟨⟨Z321,Z5017,Z321,Z321⟩,⟨(R Z1275 u17 17),Z5791,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u43 Z2224 43),(R Z7533 u83 83),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3760⟩,⟨⟨(R Z587 u16 16),(R Z5291 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u85 85),Z6728,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u49 Z2525 49),(R (R u81 Z4262 81) u90 90)⟩,⟨⟨Z898,(R Z5439 u90 90),Z898,Z898⟩,⟨Z1662,(R Z6983 u89 89),Z1662,Z1662⟩,(R u124 (R u107 Z3035 107) 124),Z4736⟩,⟨⟨Z1158,(R (R Z5624 u90 90) u127 127),Z1158,Z1158⟩,⟨Z2018,(R (R Z7329 u16 16) u85 85),Z2018,Z2018⟩,Z3498,(R Z4867 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4936 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z5671 u127 127),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2059,(R (R Z7402 u82 82) u83 83),Z2059,Z2059⟩,Z3575⟩,⟨⟨(R Z375 u16 16),Z5196,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1325,Z6006,Z1325,Z1325⟩,⟨(R u107 Z2269 107),(R Z7633 u89 89),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3868⟩,⟨⟨(R u109 Z660 109),Z5354,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1580,Z6820,Z1580,Z1580⟩,(R u49 Z2693 49),(R u81 Z4402 81)⟩,⟨⟨Z997,Z5476,Z997,Z997⟩,⟨Z1784,Z7128,Z1784,Z1784⟩,Z3237,(R Z4783 u127 127)⟩⟩,⟨⟨⟨Z159,Z4960,Z159,Z159⟩,⟨Z1221,(R Z5724 u127 127),Z1221,Z1221⟩,⟨Z2082,(R Z7431 u82 82),Z2082,Z2082⟩,Z3653⟩,⟨⟨Z395,(R Z5235 u90 90),Z395,Z395⟩,⟨Z1414,(R Z6316 u82 82),Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z7695 u89 89),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u81 Z4026 81)⟩,⟨⟨(R Z747 u16 16),Z5385,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1603,Z6892,Z1603,Z1603⟩,(R (R Z2838 u115 115) u127 127),(R (R u81 Z4510 81) u127 127)⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z5517 u90 90),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1879,(R Z7215 u85 85),Z1879,Z1879⟩,Z3384,Z4807⟩⟩,⟨⟨⟨Z247,Z4998,Z247,Z247⟩,⟨Z1244,Z5763,Z1244,Z1244⟩,⟨Z2175,(R Z7458 u82 82),Z2175,Z2175⟩,Z3715⟩,⟨⟨Z512,Z5264,Z512,Z512⟩,⟨(R u124 Z1459 124),Z6460,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7784,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u81 Z4190 81)⟩,⟨⟨Z811,Z5423,Z811,Z811⟩,⟨(R u64 Z1632 64),(R Z6952 u83 83),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u118 Z2878 118),(R u81 Z4626 81)⟩,⟨⟨Z1107,(R Z5603 u90 90),Z1107,Z1107⟩,⟨Z1965,(R (R (R Z7294 u16 16) u82 82) u85 85),Z1965,Z1965⟩,Z3460,(R Z4848 u127 127)⟩⟩,⟨⟨⟨Z335,Z5025,Z335,Z335⟩,⟨Z1309,Z5803,Z1309,Z1309⟩,⟨(R u107 Z2228 107),(R Z7568 u85 85),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3769⟩,⟨⟨(R Z591 u16 16),(R Z5306 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1520,(R Z6770 u16 16),Z1520,Z1520⟩,(R u49 Z2532 49),(R (R u81 Z4310 81) u127 127)⟩,⟨⟨(R Z906 u17 17),Z5446,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1675 u128 128),Z7003,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u124 Z3092 124),Z4741⟩,⟨⟨Z1162,(R Z5632 u90 90),Z1162,Z1162⟩,⟨Z2029,(R Z7335 u16 16),Z2029,Z2029⟩,Z3505,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4945,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1204,(R Z5692 u127 127),Z1204,Z1204⟩,⟨Z2063,(R (R Z7413 u82 82) u85 85),Z2063,Z2063⟩,Z3613⟩,⟨⟨Z380,Z5204,Z380,Z380⟩,⟨Z1362,(R Z6118 u85 85),Z1362,Z1362⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7647,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3883⟩,⟨⟨(R u78 Z705 78),Z5368,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1584,Z6839,Z1584,Z1584⟩,(R u126 (R u118 Z2780 118) 126),(R (R u81 Z4426 81) u90 90)⟩,⟨⟨Z1001,Z5484,Z1001,Z1001⟩,⟨Z1837,Z7140,Z1837,Z1837⟩,(R u64 Z3284 64),Z4791⟩⟩,⟨⟨⟨Z165,Z4975,Z165,Z165⟩,⟨Z1229,(R Z5737 u127 127),Z1229,Z1229⟩,⟨Z2089,(R (R Z7438 u82 82) u89 89),Z2089,Z2089⟩,Z3670⟩,⟨⟨Z399,(R Z5239 u90 90),Z399,Z399⟩,⟨Z1421,(R Z6368 u83 83),Z1421,Z1421⟩,⟨(R u109 Z2326 109),(R Z7703 u89 89),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u81 Z4058 81)⟩,⟨⟨Z752,Z5393,Z752,Z752⟩,⟨Z1612,(R (R Z6917 u16 16) u82 82),Z1612,Z1612⟩,Z2847,(R u81 Z4526 81)⟩,⟨⟨(R Z1063 u17 17),(R Z5558 u127 127),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1885,(R Z7239 u89 89),Z1885,Z1885⟩,Z3393,Z4822⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5004,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1248,Z5770,Z1248,Z1248⟩,⟨Z2201,(R (R Z7501 u83 83) u89 89),Z2201,Z2201⟩,Z3724⟩,⟨⟨(R u43 Z530 43),Z5270,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1468,Z6590,Z1468,Z1468⟩,(R (R Z2482 u110 110) u128 128),(R u81 Z4210 81)⟩,⟨⟨(R u78 Z817 78),(R Z5430 u127 127),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u64 Z1640 64),(R Z6962 u85 85),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R Z2891 u128 128),(R u81 Z4674 81)⟩,⟨⟨(R u118 Z1137 118),(R Z5609 u90 90),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1981 118),(R (R Z7298 u16 16) u82 82),(R u118 Z1981 118),(R u118 Z1981 118)⟩,Z3465,Z4854⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5032,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1313,Z5828,Z1313,Z1313⟩,⟨(R u107 Z2233 107),(R Z7572 u85 85),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3795⟩,⟨⟨Z602,Z5330,Z602,Z602⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z6781 u82 82),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,Z2628,(R u81 Z4326 81)⟩,⟨⟨(R Z957 u17 17),Z5450,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1742,Z7019,Z1742,Z1742⟩,(R (R u124 Z3100 124) u128 128),Z4745⟩,⟨⟨Z1166,(R Z5639 u90 90),Z1166,Z1166⟩,⟨Z2046,(R Z7353 u16 16),Z2046,Z2046⟩,Z3521,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4951 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1213,(R Z5704 u127 127),Z1213,Z1213⟩,⟨Z2067,(R (R Z7418 u82 82) u85 85),Z2067,Z2067⟩,Z3618⟩,⟨⟨Z384,Z5210,Z384,Z384⟩,⟨Z1392,(R Z6174 u82 82),Z1392,Z1392⟩,⟨(R u45 Z2301 45),Z7655,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3887⟩,⟨⟨(R u78 Z714 78),Z5374,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1588,Z6851,Z1588,Z1588⟩,Z2796,(R (R u81 Z4442 81) u90 90)⟩,⟨⟨Z1005,(R Z5493 u127 127),Z1005,Z1005⟩,⟨Z1856,(R Z7179 u16 16),Z1856,Z1856⟩,Z3322,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4984 u90 90),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1233,(R Z5746 u127 127),Z1233,Z1233⟩,⟨Z2095,(R Z7445 u82 82),Z2095,Z2095⟩,Z3680⟩,⟨⟨Z459,(R (R Z5246 u90 90) u127 127),Z459,Z459⟩,⟨Z1430,(R Z6414 u85 85),Z1430,Z1430⟩,⟨(R u45 Z2331 45),Z7738,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u81 Z4074 81)⟩,⟨⟨Z772,(R Z5402 u127 127),Z772,Z772⟩,⟨(R Z1622 u127 127),(R (R Z6933 u82 82) u85 85),(R Z1622 u127 127),(R Z1622 u127 127)⟩,(R u64 Z2858 64),(R u81 Z4554 81)⟩,⟨⟨Z1095,Z5577,Z1095,Z1095⟩,⟨Z1889,Z7248,Z1889,Z1889⟩,Z3417,(R Z4829 u90 90)⟩⟩,⟨⟨⟨Z302,Z5012,Z302,Z302⟩,⟨Z1252,(R Z5778 u127 127),Z1252,Z1252⟩,⟨(R u43 Z2214 43),(R (R Z7512 u83 83) u89 89),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3739⟩,⟨⟨(R u107 Z557 107),Z5277,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1492,Z6719,Z1492,Z1492⟩,(R u49 Z2491 49),(R u81 Z4238 81)⟩,⟨⟨Z828,(R Z5435 u90 90),Z828,Z828⟩,⟨Z1653,Z6972,Z1653,Z1653⟩,(R (R Z2972 u60 60) u62 62),(R (R u81 Z4706 81) u127 127)⟩,⟨⟨Z1151,(R Z5617 u90 90),Z1151,Z1151⟩,⟨Z1996,(R (R Z7311 u16 16) u83 83),Z1996,Z1996⟩,Z3491,Z4860⟩⟩,⟨⟨⟨Z356,(R Z5041 u127 127),Z356,Z356⟩,⟨Z1317,(R Z5842 u127 127),Z1317,Z1317⟩,⟨(R u107 Z2240 107),(R (R Z7579 u85 85) u89 89),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3821⟩,⟨⟨Z611,Z5335,Z611,Z611⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z6794 u83 83),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,(R Z2652 u60 60),(R u81 Z4342 81)⟩,⟨⟨Z989,Z5457,Z989,Z989⟩,⟨Z1755,(R Z7073 u82 82),Z1755,Z1755⟩,(R u45 Z3121 45),Z4768⟩,⟨⟨Z1183,Z5654,Z1183,Z1183⟩,⟨Z2050,(R Z7364 u16 16),Z2050,Z2050⟩,Z3540,(R Z4897 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4928,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5665,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2055,(R (R Z7399 u82 82) u83 83),Z2055,Z2055⟩,Z3559⟩,⟨⟨Z365,(R Z5050 u127 127),Z365,Z365⟩,⟨Z1322,(R Z5865 u127 127),Z1322,Z1322⟩,⟨(R u43 Z2247 43),(R Z7599 u85 85),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3854⟩,⟨⟨(R u45 Z634 45),(R Z5348 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,(R Z6809 u85 85),Z1576,Z1576⟩,Z2673,(R u81 Z4374 81)⟩,⟨⟨Z994,Z5473,Z994,Z994⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R Z7098 u85 85),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128),Z4775⟩⟩,⟨⟨⟨Z141,Z4957,Z141,Z141⟩,⟨Z1218,Z5713,Z1218,Z1218⟩,⟨Z2078,(R Z7426 u82 82),Z2078,Z2078⟩,Z3639⟩,⟨⟨Z391,Z5217,Z391,Z391⟩,⟨(R Z1411 u83 83),(R (R Z6298 u82 82) u85 85),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2311 45),(R Z7689 u89 89),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R u81 Z3998 81) u90 90)⟩,⟨⟨(R (R u78 Z723 78) u110 110),Z5382,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1599,Z6871,Z1599,Z1599⟩,Z2823,(R u81 Z4474 81)⟩,⟨⟨Z1034,(R Z5502 u127 127),Z1034,Z1034⟩,⟨Z1875,(R Z7194 u82 82),Z1875,Z1875⟩,Z3372,Z4804⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4992,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1238,Z5756,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7453 u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3707⟩,⟨⟨(R Z485 u14 14),Z5258,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u124 Z1449 124),(R Z6438 u85 85),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7776,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u81 Z4106 81)⟩,⟨⟨(R u78 Z805 78),(R Z5418 u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1627,(R Z6938 u82 82),Z1627,Z1627⟩,(R u118 Z2870 118),(R (R u81 Z4586 81) u127 127)⟩,⟨⟨Z1101,(R (R Z5597 u90 90) u127 127),Z1101,Z1101⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),Z7259,(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,Z3436,(R (R Z4837 u90 90) u127 127)⟩⟩,⟨⟨⟨Z323,(R Z5020 u127 127),Z323,Z323⟩,⟨(R Z1276 u17 17),Z5792,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u43 Z2225 43),(R Z7534 u83 83),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3763⟩,⟨⟨(R Z588 u16 16),(R Z5297 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6739,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u49 Z2526 49),(R u81 Z4274 81)⟩,⟨⟨Z899,(R (R Z5442 u90 90) u127 127),Z899,Z899⟩,⟨Z1668,Z6992,Z1668,Z1668⟩,(R u124 Z3080 124),(R Z4738 u90 90)⟩,⟨⟨Z1159,(R Z5625 u90 90),Z1159,Z1159⟩,⟨Z2020,(R (R Z7332 u16 16) u89 89),Z2020,Z2020⟩,Z3500,Z4868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4939 u90 90),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1201,Z5675,Z1201,Z1201⟩,⟨Z2060,(R (R Z7406 u82 82) u83 83),Z2060,Z2060⟩,Z3578⟩,⟨⟨(R Z377 u16 16),Z5198,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1326,(R Z6050 u85 85),Z1326,Z1326⟩,⟨(R u107 Z2270 107),(R Z7634 u89 89),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3875⟩,⟨⟨(R u78 Z699 78),Z5358,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1581,Z6823,Z1581,Z1581⟩,(R u49 Z2694 49),(R u81 Z4406 81)⟩,⟨⟨Z998,Z5477,Z998,Z998⟩,⟨(R u43 Z1789 43),Z7137,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u64 Z3272 64),Z4785⟩⟩,⟨⟨⟨Z160,Z4961,Z160,Z160⟩,⟨Z1222,Z5728,Z1222,Z1222⟩,⟨Z2083,(R (R Z7434 u82 82) u89 89),Z2083,Z2083⟩,Z3654⟩,⟨⟨Z396,(R Z5236 u90 90),Z396,Z396⟩,⟨Z1415,(R Z6342 u82 82),Z1415,Z1415⟩,⟨(R u109 Z2323 109),(R Z7697 u89 89),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u81 Z4030 81)⟩,⟨⟨(R Z748 u16 16),Z5386,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,Z6905,Z1604,Z1604⟩,(R (R (R Z2839 u115 115) u117 117) u127 127),(R u81 Z4514 81)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5546,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1882,(R Z7218 u85 85),Z1882,Z1882⟩,Z3385,Z4808⟩⟩,⟨⟨⟨Z263,(R Z5001 u127 127),Z263,Z263⟩,⟨Z1245,Z5764,Z1245,Z1245⟩,⟨Z2176,(R Z7459 u82 82),Z2176,Z2176⟩,Z3716⟩,⟨⟨(R u43 Z519 43),(R Z5267 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1460 u90 90),(R Z6510 u89 89),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2435,Z7785,Z2435,Z2435⟩,(R u81 Z4194 81)⟩,⟨⟨Z813,Z5425,Z813,Z813⟩,⟨(R u64 Z1634 64),(R Z6959 u85 85),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u118 Z2879 118),(R u81 Z4630 81)⟩,⟨⟨Z1109,(R Z5604 u90 90),Z1109,Z1109⟩,⟨(R Z1967 u54 54),(R (R Z7295 u16 16) u82 82),(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z3462,Z4849⟩⟩,⟨⟨⟨Z336,(R Z5028 u127 127),Z336,Z336⟩,⟨Z1310,(R Z5806 u127 127),Z1310,Z1310⟩,⟨(R u107 Z2229 107),(R Z7569 u85 85),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3774⟩,⟨⟨Z596,(R Z5309 u127 127),Z596,Z596⟩,⟨Z1524,(R Z6771 u16 16),Z1524,Z1524⟩,(R u49 Z2576 49),(R u81 Z4314 81)⟩,⟨⟨(R Z907 u17 17),Z5447,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1677 u128 128),Z7004,(R Z1677 u128 128),(R Z1677 u128 128)⟩,(R u124 Z3093 124),Z4742⟩,⟨⟨Z1163,(R Z5634 u90 90),Z1163,Z1163⟩,⟨Z2032,(R (R Z7343 u16 16) u89 89),Z2032,Z2032⟩,Z3506,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4946,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1209,Z5693,Z1209,Z1209⟩,⟨Z2064,(R (R Z7414 u82 82) u85 85),Z2064,Z2064⟩,Z3614⟩,⟨⟨Z381,(R Z5207 u127 127),Z381,Z381⟩,⟨Z1371,Z6134,Z1371,Z1371⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7652,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3884⟩,⟨⟨(R u78 Z708 78),Z5369,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1585,Z6842,Z1585,Z1585⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R u81 Z4430 81) u90 90)⟩,⟨⟨Z1002,(R Z5487 u127 127),Z1002,Z1002⟩,⟨Z1849,Z7142,Z1849,Z1849⟩,(R u64 (R (R Z3286 u60 60) u62 62) 64),Z4793⟩⟩,⟨⟨⟨Z185,(R Z4981 u90 90),Z185,Z185⟩,⟨Z1230,Z5738,Z1230,Z1230⟩,⟨Z2090,(R (R Z7441 u82 82) u89 89),Z2090,Z2090⟩,Z3671⟩,⟨⟨Z400,(R Z5240 u90 90),Z400,Z400⟩,⟨Z1424,(R Z6402 u85 85),Z1424,Z1424⟩,⟨(R u109 Z2327 109),Z7733,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u81 Z4062 81)⟩,⟨⟨Z753,(R Z5396 u127 127),Z753,Z753⟩,⟨Z1615,(R (R Z6919 u16 16) u85 85),Z1615,Z1615⟩,(R u64 Z2848 64),(R u81 Z4534 81)⟩,⟨⟨(R Z1064 u17 17),Z5562,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1886,(R Z7240 u89 89),Z1886,Z1886⟩,Z3394,(R Z4826 u90 90)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5007,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1249,(R Z5773 u127 127),Z1249,Z1249⟩,⟨(R Z2202 u110 110),(R Z7502 u83 83),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3733⟩,⟨⟨(R u43 Z531 43),Z5271,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z6610,Z1471,Z1471⟩,(R (R Z2484 u110 110) u128 128),(R u81 Z4214 81)⟩,⟨⟨(R u78 Z818 78),(R Z5431 u90 90),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u64 Z1643 64),(R Z6963 u85 85),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2902 49),(R u81 Z4678 81)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5610 u90 90),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1982,(R (R Z7305 u16 16) u82 82),Z1982,Z1982⟩,Z3467,Z4855⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z5035 u127 127),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1314,(R Z5831 u127 127),Z1314,Z1314⟩,⟨(R u107 Z2234 107),(R Z7573 u85 85),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3799⟩,⟨⟨Z605,Z5331,Z605,Z605⟩,⟨(R u78 Z1559 78),(R Z6784 u82 82),(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2647,(R u81 Z4330 81)⟩,⟨⟨(R Z958 u17 17),(R Z5453 u127 127),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1743,(R Z7059 u16 16),Z1743,Z1743⟩,(R (R u124 Z3101 124) u128 128),Z4746⟩,⟨⟨Z1167,(R (R Z5642 u90 90) u127 127),Z1167,Z1167⟩,⟨Z2047,(R Z7354 u16 16),Z2047,Z2047⟩,Z3522,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4952,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1214,Z5708,Z1214,Z1214⟩,⟨Z2068,(R (R Z7420 u82 82) u85 85),Z2068,Z2068⟩,Z3620⟩,⟨⟨Z385,Z5211,Z385,Z385⟩,⟨Z1393,(R Z6182 u85 85),Z1393,Z1393⟩,⟨(R u45 Z2306 45),Z7657,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u81 Z3974 81)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5375,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1589,Z6853,Z1589,Z1589⟩,Z2807,(R (R u81 Z4450 81) u90 90)⟩,⟨⟨Z1007,Z5494,Z1007,Z1007⟩,⟨Z1859,(R Z7190 u82 82),Z1859,Z1859⟩,Z3326,Z4799⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4985 u90 90),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1234,(R Z5749 u127 127),Z1234,Z1234⟩,⟨Z2098,(R Z7447 u82 82),Z2098,Z2098⟩,Z3682⟩,⟨⟨Z469,Z5247,Z469,Z469⟩,⟨Z1444,(R Z6418 u85 85),Z1444,Z1444⟩,⟨(R u45 Z2334 45),Z7739,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u81 Z4078 81)⟩,⟨⟨Z773,(R Z5407 u127 127),Z773,Z773⟩,⟨(R Z1623 u127 127),(R Z6934 u82 82),(R Z1623 u127 127),(R Z1623 u127 127)⟩,Z2859,(R u81 Z4562 81)⟩,⟨⟨Z1096,(R Z5580 u127 127),Z1096,Z1096⟩,⟨Z1890,Z7249,Z1890,Z1890⟩,Z3418,(R Z4830 u90 90)⟩⟩,⟨⟨⟨Z305,Z5013,Z305,Z305⟩,⟨Z1253,Z5779,Z1253,Z1253⟩,⟨(R u43 Z2216 43),(R Z7522 u83 83),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3756⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5281,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6722,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u49 Z2492 49),(R (R u81 Z4250 81) u127 127)⟩,⟨⟨Z894,(R Z5436 u90 90),Z894,Z894⟩,⟨Z1656,Z6973,Z1656,Z1656⟩,(R u126 (R u124 Z2984 124) 126),(R (R u81 Z4718 81) u127 127)⟩,⟨⟨Z1152,(R Z5619 u90 90),Z1152,Z1152⟩,⟨Z2006,(R (R Z7317 u16 16) u83 83),Z2006,Z2006⟩,Z3493,Z4861⟩⟩,⟨⟨⟨Z357,Z5042,Z357,Z357⟩,⟨Z1318,Z5843,Z1318,Z1318⟩,⟨(R u107 Z2241 107),(R (R Z7580 u85 85) u89 89),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3823⟩,⟨⟨Z614,Z5336,Z614,Z614⟩,⟨Z1572,(R Z6797 u83 83),Z1572,Z1572⟩,(R Z2653 u60 60),(R u81 Z4350 81)⟩,⟨⟨Z990,Z5458,Z990,Z990⟩,⟨Z1756,(R (R Z7082 u83 83) u85 85),Z1756,Z1756⟩,(R u126 (R u109 Z3141 109) 126),Z4769⟩,⟨⟨Z1184,Z5657,Z1184,Z1184⟩,⟨Z2051,(R Z7365 u16 16),Z2051,Z2051⟩,Z3545,(R Z4900 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4929,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1198 u85 85),Z5666,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2056,(R (R (R Z7400 u82 82) u83 83) u89 89),Z2056,Z2056⟩,Z3572⟩,⟨⟨Z366,(R Z5053 u127 127),Z366,Z366⟩,⟨Z1323,(R Z5978 u85 85),Z1323,Z1323⟩,⟨(R u43 Z2249 43),(R Z7600 u85 85),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3861⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5351 u90 90) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,(R Z6812 u85 85),Z1578,Z1578⟩,(R u124 Z2674 124),(R u81 Z4378 81)⟩,⟨⟨Z995,Z5474,Z995,Z995⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R Z7099 u85 85),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,(R u64 Z3216 64),Z4776⟩⟩,⟨⟨⟨Z154,Z4958,Z154,Z154⟩,⟨Z1219,(R Z5716 u127 127),Z1219,Z1219⟩,⟨Z2080,(R Z7428 u82 82),Z2080,Z2080⟩,Z3641⟩,⟨⟨Z392,Z5218,Z392,Z392⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6306 u82 82) u89 89),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u45 Z2312 45),(R Z7691 u89 89),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u81 Z4006 81)⟩,⟨⟨Z724,Z5383,Z724,Z724⟩,⟨Z1600,Z6872,Z1600,Z1600⟩,(R (R (R Z2834 u115 115) u117 117) u127 127),(R u81 Z4494 81)⟩,⟨⟨Z1035,(R Z5505 u127 127),Z1035,Z1035⟩,⟨Z1876,(R Z7196 u82 82),Z1876,Z1876⟩,Z3375,Z4805⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4994,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,Z5757,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7455 u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3708⟩,⟨⟨(R u78 Z498 78),Z5260,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u124 Z1457 124),(R Z6442 u85 85),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7777,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z4107⟩,⟨⟨(R u78 Z806 78),Z5420,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u64 Z1629 64),(R Z6940 u82 82),(R u64 Z1629 64),(R u64 Z1629 64)⟩,Z2872,(R u81 Z4606 81)⟩,⟨⟨Z1103,(R Z5599 u90 90),Z1103,Z1103⟩,⟨Z1943,Z7263,Z1943,Z1943⟩,Z3437,Z4838⟩⟩,⟨⟨⟨Z326,Z5022,Z326,Z326⟩,⟨(R Z1279 u17 17),Z5798,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨(R u107 Z2226 107),(R Z7536 u83 83),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3764⟩,⟨⟨Z589,Z5299,Z589,Z589⟩,⟨(R (R Z1518 u85 85) u89 89),Z6742,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u49 Z2530 49),(R u81 Z4294 81)⟩,⟨⟨(R Z904 u17 17),Z5443,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1673 u128 128),Z7001,(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R u124 Z3082 124),Z4739⟩,⟨⟨Z1160,(R Z5628 u90 90),Z1160,Z1160⟩,⟨Z2021,(R Z7333 u16 16),Z2021,Z2021⟩,Z3501,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4943,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,(R Z5679 u127 127),Z1202,Z1202⟩,⟨Z2061,(R (R Z7411 u82 82) u85 85),Z2061,Z2061⟩,Z3591⟩,⟨⟨(R Z378 u16 16),Z5199,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1327,Z6053,Z1327,Z1327⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7643,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3880⟩,⟨⟨(R u78 Z700 78),(R Z5362 u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1582,Z6824,Z1582,Z1582⟩,(R u126 (R u118 Z2774 118) 126),(R (R u81 Z4418 81) u127 127)⟩,⟨⟨Z999,(R Z5480 u127 127),Z999,Z999⟩,⟨(R u107 Z1815 107),Z7138,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u64 Z3273 64),(R Z4786 u90 90)⟩⟩,⟨⟨⟨Z161,Z4962,Z161,Z161⟩,⟨Z1226,(R Z5731 u127 127),Z1226,Z1226⟩,⟨Z2085,(R (R Z7435 u82 82) u89 89),Z2085,Z2085⟩,Z3656⟩,⟨⟨Z397,(R Z5237 u90 90),Z397,Z397⟩,⟨Z1416,(R (R Z6350 u83 83) u85 85),Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z7699 u89 89),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u81 Z4046 81) u127 127)⟩,⟨⟨(R Z749 u16 16),(R Z5389 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1606,Z6909,Z1606,Z1606⟩,Z2840,(R u81 Z4518 81)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5547,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1883,Z7229,Z1883,Z1883⟩,Z3388,Z4809⟩⟩,⟨⟨⟨Z270,Z5002,Z270,Z270⟩,⟨Z1246,(R Z5767 u127 127),Z1246,Z1246⟩,⟨Z2177,(R (R Z7489 u83 83) u85 85),Z2177,Z2177⟩,Z3719⟩,⟨⟨(R u43 Z522 43),Z5268,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z6578,Z1466,Z1466⟩,⟨(R Z2457 u16 16),Z7788,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R u81 Z4202 81) u90 90)⟩,⟨⟨(R u78 Z815 78),Z5426,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1636,(R (R Z6960 u85 85) u89 89),Z1636,Z1636⟩,(R u118 Z2882 118),(R (R u81 Z4646 81) u127 127)⟩,⟨⟨Z1112,(R (R Z5607 u90 90) u127 127),Z1112,Z1112⟩,⟨(R u118 Z1972 118),(R (R (R Z7296 u16 16) u82 82) u89 89),(R u118 Z1972 118),(R u118 Z1972 118)⟩,Z3463,Z4850⟩⟩,⟨⟨⟨Z346,Z5029,Z346,Z346⟩,⟨Z1311,(R Z5813 u127 127),Z1311,Z1311⟩,⟨(R u107 Z2230 107),(R Z7570 u85 85),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3793⟩,⟨⟨Z597,(R Z5327 u90 90),Z597,Z597⟩,⟨(R u126 Z1549 126),(R (R Z6779 u82 82) u83 83),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u49 Z2579 49),(R (R u81 Z4318 81) u90 90)⟩,⟨⟨(R Z908 u17 17),Z5448,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7006,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 Z3098 124),Z4743⟩,⟨⟨Z1164,(R (R Z5637 u90 90) u127 127),Z1164,Z1164⟩,⟨Z2043,(R (R Z7344 u16 16) u89 89),Z2043,Z2043⟩,Z3517,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4947,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1211,(R Z5697 u127 127),Z1211,Z1211⟩,⟨Z2065,(R (R Z7415 u82 82) u85 85),Z2065,Z2065⟩,Z3616⟩,⟨⟨Z382,Z5208,Z382,Z382⟩,⟨Z1383,Z6136,Z1383,Z1383⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7653,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3885⟩,⟨⟨(R u78 Z709 78),(R Z5372 u127 127),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1586,Z6849,Z1586,Z1586⟩,Z2787,(R (R u81 Z4434 81) u90 90)⟩,⟨⟨Z1003,Z5488,Z1003,Z1003⟩,⟨Z1850,(R (R Z7173 u16 16) u82 82),Z1850,Z1850⟩,Z3318,Z4794⟩⟩,⟨⟨⟨Z186,(R Z4982 u90 90),Z186,Z186⟩,⟨Z1231,Z5739,Z1231,Z1231⟩,⟨Z2092,(R (R Z7442 u82 82) u89 89),Z2092,Z2092⟩,Z3672⟩,⟨⟨Z402,(R Z5241 u90 90),Z402,Z402⟩,⟨Z1425,(R (R Z6406 u85 85) u89 89),Z1425,Z1425⟩,⟨(R (R u109 Z2328 109) u110 110),Z7735,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u81 Z4066 81)⟩,⟨⟨Z756,Z5398,Z756,Z756⟩,⟨(R Z1620 u127 127),(R Z6920 u16 16),(R Z1620 u127 127),(R Z1620 u127 127)⟩,(R u64 Z2849 64),(R u81 Z4538 81)⟩,⟨⟨(R Z1065 u17 17),(R Z5571 u127 127),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1887,(R Z7242 u89 89),Z1887,Z1887⟩,Z3395,(R Z4827 u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5008,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1250,Z5774,Z1250,Z1250⟩,⟨(R Z2204 u110 110),(R Z7503 u83 83),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3735⟩,⟨⟨(R u107 Z545 107),Z5273,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,Z6618,Z1477,Z1477⟩,(R (R Z2485 u110 110) u128 128),(R u81 Z4222 81)⟩,⟨⟨(R u78 Z819 78),(R Z5432 u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1646 u16 16),(R Z6965 u85 85),(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2946,(R (R u81 Z4690 81) u127 127)⟩,⟨⟨Z1148,(R Z5613 u90 90),Z1148,Z1148⟩,⟨(R u118 Z1985 118),(R (R (R Z7307 u16 16) u83 83) u85 85),(R u118 Z1985 118),(R u118 Z1985 118)⟩,Z3488,(R Z4858 u127 127)⟩⟩,⟨⟨⟨Z353,Z5037,Z353,Z353⟩,⟨Z1315,(R Z5834 u127 127),Z1315,Z1315⟩,⟨(R u107 Z2238 107),(R Z7575 u85 85),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3800⟩,⟨⟨Z608,Z5332,Z608,Z608⟩,⟨(R u126 Z1560 126),(R Z6787 u82 82),(R u126 Z1560 126),(R u126 Z1560 126)⟩,(R Z2650 u60 60),(R u81 Z4334 81)⟩,⟨⟨(R Z959 u17 17),Z5455,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1746,(R (R Z7069 u82 82) u85 85),Z1746,Z1746⟩,(R (R u124 Z3103 124) u128 128),Z4747⟩,⟨⟨Z1172,(R (R Z5649 u90 90) u127 127),Z1172,Z1172⟩,⟨Z2048,(R Z7362 u16 16),Z2048,Z2048⟩,Z3524,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4953 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1215,Z5709,Z1215,Z1215⟩,⟨Z2069,(R (R Z7423 u82 82) u89 89),Z2069,Z2069⟩,Z3633⟩,⟨⟨Z387,Z5213,Z387,Z387⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6190 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u45 Z2308 45),Z7661,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u81 Z3982 81)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z5377,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1590,Z6857,Z1590,Z1590⟩,Z2810,(R (R u81 Z4454 81) u90 90)⟩,⟨⟨Z1008,Z5495,Z1008,Z1008⟩,⟨Z1862,(R (R Z7191 u82 82) u89 89),Z1862,Z1862⟩,Z3327,(R Z4800 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4986 u90 90),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1235,Z5753,Z1235,Z1235⟩,⟨Z2099,(R Z7448 u82 82),Z2099,Z2099⟩,Z3683⟩,⟨⟨Z475,Z5248,Z475,Z475⟩,⟨(R u124 Z1446 124),(R Z6422 u85 85),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7742,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u81 Z4082 81)⟩,⟨⟨Z774,Z5408,Z774,Z774⟩,⟨(R Z1624 u127 127),(R (R Z6935 u82 82) u89 89),(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u64 Z2860 64),(R u81 Z4566 81)⟩,⟨⟨Z1097,(R Z5583 u127 127),Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z7251,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3432,(R Z4831 u90 90)⟩⟩,⟨⟨⟨Z308,Z5014,Z308,Z308⟩,⟨Z1255,(R Z5785 u127 127),Z1255,Z1255⟩,⟨(R u43 Z2222 43),(R Z7526 u83 83),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3758⟩,⟨⟨Z565,(R Z5284 u127 127),Z565,Z565⟩,⟨(R (R Z1514 u85 85) u89 89),Z6724,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u49 Z2495 49),(R u81 Z4254 81)⟩,⟨⟨Z895,(R Z5437 u90 90),Z895,Z895⟩,⟨Z1657,Z6974,Z1657,Z1657⟩,Z2999,Z4734⟩,⟨⟨Z1154,(R Z5620 u90 90),Z1154,Z1154⟩,⟨Z2015,(R (R Z7320 u16 16) u85 85),Z2015,Z2015⟩,Z3495,Z4863⟩⟩,⟨⟨⟨Z359,Z5043,Z359,Z359⟩,⟨Z1319,(R Z5849 u127 127),Z1319,Z1319⟩,⟨(R u43 Z2243 43),(R Z7588 u85 85),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3825⟩,⟨⟨Z615,(R Z5339 u127 127),Z615,Z615⟩,⟨Z1573,(R Z6800 u83 83),Z1573,Z1573⟩,(R Z2654 u60 60),(R u81 Z4354 81)⟩,⟨⟨Z991,Z5459,Z991,Z991⟩,⟨Z1768,(R Z7086 u83 83),Z1768,Z1768⟩,(R u126 (R u118 Z3189 118) 126),(R Z4771 u90 90)⟩,⟨⟨Z1194,Z5658,Z1194,Z1194⟩,⟨Z2052,(R Z7367 u16 16),Z2052,Z2052⟩,Z3547,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4933,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1199 u83 83),Z5668,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2058,(R (R Z7401 u82 82) u83 83),Z2058,Z2058⟩,Z3574⟩,⟨⟨Z372,Z5194,Z372,Z372⟩,⟨Z1324,Z5994,Z1324,Z1324⟩,⟨(R u43 Z2251 43),(R Z7602 u85 85),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3866⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5352,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,(R Z6818 u89 89),Z1579,Z1579⟩,(R (R Z2677 u114 114) u115 115),(R u81 Z4382 81)⟩,⟨⟨Z996,Z5475,Z996,Z996⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),Z7109,(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,(R u64 Z3220 64),Z4780⟩⟩,⟨⟨⟨Z158,Z4959,Z158,Z158⟩,⟨Z1220,Z5721,Z1220,Z1220⟩,⟨Z2081,(R Z7429 u82 82),Z2081,Z2081⟩,Z3652⟩,⟨⟨Z394,(R Z5221 u127 127),Z394,Z394⟩,⟨Z1413,(R Z6314 u82 82),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z7694 u89 89),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u81 Z4010 81)⟩,⟨⟨(R Z746 u16 16),Z5384,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,(R Z6885 u16 16),Z1601,Z1601⟩,(R (R (R Z2835 u115 115) u117 117) u127 127),(R u81 Z4498 81)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z5513 u90 90),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1877,(R Z7200 u82 82),Z1877,Z1877⟩,Z3378,Z4806⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4997,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1242,(R Z5760 u127 127),Z1242,Z1242⟩,⟨Z2155,(R Z7456 u82 82),Z2155,Z2155⟩,Z3712⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),Z5263,(R (R (R Z509 u66 66) u73 73) u90 90),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨(R u124 Z1458 124),Z6458,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7782,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R u81 Z4118 81) u127 127)⟩,⟨⟨(R u78 Z807 78),Z5422,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1630,(R Z6950 u83 83),Z1630,Z1630⟩,Z2876,(R (R u81 Z4618 81) u127 127)⟩,⟨⟨Z1106,(R Z5601 u90 90),Z1106,Z1106⟩,⟨Z1956,Z7265,Z1956,Z1956⟩,Z3439,Z4844⟩⟩,⟨⟨⟨Z334,Z5023,Z334,Z334⟩,⟨Z1308,(R Z5801 u127 127),Z1308,Z1308⟩,⟨(R u107 Z2227 107),(R (R Z7567 u85 85) u89 89),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3767⟩,⟨⟨(R Z590 u16 16),(R Z5302 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1519,Z6758,Z1519,Z1519⟩,(R u49 Z2531 49),(R u81 Z4298 81)⟩,⟨⟨(R Z905 u17 17),Z5445,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R Z1674 u128 128),Z7002,(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u124 Z3087 124),Z4740⟩,⟨⟨Z1161,(R (R Z5631 u90 90) u127 127),Z1161,Z1161⟩,⟨Z2022,(R Z7334 u16 16),Z2022,Z2022⟩,Z3503,Z4870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4944,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R Z5686 u127 127),Z1203,Z1203⟩,⟨Z2062,(R (R (R Z7412 u82 82) u85 85) u89 89),Z2062,Z2062⟩,Z3596⟩,⟨⟨(R Z379 u16 16),Z5203,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨(R u107 Z2273 107),Z7644,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3881⟩,⟨⟨(R u78 Z702 78),Z5364,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1583,(R Z6833 u89 89),Z1583,Z1583⟩,(R u126 (R u118 Z2775 118) 126),(R (R u81 Z4422 81) u90 90)⟩,⟨⟨Z1000,Z5481,Z1000,Z1000⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),Z7139,(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,(R u64 Z3274 64),Z4789⟩⟩,⟨⟨⟨Z164,(R Z4965 u127 127),Z164,Z164⟩,⟨Z1228,Z5734,Z1228,Z1228⟩,⟨Z2086,(R (R Z7436 u82 82) u89 89),Z2086,Z2086⟩,Z3660⟩,⟨⟨Z398,(R Z5238 u90 90),Z398,Z398⟩,⟨Z1419,(R Z6366 u83 83),Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R Z7702 u89 89),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u81 Z4054 81)⟩,⟨⟨Z750,Z5392,Z750,Z750⟩,⟨Z1609,Z6910,Z1609,Z1609⟩,(R u64 Z2845 64),(R u81 Z4522 81)⟩,⟨⟨Z1044,(R Z5550 u127 127),Z1044,Z1044⟩,⟨Z1884,(R Z7238 u89 89),Z1884,Z1884⟩,Z3392,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z5003,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1247,Z5768,Z1247,Z1247⟩,⟨Z2178,(R (R Z7492 u83 83) u85 85),Z2178,Z2178⟩,Z3722⟩,⟨⟨(R u43 Z525 43),Z5269,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1467,Z6580,Z1467,Z1467⟩,Z2479,(R u81 Z4206 81)⟩,⟨⟨(R u78 Z816 78),Z5427,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u64 Z1638 64),(R Z6961 u85 85),(R u64 Z1638 64),(R u64 Z1638 64)⟩,Z2885,(R u81 Z4654 81)⟩,⟨⟨(R u118 Z1136 118),(R Z5608 u90 90),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u118 Z1979 118),(R (R Z7297 u16 16) u82 82),(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z3464,Z4851⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5031,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1312,Z5819,Z1312,Z1312⟩,⟨(R u107 Z2232 107),(R Z7571 u85 85),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3794⟩,⟨⟨Z599,Z5328,Z599,Z599⟩,⟨(R u78 Z1553 78),(R (R Z6780 u82 82) u85 85),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2588 49),(R u81 Z4322 81)⟩,⟨⟨Z941,Z5449,Z941,Z941⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7009,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R (R u124 Z3099 124) u128 128),Z4744⟩,⟨⟨Z1165,(R Z5638 u90 90),Z1165,Z1165⟩,⟨Z2044,(R (R Z7351 u16 16) u89 89),Z2044,Z2044⟩,Z3519,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4948,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1212,(R Z5701 u127 127),Z1212,Z1212⟩,⟨Z2066,(R (R Z7417 u82 82) u85 85),Z2066,Z2066⟩,Z3617⟩,⟨⟨Z383,(R Z5209 u90 90),Z383,Z383⟩,⟨Z1385,Z6138,Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z7654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3886⟩,⟨⟨(R u78 Z711 78),Z5373,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1587,Z6850,Z1587,Z1587⟩,Z2795,(R (R u81 Z4438 81) u90 90)⟩,⟨⟨Z1004,Z5490,Z1004,Z1004⟩,⟨Z1853,(R (R Z7177 u16 16) u89 89),Z1853,Z1853⟩,Z3319,Z4795⟩⟩,⟨⟨⟨Z187,(R Z4983 u90 90),Z187,Z187⟩,⟨Z1232,(R Z5742 u127 127),Z1232,Z1232⟩,⟨Z2094,(R Z7444 u82 82),Z2094,Z2094⟩,Z3675⟩,⟨⟨(R u1 Z414 1),(R Z5243 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R Z6410 u85 85),Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z7736,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u81 Z4070 81) u90 90)⟩,⟨⟨Z758,Z5399,Z758,Z758⟩,⟨(R Z1621 u127 127),(R Z6923 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u64 Z2857 64),(R (R u81 Z4550 81) u127 127)⟩,⟨⟨(R Z1068 u17 17),(R Z5576 u127 127),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1888,(R Z7246 u89 89),Z1888,Z1888⟩,Z3399,(R Z4828 u90 90)⟩⟩,⟨⟨⟨Z300,(R Z5011 u127 127),Z300,Z300⟩,⟨Z1251,Z5775,Z1251,Z1251⟩,⟨(R u43 Z2212 43),(R Z7507 u83 83),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3737⟩,⟨⟨(R u107 Z548 107),(R Z5276 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1489,Z6714,Z1489,Z1489⟩,(R u49 Z2490 49),(R u81 Z4234 81)⟩,⟨⟨Z820,(R Z5434 u90 90),Z820,Z820⟩,⟨Z1652,(R Z6971 u89 89),Z1652,Z1652⟩,(R (R Z2968 u60 60) u62 62),(R u81 Z4694 81)⟩,⟨⟨Z1149,(R (R Z5616 u90 90) u127 127),Z1149,Z1149⟩,⟨(R u118 Z1988 118),(R (R Z7310 u16 16) u83 83),(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z3489,Z4859⟩⟩,⟨⟨⟨Z354,Z5038,Z354,Z354⟩,⟨Z1316,Z5839,Z1316,Z1316⟩,⟨(R u107 Z2239 107),(R (R Z7578 u85 85) u89 89),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3818⟩,⟨⟨Z610,Z5333,Z610,Z610⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z6788 u82 82),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,Z2651,(R u81 Z4338 81)⟩,⟨⟨(R Z962 u17 17),Z5456,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1754,(R Z7070 u82 82),Z1754,Z1754⟩,(R (R u124 Z3104 124) u128 128),(R Z4750 u127 127)⟩,⟨⟨Z1182,Z5653,Z1182,Z1182⟩,⟨Z2049,(R Z7363 u16 16),Z2049,Z2049⟩,Z3525,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4954,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,Z5710,Z1216,Z1216⟩,⟨Z2076,(R Z7424 u82 82),Z2076,Z2076⟩,Z3635⟩,⟨⟨Z389,Z5214,Z389,Z389⟩,⟨(R (R Z1408 u83 83) u89 89),Z6226,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u45 Z2309 45),Z7667,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u81 Z3990 81)⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z5378,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1591,Z6863,Z1591,Z1591⟩,Z2811,(R (R (R u81 Z4466 81) u90 90) u127 127)⟩,⟨⟨Z1032,(R Z5498 u127 127),Z1032,Z1032⟩,⟨Z1870,(R Z7192 u82 82),Z1870,Z1870⟩,Z3339,Z4801⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4987 u90 90),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1236,Z5754,Z1236,Z1236⟩,⟨Z2100,(R Z7450 u82 82),Z2100,Z2100⟩,Z3684⟩,⟨⟨Z479,Z5253,Z479,Z479⟩,⟨Z1447,(R Z6426 u85 85),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7770,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u81 Z4094 81)⟩,⟨⟨Z776,(R Z5411 u127 127),Z776,Z776⟩,⟨Z1625,(R Z6936 u82 82),Z1625,Z1625⟩,(R u118 Z2867 118),(R u81 Z4570 81)⟩,⟨⟨Z1098,(R Z5590 u90 90),Z1098,Z1098⟩,⟨Z1913,Z7255,Z1913,Z1913⟩,Z3433,(R Z4833 u90 90)⟩⟩,⟨⟨⟨Z309,Z5015,Z309,Z309⟩,⟨Z1266,Z5789,Z1266,Z1266⟩,⟨(R u43 Z2223 43),(R Z7531 u83 83),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3759⟩,⟨⟨(R Z586 u16 16),Z5288,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1515 u89 89),Z6725,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u49 (R Z2505 u17 17) 49),(R u81 Z4258 81)⟩,⟨⟨Z896,(R Z5438 u90 90),Z896,Z896⟩,⟨Z1659,Z6975,Z1659,Z1659⟩,(R u43 Z3018 43),Z4735⟩,⟨⟨Z1155,(R Z5621 u90 90),Z1155,Z1155⟩,⟨Z2017,(R (R Z7323 u16 16) u85 85),Z2017,Z2017⟩,Z3496,Z4864⟩⟩,⟨⟨⟨Z360,(R Z5046 u127 127),Z360,Z360⟩,⟨Z1320,(R Z5856 u127 127),Z1320,Z1320⟩,⟨(R u43 Z2244 43),(R Z7597 u85 85),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3830⟩,⟨⟨Z616,(R Z5345 u90 90),Z616,Z616⟩,⟨Z1574,(R Z6801 u83 83),Z1574,Z1574⟩,(R u124 Z2671 124),(R (R u81 Z4366 81) u127 127)⟩,⟨⟨Z992,Z5460,Z992,Z992⟩,⟨(R (R Z1778 u97 97) u114 114),(R Z7095 u85 85),(R (R Z1778 u97 97) u114 114),(R (R Z1778 u97 97) u114 114)⟩,(R u126 (R u118 Z3193 118) 126),Z4773⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5662 u127 127),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2053,(R Z7368 u16 16),Z2053,Z2053⟩,Z3553,Z4922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18585 ok18585)
