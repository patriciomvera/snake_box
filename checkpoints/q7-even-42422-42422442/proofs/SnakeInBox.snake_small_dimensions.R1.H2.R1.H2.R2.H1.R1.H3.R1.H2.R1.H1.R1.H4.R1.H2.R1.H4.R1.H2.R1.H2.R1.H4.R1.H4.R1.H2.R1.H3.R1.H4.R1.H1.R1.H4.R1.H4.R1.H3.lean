import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s35070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 9445795942803289505896) (lf 57349)) (node (lf 59926672416805) (lf 109955995140120) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 1153044110086504468) (lf 5167996939) (lf 5167996939)) (node (lf 1974505) (lf 9002947938064399990804) (lf 1974505) (lf 1974505))) (node (node (lf 109960357789828) (lf 3408225) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 954849990743326750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965257) (lf 1153037515701092412) (lf 7583965257) (lf 7583965257)) (node (lf 132507191861423) (lf 8560226089090658467876) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691241495) (lf 131952334995480) (lf 3691241495) (lf 3691241495)) (node (lf 138001528627387) (lf 102258876825652) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843417) (lf 7674638242969750470664) (lf 1843417) (lf 1843417)) (node (lf 16846332147) (lf 9002866885365735079978) (lf 16846332147) (lf 16846332147))) (node (node (lf 15369281669) (lf 1080987068958376032) (lf 15369281669) (lf 15369281669)) (node (lf 4362592317) (lf 1144026463994478656) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 8707709957593427836942) (lf 1925349) (lf 1925349)) (node (lf 115457138711704186634616894) (lf 8707718984583891894322) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1204359) (lf 3195187) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 1080976068271767576) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 1153044111160246308) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9445480653445977653284) (lf 15772246187) (lf 15772246187))) (node (node (lf 112161729888388) (lf 3342701) (lf 112161729888388) (lf 112161729888388)) (node (lf 11216124835161333678124) (lf 837764092986343468) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069898653896) (lf 1153051261945249900) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 6936741474914936373286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550660251) (lf 1080971123556745246) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 113258019799092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 8781496930589865377800) (lf 1826971) (lf 1826971)) (node (lf 134706416615636) (lf 9003083058147849257002) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11208532105) (lf 918821190502694936) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943859833552900) (lf 7600977402648716738632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 6125057704176870785044) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099197104318) (lf 7674728343549600366652) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 61027123601455) (lf 774706000816341022) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465358) (lf 1098994318964588586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 7674638258362913259556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837191354310794) (lf 3187075) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 133053390676130) (lf 1008900882853265452) (lf 133053390676130) (lf 133053390676130)) (node (lf 9003002018649834406036) (lf 6493920521460625080328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926083956785) (lf 8707709970787567370278) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 105014031999119) (lf 123156241842228) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685099180) (lf 116556554731574) (lf 12685099180) (lf 12685099180)) (node (lf 15101305037) (lf 9445777875628221857800) (lf 15101305037) (lf 15101305037)) (node (lf 2007257) (lf 9002857881465015205936) (lf 2007257) (lf 2007257))) (node (node (lf 15637815433) (lf 1144008871808172056) (lf 15637815433) (lf 15637815433)) (node (lf 13893181639) (lf 8855446074954330406990) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 7010528441314304147476) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 9003074060844199149628) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155303) (lf 837756396404949022) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1153044111965552688) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 8707709969688055742500) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 123156241842243) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 918829986595995694) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 9002749773083725561864) (lf 1826967) (lf 1826967)) (node (lf 141303419347153) (lf 9002803834970951778346) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1335331) (lf 113260637044800) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 9371954898024021098554) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345474257) (lf 6936741461720796839950) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889607277) (lf 8781695110963702595632) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 102816082649227) (lf 139646432870424) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455614601) (lf 1004406080123928584) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 7674647256766074994708) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 9002947964452679057476) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 9445831973799331790956) (lf 90119)) (node (lf 97318390292645) (lf 123151745286168) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 1004399484933111844) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 9003074038853966594068) (lf 7449976939) (lf 7449976939))) (node (node (lf 1400971) (lf 3195235) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715618958) (lf 1080950780309930014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595533) (lf 1004417079266902084) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452463) (lf 9445669804630327558180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 10939760664) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 109955995140148) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007709) (lf 9445525674049088651272) (lf 1007709) (lf 1007709)) (node (lf 9224480056519836713138) (lf 8707746001783609655338) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10846928735012479320070) (lf 1144037461594194016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575921) (lf 113258019799104) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 7674728318260832927758) (lf 1925351) (lf 1925351)) (node (lf 141304358985975) (lf 8781532982476628590642) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 113258019799064) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 950356289807319082) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 7010528450110397169700) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301854223) (lf 3285391) (lf 5301854223) (lf 5301854223)) (node (lf 16174686381) (lf 918828887084367916) (lf 16174686381) (lf 16174686381)) (node (lf 1990867) (lf 6051171642093026263048) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 6567833615037838524454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684845205) (lf 107213926957100) (lf 12684845205) (lf 12684845205)) (node (lf 68723839311931) (lf 102258876825654) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 7674701293364533772296) (lf 2056395) (lf 2056395)) (node (lf 2023667) (lf 7010564485504485965872) (lf 2023667) (lf 2023667))) (node (node (lf 15637815463) (lf 86869740339224) (lf 15637815463) (lf 15637815463)) (node (lf 125908377215173) (lf 8855446071655795523656) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 6936714443421567451156) (lf 7315693605) (lf 7315693605)) (node (lf 70927023841393) (lf 9002893916859104002108) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 61026049810471) (lf 783713200071098398) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 846773493344731184) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 9002803831672416895012) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288457225) (lf 3416479) (lf 3288457225) (lf 3288457225)) (node (lf 33538661834789) (lf 837765192095268910) (lf 33538661834789) (lf 33538661834789)) (node (lf 581655) (lf 9002677715489687502856) (lf 581655) (lf 581655)) (node (lf 132507192107241) (lf 7674728331454972461094) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552427150) (lf 10939269174) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356244511) (lf 900822184887844922) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810637) (lf 9445831918823750402056) (lf 1810637) (lf 1810637)) (node (lf 1153056760913527000) (lf 8781505959779352690736) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 32438747504683) (lf 927837185984806936) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 9371954912317672259668) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 8707628896098669903892) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 900806791725056030) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465229) (lf 1099000916571226162) (lf 5436465229) (lf 5436465229)) (node (lf 110620845065368920025317422) (lf 7231979450987862016036) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 107213926793240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 1080959575597252654) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002143725928598) (lf 9445480638052814864392) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419314353) (lf 8707664936990316838954) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 417827) (lf 123151745310784) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 918844280247222336) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564942040) (lf 6567833601843698991118) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889492541) (lf 9003074054247129382960) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8633913991695816810658) (lf 112155286749208) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128107668906181) (lf 1062972116733624328) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353597059760200) (lf 9445534687845413175316) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3522841) (lf 9445795923012080205892) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 548875) (lf 548875)) (node (lf 11611234469) (lf 918844280247222296) (lf 11611234469) (lf 11611234469)) (node (lf 59929625468997) (lf 1004406082002976804) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 6272640672762163413028) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 837764092583641132) (lf 3288719405) (lf 3288719405)) (node (lf 123709085556937) (lf 1044957723055947856) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017710) (lf 9445777891021384646692) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269787) (lf 139651063988248) (lf 1269787) (lf 1269787)) (node (lf 138001528610987) (lf 123151745286196) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 8707664918298619166728) (lf 1007643) (lf 1007643)) (node (lf 64329148440629) (lf 8781587021274110623786) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88859811120685952352403462) (lf 1144046259834699888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 116556554731584) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9445669792535699652622) (lf 1990891) (lf 1990891)) (node (lf 141304358953151) (lf 9445831941913494585394) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 116556554731544) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 1004406082405629994) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 8707628904894762926116) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 3457393) (lf 113811198697611) (lf 113811198697611)) (node (lf 63225610018867) (lf 1080958476085624876) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762974726248130400632900) (lf 7674485120582419595272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 9445525690541763067942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832607381) (lf 107213927448620) (lf 14832607381) (lf 14832607381)) (node (lf 35738221977645) (lf 112155286831158) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 9002812845468741419056) (lf 17114783975) (lf 17114783975))) (node (node (lf 1450149) (lf 94561624227864) (lf 1450149) (lf 1450149)) (node (lf 125907840311429) (lf 1144024264971616328) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 8707601874500905631764) (lf 15906709733) (lf 15906709733)) (node (lf 70927023743041) (lf 8781587031169715273788) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 34637770711055) (lf 783713204902936606) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 1004417077924724784) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152620) (lf 7674647265562168016932) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219407) (lf 3539325) (lf 5436219407) (lf 5436219407)) (node (lf 64324987412517) (lf 95661807026222) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 6567779555349635563528) (lf 1827033) (lf 1827033)) (node (lf 132507192074449) (lf 6567833617236861780010) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6509813785) (lf 102265520652346) (lf 6509813785) (lf 6509813785)) (node (lf 69823350956087) (lf 1008908577555349562) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 6272631653468280750094) (lf 778271) (lf 778271)) (node (lf 8523833459) (lf 8707746005082144538672) (lf 8523833459) (lf 8523833459))) (node (node (lf 90068884478223274941366282) (lf 95665833492504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 9372026976508780085344) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 6936768486617095995412) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 9445669818923978719294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1008893184392560670) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965263) (lf 950373883201585212) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 8781505953182282924068) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981059645083369476) (lf 13086670872) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064487979) (lf 927837189072076846) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 7674611221371986198536) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464107210014896) (lf 7674692304856976687146) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1466531) (lf 10939760704) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 1080973869248479296) (lf 140200551866527) (lf 140200551866527)) (node (lf 876645) (lf 9002803819577788989454) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 7010609522600271380530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1417261) (lf 8321941528) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 950373880114577422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145191) (lf 8560136008302017871892) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 8781695128555888640080) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 15906218155) (lf 109959484866584) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504266) (lf 1062972118612672548) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 7231871364596804927524) (lf 16846282987) (lf 16846282987))) (node (node (lf 1679499) (lf 3178861) (lf 1679499) (lf 1679499)) (node (lf 4362477613) (lf 94566321913900) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 1153049062921994344) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372022478413690945710) (lf 9003083054849314373668) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269899) (lf 107212987432990) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029098) (lf 1008916274136809524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056413) (lf 7231970428395444469768) (lf 2056413) (lf 2056413)) (node (lf 112434676543674628493180980) (lf 9445777894319919530026) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 127005338427527) (lf 86864908501016) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 1144037459110920256) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8781713106670514438158) (lf 1990819) (lf 1990819)) (node (lf 140204578824383) (lf 8707718990081450033212) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630585349) (lf 3195197) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994343) (lf 1144037459110920216) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 1044951123436044330) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 6567833613938326896676) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113811198828687) (lf 3228021) (lf 113811198828687) (lf 113811198828687)) (node (lf 92487031301390908245950482) (lf 8265060173910305767468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307415701) (lf 9002650693891923230728) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 7010609516003201613862) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4228112399) (lf 1080971124630487086) (lf 4228112399) (lf 4228112399)) (node (lf 11658630518499585720364) (lf 131948912050230) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241820749) (lf 8781587002582412951560) (lf 6241820749) (lf 6241820749)) (node (lf 2023657) (lf 7674692308155511570480) (lf 2023657) (lf 2023657))) (node (node (lf 1908901) (lf 927836086473162776) (lf 1908901) (lf 1908901)) (node (lf 8412670170696942895236) (lf 1008918475039309900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 6567788569145960087572) (lf 16443613413) (lf 16443613413)) (node (lf 70926889394241) (lf 8781695117560772362300) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1543577607) (lf 1543577607)) (node (lf 97318524510375) (lf 1008893184392462366) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 1062972119417978928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994217999302828) (lf 7010609514903689986084) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 663601) (lf 3441023) (lf 663601) (lf 663601)) (node (lf 64325524299797) (lf 8264979110216524578862) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 7674584199774221926408) (lf 2023635) (lf 2023635)) (node (lf 132507191877809) (lf 7674638261661448142890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 532505) (lf 1144016570873266234) (lf 532505) (lf 532505)) (node (lf 34638576148527) (lf 900822188377571386) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 8707601871202370748430) (lf 1826975) (lf 1826975)) (node (lf 17114816699) (lf 8781587024572645507120) (lf 17114816699) (lf 17114816699))) (node (node (lf 96218878664843) (lf 109955995041816) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135164195684672269221896) (lf 950352988990685192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 9002803822876323872788) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 8781713133058793504830) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3408215) (lf 4899151881) (lf 4899151881)) (node (lf 105015105872015) (lf 8265060166213724373022) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1062972120223285308) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 8560172045895129923620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 116558232961156) (lf 113262784528408) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 9371954891426951331886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 9445498652451324379144) (lf 15101272277) (lf 15101272277)) (node (lf 9445818463007429755056) (lf 9002857878166480322602) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10773348927598900822020) (lf 1144027565989544014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 139650796044446) (lf 954875276826345536) (lf 139650796044446) (lf 139650796044446)) (node (lf 942187) (lf 7010609502809062080526) (lf 942187) (lf 942187)) (node (lf 114852675792886373586534460) (lf 9002857882564526833714) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33538124898341) (lf 1008908577555300376) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 950356288330924052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 9002866873271107174420) (lf 16175145189) (lf 16175145189)) (node (lf 3326245) (lf 9445795929609149972560) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 9445804950002544263272) (lf 90117)) (node (lf 59927477755949) (lf 112155286831128) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 950352990869733412) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 9445669795834234535956) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651750) (lf 9371900839435329765406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7584096337) (lf 1153024867290570812) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485263) (lf 8707800041680603316260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546515) (lf 131948912074776) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648939) (lf 1008908577555300404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777865) (lf 8560081958509419560968) (lf 1777865) (lf 1777865)) (node (lf 16443662515) (lf 9445588743135569625130) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026915284114751620) (lf 123156242071648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 70922862583869) (lf 954876376337989696) (lf 70922862583869) (lf 70922862583869)) (node (lf 1990885) (lf 8781496933888400261134) (lf 1990885) (lf 1990885)) (node (lf 115457138711704186097745982) (lf 9002866889763781591090) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335431) (lf 3227955) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 112158508154904) (lf 15906250925) (lf 15906250925)) (node (lf 13758980293) (lf 950352991003951142) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 6494019616045590200356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 8264979109117012951084) (lf 11879702701) (lf 11879702701)) (node (lf 696403) (lf 1153052361456877678) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 8707628905994274553894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550627475) (lf 107212987924510) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1008922871206674484) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 9002857859474782650376) (lf 1728715) (lf 1728715)) (node (lf 8523800691) (lf 9445804915917683802154) (lf 8523800691) (lf 8523800691))) (node (node (lf 15637733541) (lf 927828389891653656) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 8265060189303468556360) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 6272631656766815633428) (lf 7047258181) (lf 7047258181)) (node (lf 9445881518900173848766) (lf 8560172059089269456956) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 774706001621647390) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 1153037514493132842) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 8560081973902582349860) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927837191354310790) (lf 3219847) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 133052920774802) (lf 9371954890327439704108) (lf 133052920774802) (lf 133052920774802)) (node (lf 9003002017000365523092) (lf 6567707497755597504520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225898279995991998988336) (lf 8781496947082539794470) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 999886538786652302) (lf 123151745310772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 123153624596534) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 9003074032256896827400) (lf 1843421) (lf 1843421)) (node (lf 2105577) (lf 9445579739234849751088) (lf 2105577) (lf 2105577))) (node (node (lf 1908873) (lf 95661001654296) (lf 1908873) (lf 1908873)) (node (lf 15503794375) (lf 1144027563506499662) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 7231889370199221420052) (lf 15369543845) (lf 15369543845)) (node (lf 141304291786976) (lf 9445795918614033694780) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 8264979101420431556638) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 1004406082942500914) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 8781496945983028166692) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 89620801110040) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 927837185984954414) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 9445471630853560107016) (lf 2023623) (lf 2023623)) (node (lf 141303419347121) (lf 9445525692740786323498) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 303139) (lf 113262784528448) (lf 303139) (lf 303139)) (node (lf 69823216705567) (lf 1080966173472718906) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 7674611224670521081870) (lf 141302345441489) (lf 141302345441489)) (node (lf 70926889607229) (lf 9003056039848619868208) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 129205167055019) (lf 102258474139672) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 8560090972305744085012) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408153) (lf 9445669822222513602628) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 11879686315) (lf 131948912050200) (lf 11879686315) (lf 11879686315)) (node (lf 8634004080183119200394) (lf 950357388916310052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 9445795896623801139220) (lf 7315742763) (lf 7315742763))) (node (node (lf 1663115) (lf 3228003) (lf 1663115) (lf 1663115)) (node (lf 8781505959233624260750) (lf 9372026940224896368670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573321) (lf 1062965523690389572) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407143362735) (lf 8707908128071660404772) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1677893641) (lf 8322048024) (lf 1677893641) (lf 1677893641)) (node (lf 138001394393259) (lf 112155286831156) (lf 138001394393259) (lf 138001394393259)) (node (lf 761883) (lf 6936777487219280986120) (lf 761883) (lf 761883)) (node (lf 2007157) (lf 9445615764733333897258) (lf 2007157) (lf 2007157))) (node (node (lf 10847144912193109418018) (lf 1144037463741677664) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8657575997) (lf 1144027563506122816) (lf 8657575997) (lf 8657575997)) (node (lf 1990887) (lf 8560226076996030562318) (lf 1990887) (lf 1990887)) (node (lf 141304358985967) (lf 9002947954557074407474) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 15906349229) (lf 1144027563506122776) (lf 15906349229) (lf 15906349229)) (node (lf 14027432133) (lf 1004399485335765034) (lf 14027432133) (lf 14027432133)) (node (lf 68726792478765) (lf 7231889378995314442276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301985295) (lf 3342703) (lf 5301985295) (lf 5301985295)) (node (lf 131953275027628) (lf 927836086473326636) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728659) (lf 6124958618387998687240) (lf 1728659) (lf 1728659)) (node (lf 70926084202545) (lf 6936768496512700645414) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1548443) (lf 1008900885470511148) (lf 1548443) (lf 1548443)) (node (lf 33539064504365) (lf 1008908577555300406) (lf 33539064504365) (lf 33539064504365)) (node (lf 1663131) (lf 8560145008904202862600) (lf 1663131) (lf 1663131)) (node (lf 2089207) (lf 7674647272159237783600) (lf 2089207) (lf 2089207))) (node (node (lf 1368201) (lf 1144001175226662936) (lf 1368201) (lf 1368201)) (node (lf 117111478853765) (lf 1008916276016054344) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 7010501419716539875348) (lf 7852564549) (lf 7852564549)) (node (lf 70927023841377) (lf 9445615774628938547260) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 34637770743823) (lf 783713200205316126) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 1004406082808283184) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 9445525689442251440164) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435940873) (lf 3441021) (lf 5435940873) (lf 5435940873)) (node (lf 33538661834773) (lf 95661807009838) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 9445399573259522048008) (lf 974871) (lf 974871)) (node (lf 141303419363565) (lf 9445615762534310641702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8191210140077751713934) (lf 13086752822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956091) (lf 918836583665762362) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 6567707501054132387854) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 9445588746434104508464) (lf 2056315) (lf 2056315))) (node (node (lf 32438613270539) (lf 954858784151683096) (lf 32438613270539) (lf 32438613270539)) (node (lf 15503777927) (lf 1080980467123880020) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 8781415872393642328084) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8560172060188781084734) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 918821190502973470) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 1153037515030003762) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567638062) (lf 7674701308757696561188) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1220629) (lf 107214061027352) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 95665833639982) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (node (lf 132506789224625) (lf 9445534699940041080874) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 123158389325888) (lf 1351843) (lf 1351843)) (node (lf 69823216607263) (lf 927851479636181056) (lf 69823216607263) (lf 69823216607263)) (node (lf 1153045214564942032) (lf 6936768483318561112078) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889361469) (lf 9445795912016963928112) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8633859947400709554314) (lf 113254932594712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1099000913752653832) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800392) (lf 7010609506107596963860) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3359007) (lf 9445804930211334963268) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 927851479636181016) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 950367284521107492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 6567788577942053109796) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3228009) (lf 11476885643) (lf 11476885643)) (node (lf 4362477615) (lf 94562295382060) (lf 4362477615) (lf 4362477615)) (node (lf 132505178579145) (lf 1062977069569114216) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855513644349823500462) (lf 8781713118765142343716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3959676955) (lf 878296495940796446) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 131948912050228) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827037) (lf 9002812823478508863496) (lf 1827037) (lf 1827037)) (node (lf 68727329300533) (lf 9445669807928862441514) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745419399) (lf 139651063988348) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 1144030862041055296) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8707908115977032499214) (lf 1925315) (lf 1925315)) (node (lf 141304358887615) (lf 7231979464182001549372) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 34637904994347) (lf 1144030862041055256) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832738501) (lf 950363986388828202) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 8781415881189735350308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (node (lf 63225878454323) (lf 94566322012204) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762089264516544363790356) (lf 8559928836122088685576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 6936777503711955402790) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1810621) (lf 95668450885678) (lf 1810621) (lf 1810621)) (node (lf 68723839311925) (lf 113254932676662) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321749) (lf 9445615746041636225032) (lf 6510321749) (lf 6510321749)) (node (lf 17249001717) (lf 9445534703238575964208) (lf 17249001717) (lf 17249001717))) (node (node (lf 11879620745) (lf 94562295316504) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167502018) (lf 8265069198701746569292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (node (lf 70927023611969) (lf 9002947960054632546364) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585063) (lf 9371729702649489375262) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717199) (lf 1044951123838697520) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 8707664933691781955620) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 401417) (lf 3359103) (lf 401417) (lf 401417)) (node (lf 64324987412501) (lf 1008901980485500974) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 6936714436824497684488) (lf 1777863) (lf 1777863)) (node (lf 132507192074417) (lf 6936768498711723900970) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 532511) (lf 107214866481210) (lf 532511) (lf 532511)) (node (lf 35738356146207) (lf 1080966172667019322) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843423) (lf 6493992582353198022670) (lf 1843423) (lf 1843423)) (node (lf 8523833403) (lf 9445615768031868780592) (lf 8523833403) (lf 8523833403))) (node (node (lf 90068884532266470469812234) (lf 1144009971319816216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 1144037459111149664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 7010555462912068419604) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 8707908142365311565886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 105015105904783) (lf 1080950779504230430) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750395977) (lf 1044951124644003900) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 9002866882067200196644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981059645284720644) (lf 10939269144) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576115755) (lf 8265096203806836424750) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 8560054936911655288840) (lf 6510288969) (lf 6510288969)) (node (lf 8892402629997261095088) (lf 8560136020396645777450) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10773132750418740527108) (lf 13087244352) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200551768223) (lf 109959484866624) (lf 140200551768223) (lf 140200551768223)) (node (lf 942181) (lf 9445525677347623534606) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 7674692309255023198258) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26941055131685) (lf 139646432886808) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 1004417075643023374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 8707709960891962720276) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 9445777915210640457808) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 1144024264971190296) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504260) (lf 1098994318561935396) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 7674593222366639472676) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417349) (lf 3195245) (lf 1417349) (lf 1417349)) (node (lf 62126769446957) (lf 94562295398444) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118984) (lf 1071986467847127148) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974385) (lf 9445804912619148918820) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 918841536971112478) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029082) (lf 109959484866612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810587) (lf 7674692286165279014920) (lf 1810587) (lf 1810587)) (node (lf 13724936101521842143284) (lf 8781713122063677227050) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1035923583015338118) (lf 86865042718744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 131949717749824) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 9003074035555431710734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 8781505966376422457404) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 131949717749784) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1062965521945559082) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 6936768495413189017636) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 783713206178758790) (lf 3277173) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 92487031319405306755432466) (lf 8265096202707324796972) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470204565) (lf 9445372551661757775880) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084153425) (lf 7231970444888118886438) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 86441664369572064459407374) (lf 95668451377198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899919687724) (lf 8322023478) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8389369941) (lf 9002947931467330224136) (lf 8389369941) (lf 8389369941)) (node (lf 2105589) (lf 8560136023695180660784) (lf 2105589) (lf 2105589))) (node (node (lf 15637717129) (lf 1008900880973791256) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 9371954907919625748556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 6936723450620822208532) (lf 15906676933) (lf 15906676933)) (node (lf 70926084087873) (lf 9003056046445689634876) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155307) (lf 837756396002263070) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125297806) (lf 1071972721602969648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 7231970443788607258660) (lf 1957999) (lf 1957999))) (node (node (lf 1225023082331226120) (lf 3473791) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 64324987297813) (lf 837765196524503086) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 8560027915313891016712) (lf 1728663) (lf 1728663)) (node (lf 141303419347177) (lf 8560081977201117233194) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 794649) (lf 109962102112320) (lf 794649) (lf 794649)) (node (lf 34638576148511) (lf 927843786141843514) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 8781388847497343172622) (lf 1843297) (lf 1843297)) (node (lf 16846315707) (lf 9002947953457562779696) (lf 16846315707) (lf 16846315707))) (node (node (lf 129204361732267) (lf 123151745187864) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 950356287525617672) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 9445525680646158417940) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 9003083069142965534782) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205143286557491204) (lf 3490135) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458746023) (lf 9371864810638310735902) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 1071972722408276028) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 8707745998485074772004) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 123156241842200) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 1080959576402952238) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 6936768480020026228744) (lf 14564368585) (lf 14564368585)) (node (lf 1990771) (lf 9445579735936314867754) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414894044026257412) (lf 1008922875703066708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019321196232862) (lf 1008918473160097856) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 876611) (lf 7231970431693979353102) (lf 876611) (lf 876611)) (node (lf 2089087) (lf 9445579740334361378866) (lf 2089087) (lf 2089087))) (node (node (lf 59926403964965) (lf 1080966172666970136) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 950367283447365652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 9445588731040941719572) (lf 15638241481) (lf 15638241481)) (node (lf 3162407) (lf 9445804936808404729936) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 9445831971600308535400) (lf 155653)) (node (lf 59927477723173) (lf 113254932676632) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 1004396186398179364) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 9003056024455457079316) (lf 1908937) (lf 1908937))) (node (node (lf 1171595) (lf 3514795) (lf 1171595) (lf 1171595)) (node (lf 8781442908838841073806) (lf 8855446048566051340318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858317001) (lf 1153044112770859068) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485231) (lf 8781587017975575740452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 131954482479128) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648923) (lf 1080966172666970164) (lf 103916399648923) (lf 103916399648923)) (node (lf 761939) (lf 8707655911099364409352) (lf 761939) (lf 761939)) (node (lf 16577880243) (lf 7674728333653995716650) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368103) (lf 123153624596547) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 1008919572671742016) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 9445579720543152078862) (lf 1876163) (lf 1876163)) (node (lf 115457138711701987074490430) (lf 9445588747533616136242) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 1144026463994478616) (lf 12684992677) (lf 12684992677)) (node (lf 15906480331) (lf 1004399485067329574) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 6567806592340562624548) (lf 1941613) (lf 1941613))) (node (node (lf 2080497671) (lf 3211631) (lf 2080497671) (lf 2080497671)) (node (lf 132503030849709) (lf 837764097012875308) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745107) (lf 1153055659186454644) (lf 1745107) (lf 1745107)) (node (lf 70926084202601) (lf 9002776811174164250662) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550627467) (lf 1144021518340046878) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 123153624596532) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056403) (lf 9445579717244617195528) (lf 2056403) (lf 2056403)) (node (lf 8523800631) (lf 9445831937515448074282) (lf 8523800631) (lf 8523800631))) (node (node (lf 1450151) (lf 1008893184392282136) (lf 1450151) (lf 1450151)) (node (lf 125907840344261) (lf 8855355999663247949896) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 6493992585651732906004) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 8707746011679214305340) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 8264916051025648255006) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300615) (lf 846773492539424816) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307900154029) (lf 8707655926492527198244) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1089973376418857106) (lf 1080958476891324460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 6936642379230459625480) (lf 974937) (lf 974937)) (node (lf 111225898279995991730552880) (lf 9002857875967457067046) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 999903581552459926) (lf 139648916504628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244535) (lf 1144037459110920246) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 9445795890026731372552) (lf 14832804045) (lf 14832804045)) (node (lf 2105561) (lf 8560145030894435418160) (lf 2105561) (lf 2105561))) (node (node (lf 1044931881714614408) (lf 95661135872024) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490512007) (lf 8855446078252865290324) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 7674611227969055965204) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162371) (lf 9445804925813288452156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 8855274911780210950174) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 950367285460631602) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834702) (lf 9002857874867945439268) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013723795) (lf 107212987154456) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 954858784151830574) (lf 65425170161703) (lf 65425170161703)) (node (lf 1630359) (lf 6936723444023752441864) (lf 1630359) (lf 1630359)) (node (lf 132507057660081) (lf 6936777505910978658346) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 123151745286179) (lf 319523) (lf 319523)) (node (lf 34638307647519) (lf 9372026955618059157562) (lf 34638307647519) (lf 34638307647519)) (node (lf 9445746397716005191888) (lf 8707628892800135020558) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70926889558125) (lf 9445777897618454413360) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 129205167022219) (lf 4295409688) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107132035269) (lf 1004417075240370184) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551800420) (lf 8707664924895688933396) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424537) (lf 8707908145663846449220) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 548871) (lf 548871)) (node (lf 130304007577771) (lf 8322023448) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 1004400584444756004) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 9445804903823055896596) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1144001175227432990) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1098994320709419076) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773255855) (lf 8781695104366632828964) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5972893717) (lf 13087244312) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276715) (lf 113254932676660) (lf 105015911276715) (lf 105015911276715)) (node (lf 680011) (lf 7231925392399170682888) (lf 680011) (lf 680011)) (node (lf 68727329415253) (lf 8560226092389193351210) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10847144907794593103878) (lf 131952335093872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8657575985) (lf 1008922871206674496) (lf 8657575985) (lf 8657575985)) (node (lf 1892547) (lf 8707800029585975410702) (lf 1892547) (lf 1892547)) (node (lf 141304358985919) (lf 9003074055346641010738) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1008922871206674456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832771277) (lf 950357389318963242) (lf 14832771277) (lf 14832771277)) (node (lf 59930564993069) (lf 7674611236765148987428) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96217938911371) (lf 3375473) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 6936615357632695353352) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 7674638259462424887334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1548437) (lf 1008913530458210348) (lf 1548437) (lf 1548437)) (node (lf 68723570860085) (lf 1144016568389681206) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056347) (lf 8707718961494147710984) (lf 2056347) (lf 2056347)) (node (lf 2023655) (lf 8560090987698906873904) (lf 2023655) (lf 2023655))) (node (node (lf 1908903) (lf 783720896249823256) (lf 1908903) (lf 1908903)) (node (lf 125907571875973) (lf 9371954905720602493000) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 7674584206371291693076) (lf 7852564517) (lf 7852564517)) (node (lf 70927023841345) (lf 8560226102284798001212) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 61027123585067) (lf 6862972508620426952734) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858267791) (lf 950367285326413872) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307497500845) (lf 6936777502612443775012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 401423) (lf 3473789) (lf 401423) (lf 401423)) (node (lf 64325524299827) (lf 1080959575597154350) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038938879508502) (lf 6272631650169745866760) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107217) (lf 9445777892120896274470) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253977) (lf 123156241842230) (lf 253977) (lf 253977)) (node (lf 35738356211759) (lf 927843783054721082) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 9445399576558056931342) (lf 778319) (lf 778319)) (node (lf 8523849851) (lf 7674728336952530599984) (lf 8523849851) (lf 8523849851))) (node (node (lf 90067113590792198824411146) (lf 1008901980485435416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 1144030862041382996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 9445498659048394145812) (lf 7449927719) (lf 7449927719)) (node (lf 3252619) (lf 8560226103384309628990) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904807) (lf 927828389891932190) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465225) (lf 1153044112099770418) (lf 5436465225) (lf 5436465225)) (node (lf 110621361578709332299202606) (lf 8560145024297365651492) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 10939170840) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638710399027) (lf 1144009971319963694) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 6936741458422261956616) (lf 6510288981) (lf 6510288981)) (node (lf 141303419117745) (lf 7010609518202224869418) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368227) (lf 131952334995520) (lf 1368227) (lf 1368227)) (node (lf 105015911243935) (lf 954873077803057216) (lf 105015911243935) (lf 105015911243935)) (node (lf 1153045214564909264) (lf 7674638246268285353998) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 68727329366077) (lf 9445804919216218685488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8633913990596238000266) (lf 123151745204248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 950352989393338382) (lf 128107668971721) (lf 128107668971721)) (node (lf 1621357445551784008) (lf 7231970434992514236436) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3473695) (lf 9445831951809099235396) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 12684992683) (lf 1008916274136809496) (lf 12684992683) (lf 12684992683)) (node (lf 12249052440094493458500) (lf 1044951123033391140) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 6936723459416915230756) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 1008900880973856812) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353741) (lf 1071984268823871592) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762365821102) (lf 9003074047650059616292) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302683) (lf 878304192522305566) (lf 1302683) (lf 1302683)) (node (lf 138001260109995) (lf 8322023476) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 9445534681248343408648) (lf 1810643) (lf 1810643)) (node (lf 68727329169461) (lf 8707908131370195288106) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15503581351) (lf 774706000279355416) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 1080987063388209216) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8781695092272004923406) (lf 1925283) (lf 1925283)) (node (lf 140204578889967) (lf 7674701321951836094524) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349391) (lf 1080987063388209176) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906480325) (lf 950367284923760682) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 9002776810074652622884) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 3506545) (lf 113810124955783) (lf 113810124955783)) (node (lf 92484965266054652776169490) (lf 1144008871808335916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 8707502788712033533960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186193) (lf 9002812839971183280166) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 120958896783508) (lf 107214061174830) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723839311917) (lf 116553870213174) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321741) (lf 8560226073697495678984) (lf 6510321741) (lf 6510321741)) (node (lf 2023669) (lf 7010609521500759752752) (lf 2023669) (lf 2023669))) (node (node (lf 15637815461) (lf 900814488306286616) (lf 15637815461) (lf 15637815461)) (node (lf 7822338331541218279556) (lf 8855365009061525962828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9445471637450629873684) (lf 15638241477) (lf 15638241477)) (node (lf 70926889525345) (lf 9445669817824467091516) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 86865042898974) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 1044957720908464176) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218401956012) (lf 9002812838871671652388) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 663561) (lf 3383707) (lf 663561) (lf 663561)) (node (lf 33538661720085) (lf 1144009971319881774) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 7010501413119470108680) (lf 1777815) (lf 1777815)) (node (lf 141303419363537) (lf 7010555475006696325162) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 794655) (lf 1008908582051905594) (lf 794655) (lf 794655)) (node (lf 69823350956079) (lf 102262903406650) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 6936714440123032567822) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 8560226095687728234544) (lf 17114816755) (lf 17114816755))) (node (node (lf 90068884532267569981440010) (lf 102258474123288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 1144046255204171888) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7674638249566820237332) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 8781695118660283990078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020807) (lf 3539285) (lf 4899020807) (lf 4899020807)) (node (lf 131404458746027) (lf 86869740617758) (lf 131404458746027) (lf 131404458746027)) (node (lf 62127843418185) (lf 1044957721713770556) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 9445588739837034741796) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408787) (lf 13086752792) (lf 14295408787) (lf 14295408787)) (node (lf 94902964506261946789871642) (lf 8855446057362144362542) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288921) (lf 8707628889501600137224) (lf 6510288921) (lf 6510288921)) (node (lf 9445818464107209818288) (lf 8707709972986590625834) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10773348927599370608674) (lf 139648916504640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 105015844126878) (lf 1144024264971190336) (lf 105015844126878) (lf 105015844126878)) (node (lf 876647) (lf 8781451897892126474254) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 8707709977384637136946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33538393350187) (lf 102258876825624) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 950349691261059092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908967) (lf 9002857866071852417044) (lf 1908967) (lf 1908967)) (node (lf 3260709) (lf 8781713142954398154832) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 954875276826345496) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1099000915631702052) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 1679493) (lf 3244397) (lf 1679493) (lf 1679493)) (node (lf 7583703085) (lf 1008900880973873196) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670284) (lf 1099008065611399276) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946281) (lf 9445831934216913190948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 954870333990141982) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150619963546) (lf 1008918473160097844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827019) (lf 8560136001704948105224) (lf 1827019) (lf 1827019)) (node (lf 16443662549) (lf 9003074050948594499626) (lf 16443662549) (lf 16443662549))) (node (node (lf 11879637157) (lf 837756396002066456) (lf 11879637157) (lf 11879637157)) (node (lf 97926681079912863791333380) (lf 1144046255204073536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 9445795893325266255886) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 9002866895261339729980) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 1144046255204073496) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 1062972119015325738) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 7010555471708161441828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213598867) (lf 8855392013067104190508) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 6051198663690790535176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084153393) (lf 7674692302657953431590) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 87421577519247) (lf 107214061666350) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900734477227950124) (lf 139646432968758) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8389369933) (lf 9445669789237164769288) (lf 8389369933) (lf 8389369933)) (node (lf 16443580633) (lf 8707709976285125509168) (lf 16443580633) (lf 16443580633))) (node (node (lf 1450121) (lf 1080958476085461016) (lf 1450121) (lf 1450121)) (node (lf 1630279) (lf 1080976069077368908) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9002758786880050085908) (lf 15906676901) (lf 15906676901)) (node (lf 17249067249) (lf 9445777904215524180028) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510351) (lf 86865714003998) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 1098994319367241776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 7674692301558441803812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 11363464594523139899412) (lf 9371783754641110941742) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827015) (lf 8707601867903835865096) (lf 1827015) (lf 1827015)) (node (lf 132507057856721) (lf 8707655929791062081578) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6510092313) (lf 112161125400640) (lf 6510092313) (lf 6510092313)) (node (lf 69823216705591) (lf 8855446063959214129210) (lf 69823216705591) (lf 69823216705591)) (node (lf 8657838161) (lf 9445471634152094990350) (lf 8657838161) (lf 8657838161)) (node (lf 16846250171) (lf 9445669811227397324848) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815948431499) (lf 131948911951896) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 1004399483054063624) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 9445804926912800079934) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490004103) (lf 3318163) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 927828392979054622) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 1099000917242314812) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 8781532974780047196196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 123158389325848) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559979) (lf 1144009971320455214) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777877) (lf 7010555456314998652936) (lf 1777877) (lf 1777877)) (node (lf 7852679219) (lf 7674701312056231444522) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611185285) (lf 1008922871206674499) (lf 11611185285) (lf 11611185285)) (node (lf 139650795946142) (lf 1080976068271767616) (lf 139650795946142) (lf 139650795946142)) (node (lf 106994141370981130044981282) (lf 7674692289463813898254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023726655) (lf 7674701316454277955634) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 59927477723179) (lf 102262903357464) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 1062965520469164052) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 9445615752638705991700) (lf 1908965) (lf 1908965)) (node (lf 3211559) (lf 9445831958406169002064) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 9445804952201567518828) (lf 548869)) (node (lf 11068532865974057410602) (lf 116553870213144) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15772278987) (lf 950356289404665892) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 9445777882225291624468) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3162467) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651726) (lf 1008893186271871006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573325) (lf 950373883738456132) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 9002947946860493013028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86871553228934) (lf 8321785880) (lf 86871553228934) (lf 86871553228934)) (node (lf 138001394393267) (lf 102262903357492) (lf 138001394393267) (lf 138001394393267)) (node (lf 761931) (lf 9002803816279254106120) (lf 761931) (lf 761931)) (node (lf 16846315699) (lf 8560172049193664806954) (lf 16846315699) (lf 16846315699))) (node (node (lf 56628540203047) (lf 123158389555296) (lf 56628540203047) (lf 56628540203047)) (node (lf 70922862583857) (lf 1080977167783411776) (lf 70922862583857) (lf 70922862583857)) (node (lf 1876131) (lf 8781505941087655018510) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 7674728338052042227762) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 1008919572671741976) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 1004406082137194534) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930667) (lf 6936741473815424745508) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154370575) (lf 3244399) (lf 3154370575) (lf 3154370575)) (node (lf 16174686383) (lf 900814488306450476) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 1153055659991761012) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 9445498668943998795814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269909) (lf 94568939257900) (lf 1269909) (lf 1269909)) (node (lf 35738222026797) (lf 139646433460276) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 7231979435594699227144) (lf 1728667) (lf 1728667)) (node (lf 7986798647) (lf 6936777509209513541680) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879637129) (lf 1080950779503951896) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 8855365006862502707272) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 6567779561946705330196) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 8781532987974186729532) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 774706005648179230) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 950362887279837232) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 8781442902787499622436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 122889) (lf 3391869) (lf 122889) (lf 122889)) (node (lf 1089973376418857106) (lf 1144008871808827436) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974919) (lf 7674512142180183867400) (lf 974919) (lf 974919)) (node (lf 111225898279994892218925104) (lf 9445579733737291612198) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 999903581552459918) (lf 102265520603190) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244527) (lf 139646433460278) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 9445804897225986129928) (lf 1810645) (lf 1810645)) (node (lf 1908953) (lf 8707718983484380266544) (lf 1908953) (lf 1908953))) (node (node (lf 1400875) (lf 95661806960664) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 1008922873085821012) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 8560054943508725055508) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 9445831947411052724284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 9371783745845017919518) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1062965522482430002) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834670) (lf 9445579732637779984420) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013756563) (lf 94568939094040) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1008901980485582894) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (node (lf 141303419314385) (lf 7231925411090868355114) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 123156241842240) (lf 352291) (lf 352291)) (node (lf 69823216672815) (lf 1144016568390221882) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764496) (lf 9445498655749859262478) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70926889558077) (lf 8781713125362212110384) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6862972516324592599178) (lf 109955995058200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 1062965519663857672) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 9002812830075578630164) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490073) (lf 9003056050843736145988) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 139646432968728) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 950362886474530852) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 9445831925420820168724) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 783720896652492844) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353743) (lf 1044951125986181200) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 9003056033251550101540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 139648916504600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 116553870213172) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 7674647250169005228040) (lf 1007691) (lf 1007691)) (node (lf 68727329415221) (lf 8707800044979138199594) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10847144912192639614982) (lf 131954482577520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806492703664705601584) (lf 1080980466318344256) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892515) (lf 8781587005880947834894) (lf 1892515) (lf 1892515)) (node (lf 141304358953199) (lf 9445795913116475555890) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1080980466318344216) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 950362886877184042) (lf 15906513101) (lf 15906513101)) (node (lf 62129722662989) (lf 8560054952304818077732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113810124955787) (lf 3408241) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 1008900880973955116) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 7231763262812585050120) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186217) (lf 8707655927592038826022) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1810581) (lf 94568939749420) (lf 1810581) (lf 1810581)) (node (lf 68723570860077) (lf 109955995140150) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956932425629850) (lf 7674728314962298044424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783987) (lf 8707664940288851722288) (lf 17114783987) (lf 17114783987))) (node (node (lf 15637733513) (lf 94561490010136) (lf 15637733513) (lf 15637733513)) (node (lf 125908377247941) (lf 1080973870054113352) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8560027921910960783380) (lf 6778560549) (lf 6778560549)) (node (lf 70927023743073) (lf 8707800054874742849596) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810447) (lf 783713200876404766) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 950373882396278832) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152652) (lf 7010564478907416199204) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 663567) (lf 3506557) (lf 663567) (lf 663567)) (node (lf 29140480991253) (lf 837765192095285294) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 6493992579054663139336) (lf 1777875) (lf 1777875)) (node (lf 132507192107185) (lf 9445795906519405789222) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4362330137) (lf 139648916504630) (lf 4362330137) (lf 4362330137)) (node (lf 35738356211743) (lf 954865381221597242) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 6125057700878335901710) (lf 1040479) (lf 1040479)) (node (lf 8389615675) (lf 8560172052492199690288) (lf 8389615675) (lf 8389615675))) (node (node (lf 90068884532267570048622626) (lf 1080959575597105176) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646665) (lf 1080987064193646688) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 6567833605142233874452) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 8707800055974254477374) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 954849988058808350) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223439) (lf 950367286131720252) (lf 6510223439) (lf 6510223439)) (node (lf 110621361574202983892762670) (lf 8707718976887310499876) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182836929063844724740) (lf 10939187224) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638710399019) (lf 8855355985369596788782) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 7231889363602151653384) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464107210014928) (lf 7231970447087142141994) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1400995) (lf 131954482479168) (lf 1400995) (lf 1400995)) (node (lf 140200551866543) (lf 1008916274136809536) (lf 140200551866543) (lf 140200551866543)) (node (lf 843877) (lf 8707655914397899292686) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 9445831940813982957616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8633913991695749628042) (lf 131948911968280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035209) (lf 1004406080526581774) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 7674692292762348781588) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 8707908152260916215888) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 1080973869248479256) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249124497688531386436) (lf 1062965521542905892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 7010510435711887654948) (lf 15906726059) (lf 15906726059))) (node (node (lf 1417355) (lf 3342697) (lf 1417355) (lf 1417355)) (node (lf 7583703087) (lf 1080958476085526572) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353737) (lf 1153049062116687976) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762097385646) (lf 9445795905419894161444) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269907) (lf 89620801388574) (lf 1269907) (lf 1269907)) (node (lf 7010609527555859234970) (lf 139646432968756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810635) (lf 7010609499510527197192) (lf 1810635) (lf 1810635)) (node (lf 13724936101522781798452) (lf 9003056036550084984874) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15503515783) (lf 783713199668314136) (lf 15503515783) (lf 15503515783)) (node (lf 1663171) (lf 123153624596544) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9445777878926756741134) (lf 1990851) (lf 1990851)) (node (lf 140204578889919) (lf 8560145037491505184828) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060971) (lf 123153624596504) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906611405) (lf 950373881993625642) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 9445498667844487168036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697607) (lf 3391859) (lf 113811198697607) (lf 113811198697607)) (node (lf 92487031319406406334308386) (lf 8265042159511796252716) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726246480931749908) (lf 8781289765007005958152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084186161) (lf 9445534697741017825318) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1302559) (lf 1008901984982138926) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 123151745286198) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402717) (lf 8707800026287440527368) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 7231970450385677025328) (lf 2105591) (lf 2105591))) (node (node (lf 1351817) (lf 918828887084204056) (lf 1351817) (lf 1351817)) (node (lf 8412634141899923931268) (lf 8855446073854818779212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 6272640663966070390804) (lf 15638241445) (lf 15638241445)) (node (lf 70926889525313) (lf 8707908141265799938108) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 86865713987614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297862) (lf 1062965522348212272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 9445534696641506197540) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5436219401) (lf 3408255) (lf 5436219401) (lf 5436219401)) (node (lf 64325524299813) (lf 837765192497971246) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 7231862342004387381256) (lf 1728711) (lf 1728711)) (node (lf 141303419363505) (lf 7231916403891613597738) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6510092319) (lf 102265521143866) (lf 6510092319) (lf 6510092319)) (node (lf 69823350956063) (lf 1144016568389730362) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 7674584203072756809742) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 8707800048277673082928) (lf 17114816747) (lf 17114816747))) (node (node (lf 102816082665643) (lf 4295393304) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874249) (lf 950349690455752712) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 8707655917696434176020) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 9445777905315035807806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 4899020805) (lf 4899020805)) (node (lf 131403384971407) (lf 1144001175226941470) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 1062965523153518652) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 7674728330355460833316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408773) (lf 112163272884248) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 1008901982364893230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973286937) (lf 9002776794681489833992) (lf 5973286937) (lf 5973286937)) (node (lf 9445818464106941382832) (lf 8781496949281563050026) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10773348923200854310916) (lf 139651063988288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139650796044462) (lf 927853678659469376) (lf 139650796044462) (lf 139650796044462)) (node (lf 942183) (lf 9445534684546878291982) (lf 942183) (lf 942183)) (node (lf 114852565098911132447113276) (lf 8781496953679609561138) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 59926672416811) (lf 918836583665713176) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 950352989795991572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 9445579723841686962196) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 9003074071839315427408) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 1138823) (lf 1138823)) (node (lf 12685025453) (lf 1008918473160097816) (lf 12685025453) (lf 12685025453)) (node (lf 14027432139) (lf 1153037514090479652) (lf 14027432139) (lf 14027432139)) (node (lf 16846250155) (lf 9002758795676143108132) (lf 16846250155) (lf 16846250155))) (node (node (lf 1679533) (lf 3309933) (lf 1679533) (lf 1679533)) (node (lf 7583834161) (lf 94566321930284) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 1153051261139943532) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202605) (lf 6494019617145101828134) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671579275) (lf 1008895937332641822) (lf 10671579275) (lf 10671579275)) (node (lf 9224218816401005428890) (lf 1144026463994478644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 8707709954294892953608) (lf 2056415) (lf 2056415)) (node (lf 16443547861) (lf 9445795908718429044778) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368229) (lf 86865713807384) (lf 1368229) (lf 1368229)) (node (lf 97926681115941660810297348) (lf 139646433460288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 9003083042754686468110) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099733975230) (lf 9445588753031174275132) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994319) (lf 139646433460248) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 1071972721200316458) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 7231916400593078714404) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927837190347636870) (lf 3449251) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 102266595197074) (lf 8855446056262632734764) (lf 102266595197074) (lf 102266595197074)) (node (lf 8117540287063797563540) (lf 6272559592575707807752) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 8560136018197622521894) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 105014032031887) (lf 10939269172) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107373) (lf 113258019799094) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 8707908112678497615880) (lf 15101305045) (lf 15101305045)) (node (lf 2007273) (lf 8781496952580097933360) (lf 2007273) (lf 2007273))) (node (node (lf 1908913) (lf 94566321848344) (lf 1908913) (lf 1908913)) (node (lf 5302198343) (lf 1144026463994871884) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 6494019607249497178132) (lf 16443547845) (lf 16443547845)) (node (lf 17249067233) (lf 8781713131959281877052) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221931) (lf 1144001175226859550) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092016033906830) (lf 1153037514895786032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 8560136017098110894116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764785684) (lf 900815587818078254) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2023647) (lf 8781388844198808289288) (lf 2023647) (lf 2023647)) (node (lf 132507057856689) (lf 8781442906086034505770) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 794689) (lf 112163272884288) (lf 794689) (lf 794689)) (node (lf 34638576082975) (lf 1008908579434659898) (lf 34638576082975) (lf 34638576082975)) (node (lf 106390194929471084095537232) (lf 6936723447322287325198) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1144052310303654074) (lf 8707908134668730171440) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 129205167038635) (lf 8321925144) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 950362884595482632) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 7010564470111323176980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 8707800059272789360708) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490004101) (lf 3375457) (lf 13490004101) (lf 13490004101)) (node (lf 131404458745999) (lf 8265096195010743402526) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 1153024867290472508) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735727) (lf 9445615761434799013924) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691192343) (lf 131948911812632) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559963) (lf 4295409716) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272265) (lf 7231916385199915925512) (lf 15101272265) (lf 15101272265)) (node (lf 111830139851395719213236274) (lf 8707718980185845383210) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15369347237) (lf 1080987066810892384) (lf 15369347237) (lf 15369347237)) (node (lf 35738356260913) (lf 112158508154944) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 8560136005003482988558) (lf 1892581) (lf 1892581)) (node (lf 115457138711704186634747998) (lf 8560145031993947045938) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 33538393350181) (lf 1144016568389681176) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1153037513016737812) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 8707800032884510294036) (lf 16175145161) (lf 16175145161)) (node (lf 3227943) (lf 8781713156148537688168) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p35070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c69b8d2f0722403c67890550c16062c2be87fd11862222807d00f11160034865c2eb02d602240f6506ba182222c00682eb02d641aa860c88b001a05ac8608d0f21620bac16082bf0e06038c69d82d9198d43061088cf11116003485bc2f12161427667881b1033e06e467390551a6a172c0c590af03a11f463e888a0a0df23043fd488b82ca41ba107c73f1a6900364458d0f21b6003410782131a360b3469d81b903624342158c8172199003686d909d037234d40cf8ce70b96432c4458d0f19e242dc85a82b110121f243fe818d001a437469b859f2181437611490db8096436a85cd0b90ff5436e4458d0f02d6060c2e08d3b059a0b4c86ccd1b21af04b466350d58f9a1ffa860d0bb0c16203c446c57d0fa2223284ec1b11a0205ac0f8909d218233c284ec1f1037234d40cf8ce70b96432c4458d0f036234040b58089213a34e402581830b0216742de85c30b8207b469b8d2f1a76080c30483910dfa346c2be82fd111234a43e482e10ffa062a84ec08903e2067c67390cb1116343c0b5861d03d609dc13a8cb11a52017c17081890ff61f1c447909d037234d40cf8ce70b9606c4680859d0b7a34dc869c6b30bc9432e4458d0f0362432c0cf9054a19708bc0d88d0102d6432c694819f0372339c11e823b1a7232c430e808f03de07ac17e8d1b059a34ec10990d19a3634d46808d370d660e2469b8d1b0e7634f437c87691735433e1ca806f08aa175c1e650cb8362340411c906f833e339a445c16b20de331c027888b0306160c80650c583ee080c83cd07919e142ee30581ce911741bc66380e3009e06c4680816b03e242ec67890c5033e06e467390551a6a42d42e5900d100e2024405858b0b22165c37d87030eb61f1c3e487cd1a76205c3fe888b0b4206343f5800d00aa32c42be80310c1a182c0928d391a6e089c68d831d04fe432c866c3890541432e34d86bd0d221e4c69e50c98c9e431e30986150a5d42d60f890b4a18b41bc66380e302d60afa098c1310a5d42de67881f1036242da85dd06f198e038c0b582bf042634dc1078d1b03e2038c02781b11a0205ac18681dd1a520dfc85d8597006201540cf81b919ce34d411c85cb0d66063415090bd8ff6230440b50bb82d64032837c1b11a0241bc67890bb03e2083c1098d1b1a6e0b6469d819f0372339c69a85cb0b3e1acc85e830d1a5208e41bf82a11036430e3e688930bc942f6381816b058142ee0b590bb0b02160c2e08d3b05b2346c18182c5004e07b285dc16b0306005c00c90bb058a16440f650bb8606346c16c90bd1a7542561819094a0df06c4680816b217641bc860c1f7217f34dc848c04b212141be85d81b91a6a071c0d8819f20aa34040b5909f0b06060483782c3081a009c05050bd82d61704381818300320b0a85dc1c7036234040f8819f0372339c82a8d350b9608a469b860b0b3e1acc0e7880721731f1c44785e4a16f067c0dc8ce720aa34d42e5818b0ffa1f2440490b5839e42ce30582291a6d42c61128d1aa15f1ff4856c8c3101142ae06f82b4a15305ac00b8182a14f046c18d50a58b82427a851c16b030542862e0821b213f05ac84ec04b0305426e13382aaa0db05ac83650998726014c2e183b6a12f0e4c02985c30771425630b81eca127230440350918b7a060a847c18b056e42363fe908b91862082844c4fb210f151c260484d917a2132842c7030589420e12d81e6a103227483fc8bd0fe541f62d4803b02f541ee310809503d941e61818d1aa0ef331c66c9061059e343c1818340a0eb1f34445857ca0e708ec11e8cb11a72023c838c61d03d541be2ce85bd1a6e182c35981cf0c7a201c4608898a0db0bec835c2bf058200642c18182a0d317242f250678a7e13e42b346598456195632a85810cb11fae0b3805f048e0632061c8d50fd50306060801f0185418666c8d1b05aa331a5d0d06117422e942348ba6974311f42388ba0a0cb05c408b811b05894186240847708da2ed26d7d0611b5e0b6472f506385ae0b6c662506185ae0b6c6f8505f80b6172c0c6505d89a2133c08c905b812a14ba82cc0910a5d415e047861703dd41566738d01046233c2829c025002a16fc1dc5051853e0a4c4e7504f8aa6129427c84e89993154c28087c10ad132f665e8cc9059e338265ec2d305a232f2826c553090e100c22c502d822a050a1f4c55520590f761f483dd09d1412e30e8692a0930c34163859103dd411e30f81eaa08b40e43475043863e41063ae875b0b3540fe08f803087f7172c0c743f587f6134c1fa503d872612ec2df83baa07705ac2e18182a06b08bc0539034a073186c30c852ea06f101c297861908bd40d64cb80ab134540ce08b8119006140c644085ed919221b22f5c5ed0ade17aa817c3ff08291026204845e90cf155c27487890a5d1e5e2ab84e90f2e14ba3e9c7d310cd2b4e1b68ad2a05b0f0422e502b8eb21e82814c40308711a5e30e81ee8d2b1a5c2c48694a04f079c0f5811b0c3e188429743198612024c0f64317863214b418b50258c1618ea811c5c90c1a19a2810c103023a052a80fc27d033540760908144a0370d1480cc2af05cd405e07f80ed021d405635386a11f6d404e08a81449efb0d141578f7ca02334e469b86a31a01021e043808b0a5d403e2ca8581009e060a126c167049a0bbc0e7500d81c60b0a805c16302ed) (ReplayFast.packedGroup 6 0x85c69b80f1001a33642d68be317ca12b42578d2f07720eec1ee840d1a6a1acc31e4719801a336416d85ad21ba34dc3b687190c7d43760068cd905b600ec5f18be501e212b42578d2f218310841dd4a41801a336401d816305b616b40bc87f511521f7c40387fb1a0233c484e81cf03a2172c2e68009010634d469c818919622904860822d21ba03c2860c00d19b200ec0b182db0b5a05e43f988bd113a1fc44618819045634dc87482a1204a0d143b28d291a7a09fc86050e98d6e1d0c69e4a4197ca2a3c13f8d2906b6051452050cb801a33640f881f303da33c219cc00d19b20ce485fc1ff03e641e219cc2eb001a3364663803b02c6073c678830d060634a468d906106fe0ce40b94b05801a33640718cc70076201c3fd8ce71a02058c2b8857503160634004805f19622c1417590b119e20c341818d291a3641840ff837f02f20ce63f988bd10760ce2858c16303e60732582c00d01c6331c07280271a0205c4160858b0e0a1c0c69d90b11a6e2c140e250b18c0e182c85890b783de33c2582c00d19b20b6c3038be317ca42dc0f78cf10c1a34e4364869308aa2c1285bc00d19b2058c3038be5216a33c430681f31a72073413f8d29068a0d6c8098a56a16b08640f650b38d36193a858c60b0c1233c413b8d38a11f008415f506d89f613a2582c74709d1208e4118d2e912717742744823801a336416782d1198e34ec3e6c05120791f260b6800d19b2346c83082c905ae343c69d8703201900360cf800c8f8f021405d457383a200442be42b1917a224a113c6110ca1060e0928123006100360d88d01001a346c1c4908f056233c467381b120aa06e469a85cb044e42743e388171a020a843598d37045206e469a81b11a02423c1588cf119ce41542e58227213a1f1c40b82a10d5234e43598d370c2216f434d8650801b423c00682251526060c83681b11a020e146944227a17e0ac48598cf08307339c68782b119e2059c0d89055037234d42e5818310121f243fe818b05c234a43f58cb1100e1f1c40b908f1a022c14113827f1a721aa415083892161089e15881b120aa33c40b38ce7037234d42e58d0f030620243e487fd031a002c004880b0f9a208c40387c7111e003468082271a360bc415d85730dfa34ec39d85e50d7a34f2582c2b103624154847800d151e339c1588cf102ce06c482a81b91a6a172c0c188090f921ff40c582e11a521fac658818d0016000440387c7102e1f74847800d1a0209fc69c86a905420e240ac8d1b01de435a0c1cce7037234d42e582b1036241546788167211e00340b590b5216e0bc41798b051a3634a487487fb0f8e1f7485f81d10006003c025812d0306331c2e185c101e2432c69750bf856233c40b5860b217d43a667381b91a6a172c15881b120aa33c40b3908f031a1fac0048cb103a209fc84850b782ce073c0e685790012003c0c6908d057542d61588cf102ce42dc85a50cb895e34ea84ec1670ff6201c0c6800903a12b3640590d50fd5089e0dc8d35056206c482a8ce719e2059c847800d1a02089c69b90e90c161acc84e8acd05c21be46948793067e0dda848c60d1a7141ce2c88690960b423c0068a8e959309bc03681eb0b12066a54bc24105410ac61088a970c3a432c1584a97837234d40d88d011a721aa415882eb211e00340b58211152e1bcc2de86170306005c0f64a918e0634ea158c19f19ce0ac45488ac9042643a2548c2b1037234d40d88d011a721aa40068a910426075c3798b04952306e469a81b11a020ac469c86a9211e00340b58a9721221bca158c2b11a1e06e469a819f19ce172c0b2908f001a06c4680861d21d632c402f823b031a1fec3e3881720e609d4694821115220c0c68d837f05421a6c3598d3721db16f432850eb8c3a05ac0478277042207aa874c1b11a0206e469a8d370d66067c673800d1a721bcc11e8acc8563067c67381b91a6a172c15887c70ff64314839c2111593423c00681b11a0205ac8398a8e8563067c67382b105c234a40dc8d35211e00340d88d0102d62b240258089030616042de81eb1a6e09d435986f3152d2b26447819f19ce06e469a85cb03622b2468050e5a1ca34ea158c2b1033e339c0b2800d02d60adc85586fd198e34ec02785c10422060a158c1b91a6a067c67385cb02ca06c468088210f921ff41588d2904720b840c542b1833e339c0dc8d350b9620843e487fd218a207c3e3888f036234040b582b1047608f46588d39011e18740f58ac9842634dc359859f0bc90ac60cf8ce7037234d42e588210f921ff4862881f0f8e423c00681b11a022b2454782fd0426346c69b86b30561439e0a080baa1cb1db419e50c582ca08bc0c5818d05c2017c69482731961423e00681b11a0205ac0f890e10b0216dc2de85c11a6a34dc69d81f7040633c468d808903d607b411782eb218a0bf46878d2902d21bf40cf8ce70b960b8484750e38c3e14ba870c1f1213d437e0668cb0a1bb12b42578d2f21b70e4c868c435077510c61c885ab095e0e82210c431084214ba3f4c8c1103d1f563ea87e8a1831e4c1bb47198e32103486050cd84f634a2860c4ad095e0eec697506b87260eea807c8a91175222e461881885671cec69e400da182429469d800d20d6343a006c1b91a6a16840cf8ce70b964304445800d036205ac15982af05a6331c02781830b7a)) (q (ReplayFast.packedGroup 6 0x418482a8d37014a0cec1058cf10c160e0c8668d3b043e346c3b68a91001a33642d682c105d605c40b180030076074c663880b201a22f437d88b90e2d0cee82a8d370706433469d800d19b20cec01d8cc7025a346c548876d15310cee1c190cd1a76003466c833b1522295219dd0551a6e003466c8383219a34ec2d682c105d6058c0bd87f3117a20ec5248cf106060c3468d8d290eda0e0419d4a498fe622f444e87ef1182201c82a8d37001a33641c190cd1a7616b416082eb014a058c85d822f149234a417d8d1b05561db434d9024a183424c3f750558582430408d9054a19b05c438182c2a1830e0c84ac1710e0e0b0a82acbe317ca1f1482a485190fa214282ac0a504464152548c171001a336416b8a910585423e2d8864ea0fb41bc3f7506182f61fcc45e883b067941561c1817105862a3e2c185910cad0e0e160800d19b22f8c5f280270032039c1c181f120aa346c181830719e207ec5478d36a0ab07c4160800d19b22f8c5f281f9040a33c469b8315151f02843e2c425086e14ba1c1c00d01c6331c16082bd01ce03740178019014a05c45479061070634dc82a8d3b0b72003466c803b02c61f1282ac00d19b200ec0b185ad02f61fd445487df01e212b425790551a5e184c2dd83b90b36140c0df83c307f10e0e071800d151e418468d8cc705820bac66c816320fa1fcc45e883b21ca038c0068a8f20c233640b18cc720fa1fcc45e883b113a346c0068cd90b520b04175873f0e7634d469e86af0ed20cec812838319e20c346944a8f801a33640718cc700760b0415e80e705d602940b18be317ca434418182fb060e33c46948a49151e0b6c69d908f1a6e42ec40588bd0fe605da847c2210b721c843a08547097e14bc21086150cad2a3e0068cd902c605ec3f788c1100e42ec0e781cd1a6e183404182211a7232c41358a8ea0ab2f8c5f284ad095e34bc2dd90c094930914520c1a519cd1f26211852e8f8b1c8425680f10fbe22a43fa90d102f50b063e280a502e2003466c816305820afc2c185970e06006406e80e31a76331c2d6803b05b605ec3f887f5118622a444887df01e212b42578d2f077206fc0d283cf1a6a339c2e585e88f8b02940b8800d19b207c41dd8cf103f21f121ddc1f107761f161a08d1a8777003466c82051a6e022430b83ba8ae7017c0c843bb841607b2120c69d077508fe1e2803084730e44257839e814b34040068cd902c608e405282eb047e08bc1208cf103e61f2452090551a3606b48688d3514921bec3818d3b0f8a1fbc4608807110e42c42b980831a7209f465847c5801a33640b187c502e929260068cd903e608bc0b88163201a29246638d39007609f40bb8cb10fde020c4608807039929060068cd90b1617642e98d391a6a169452447c985d601b43e48cb10e06290469d42419a0208e4052823f045e003466c827104da0c0c69c8d291a3607fc86686a9035a34d211fc2eb02e2003466c823f0f92066c0d685d91a6a34e42d286a9149233c4181830d1a3634a40ff8241219929260b8800d19b2058c0f982370c1a073c40588bd0fe605dc01d900d198d1f260b88021058508fe175817117ca162c381819b1a7601c40368cb1148233c4181830d06261f24694814b047e04e45244a41801a33642d68163046a07cc04181cd101622f43f98a4102ea295668d87c585b6435a052c23902e202942bd858b211e066a2bdc17105810ce60b885890b22066c01082c6814b340411c833902e2003466c816317ca06b469a85a5212a33c40f982c1057e1bec38180dd01ce03940718d3b198e00ec16d81730fde23043e28807110e15cc69c827b04fa34a40a58cb101060744858857b002629540528a5694ab0d241a28a548ae718342e48572a0ab003466c81f302e229043f788c1100e41540418cb1203e09e469c8d29049b183412650959a6a340411c90950672003466c827104da34e469486a921ba346c0ff90cca1bb05c41608591042a07b2866ca4106fe42de3f8888b054142560b88027057d41560068cd903fe058c0e890b10c1a0bbc8668d38867305c41178339160b007c013819b0b160b1a19cc22f02e20ce40cd802100da0b1c6588591046a42da19cc22f0b1217640f78d39046e33c211ccd0102e2339c19c822f0476415411e8239196234e4694808f0c3a0c340f743399a02003466c8163067223043f78a411a3642548688b0502ed43460068cd90b5a434469d509582e2003466c81f103e608046788d3701124252868c00d19b2432e2d2820ea17f003466c8b058076435a520c171001a33640b1832303fe1c6469d8703160a34dc2d48a4102e92c160b88703001a33640b188bb02e629068069060917716e40068cd9006600fc01d8d2f198e0e4c25d90d08e33058c2d682d702e90eee304863a8673339c6808171001a336419c82bf0586160c2c887031a7642fc0068cd90b5a0bac403816307ba33c418683031a52346c1bf82d702ea1fc43f988c3117a206441d82a107761a6c69b82190ca10f7640387fb039e07342ba800903190eee175800d19b2058c85d8cf1061a0c0c6948d1b06fe1db419d4339900e339c6808171001a33640b18027003200bc06e80e701ca038c663803b160a0ce416085830b221bec38387050e0634ec2d682db02f21fcc3fa88bd115222743ef88bb219629040f687191a36) (q (ReplayFast.packedGroup 6 0x5de01f8176856b13ec2a384be844302241389070841f187434841918b421792017d0cd0e0600bc2cd41738e5a224a005c5910b2a039c1624005814a343c0068cd902c62f8c5f280051a02064400581f103e608040ff8cf11a6e346c0b7861720aa0c6418587c5025a331c01d82cf01be05cc0bc87ef1182207c15d86fd213a34ea0b9cbe517c60014680800d19b2002c1008d3703e633c40ff8d1b03e205bc30b831920aa0c2c3e2859d0cad002e0c880051a0208bc0528d0f001a33640b1820f0016339c0b987ef1182201c40f82210576003c85882b48443083c0028d01001a33641108d3502e61fc446188190fde2304451881f100e002c673819107ba34a411780a51a1e058c2bc8577039e33c41388d390d52199c150835106fe42ac86c42b599e209bc86f42b3910a1f9a110c20f001606b46734217870e1af4150420f814a343c0068cd905922a4468d400b801a33640528d0f07ba34a41708191045e058c0b987ef11821fec40f818900160ad20e6c56f0ae2199a0c8c3dd1a52029468782f319e20bb468d82eb042a0d02002c3dd1a5208bc0528d0f001a33640b181cd1a760b442d686fd041e0bac1798cf102de097412c825f1962339c69c805f05c217340c887fb0ffa230446187ef10420ae400283bb02f5083e520820f19e2029468781cd1a761bf40068cd905a20f74694822f02c60b8415b8825115220044068217196209ac69c860d0b9a1c6210bc08300be0cec0ea420f814a343c0e68d3b0dfa003466c82d107ba34a4117816304ba096412f8cb119ce34e4170805f0b9a0adc8468190839b003466c81cd2196083a0e6c3dd1a5208bc0528d0f001a33640b186070aea088467382e1042e34e412f826b056633c46588d3705e6017c04185b90d9e06443fe88c310120734126c1f10ca1085e0528d0f07ba34a4306860919e234dc12682eb05da085c68d424d845e003466c81630442339c2ba80a51a1e0f7469482e10c1a33c412e8cb100be06443fe88c31042182469b820d0af20adc16487f31a35088612c8265212233c2107c221049a34e41328ce70b96083a126c5c9041d08861108d370566093469c42b387ba34a411780a51a1e003466c816304be09941358cf119ce32c41fd82e100be202c86a8190849b088469b83dd1a5208bc0528d0f001a33640b182b3118620241fd8cf104ba09646588ce700be0b840c887ff117a229c12647f3801a04b483b43fb82c60bcc0fd90ba8567088469b83dd1a5208bc452824d8e7634f43be869f0ccd08861ee8d29045e0294687800d19b2058c45d85b90fe634d41268d1b04420fec67882f31046339c13282631a7232c404181d51012230c45282b30efa1a94333482387ba34a40528d0f0fe634d445d824d1a3608bc0068cd902c60b840c587fb11821fbc548817887f70f74694822f014a343c0068cd902c6097412c825f0c2e32c46738d390ca2017c170869b0dc60fec69e85738ffe1df445e88a70ccd09361ee8d29014a343c0068cd902c60b2412681f919e2097412c8cb119ce017c170857307f51fce45d83dd1a5208bc0528d0f001a33640b187f31a360b2412681f919e2097412c8cb119ce017c17081910ae71fec46087ef02f109360528d0f001a336416483dd1a520bb4117816302f61fbc46087fb100e073c1268cf119ce0974170857319611fce11086df0b721944309865517c62f9409587c48e33064400481d487bb0294687800d19b2058c1ee8ce704c209b413d82791a0233c469c8cb103e61834812880b101e22f441f87f3114205cc1688d3b21960294687800d19b205cc1688d3b059e331c0b18177006600fc45d8d2f1a6e404481e840d0c790f760528d0f001a33644118cf121a2346c1ee8d3703f643021eed0d11a36208c678822f001a33640b190c505d60f740f98d0104ce09a46588d39010618342e68acd03a90f768688d1b218a0c0417f82eb104633c411780a51a1e003466c816310760f7416782d11182331c69d87ef0e3222ec0bb50d1904633c40528d0f001a336416481f9107543160528d0f001a336485a90c190762a4616790d69077208c678800d19b205cc54887ef1962230413f883b1a7142d60f8834090470294687800d19b205bc12d82751a0234e42e690c50ff6230444c87ef104607fc1008d1b1a6e0bf482a48239a720294687800d19b2058c0b982c91a360bf410b8d37202216a4304863d02ee103401f8822842f085c1a050558c2e022485a488b91161fc22e9c5d320a942fe115909d8b72195a38cc00d19b22f8c5f287188127024c29750838112420a582c171160909361178259049a33c238cc5af0b5234bc69b8051084240f20b9c00d19b2058c38c8173217e346a83cd0650a5d41862c88650a0ab01b40cd483b8c1a20ea812c60d049e020c0e84719801a33640b187189523017c1238163152206342b7857502ea430445c4a9182c61fec3fe88c111861fbc40481750ae222e238cc1750e3205cc2d48d3b117634da52ac0bb149301ac274483d915220f215fc171057d22e6041824703a120ee12485cd21390e0e29f84c0849b003466c81f902c609340e68d39010609ac658433b8aea0642160c08901410296160800d19b2415469b80a5040a07ec83c40a5a0aa34dc0068cd90706433469d85ad05820bac05281630676087c68d8a910eda) (ReplayFast.packedGroup 6 0x457e04280a0a26b123489a515d8a8613fc2b3515b8832143c3b751598a7603b438a84b4a2af011c040515589f61c7c1d488c6a2a71814813515180c602028a7c371229b1d643cf512582361d6489247ed90ca1fb2450c06b1141452e21780a0a293197c3c151478a1e1dfa8a2c087014122de27c88b6a287166c8a0c4070ce6115a89fc63d227b221c448513b862a14ba89cc121029544de021808088a740e4229840aa26b0f0422c51338bca21e44485131808e0ed2897c5b90ca144b6202852ea25714043e0856ca06340c42585129873612cc209912790be21c2892c79d088e14ba891c44320ce1e0a3e9c7d3116944860818030a23f1d342a8511d828604841bb511b8c621b0a88cc4d52059445e43e85e4a17716fc1db50838806115a824c5010a86159a81dc5a5201540de08180e8a04f16d41db501f87fe10fa80bc50f0ee92b2602883b691ab197c1b3878491930f041f848c38086011c25f48c180d213a21d7c3af118d22f639b84e8917316e42dd874909c60fc245bc53f0ac922ce209843f1157218c42c437f8e3a0dfa454c16f204d0eee3de83ba805f05c401748a38aaa40da44dc04b2075225e0b89048911313c480b41778b5e05da442c16f159109062cf82409093082c841478182ca22e22afc167217506260b28188856f05b480f416982d20ada15dc169057506360b2818c831705940c541d182ce07420e9c16703a5073e0b381ce83ab059c0ea439d87220e721cfc391073d0e861c883a082eb058c0ba417b82c605ea25ac4a3096912c625184b0896f128c25b454b8a96157a2a8c54f0f0104ee2a8813a8f07153c3c1477f8a9e1dfa3c3c54f0f0d110e2a68442887f153421f44418a9a11020bcc16302f120ae424882a899b22142664013917a004a43cc8c310f1212e461884a9073230c41c47f191861fc2443c8c31135217e459885e902322cc40847db91661f6a37fc8c90dfd216e464885a904f2324413483591aa20d241fc83f115521f641f889690a720fc42947d790fa1f5a3efc8a90fbd15f6460857c90f7230445146ff916e1bfa2bec8870af921e6444857c899b21ec26647cb90f21332009c7cb0025063e0b2818ea22b0c340f4859103ce009c16350858e06039416144bd89f6151425e47858a9e1e1215ac4a5056910c601e84308ba705b42e9422182de0882816c5592059415e0b79056a08f05c4842502b82de411a66cc557205510262aa84088d2f05bc34b43b387260eca1dcc39307711c26254870881d312ac074419b82da066a0f3c16f03cd15ae2a9856a8acf154c2b345658aa61592261c4a5098512fe25284be88170e5c20543b587260ed21dbc393076d11662aa84588adb154c2b643cd872a0f320f7c16f03dd07a60b781e883db05bc0f641eb82de07aa22dc55508b5115e2aa845688bb155422e445f8aaa117a3d2c5570f491e762ab879c8f43155c3d0400d801a3362163c171058d0b0e0b882c2a01b05c480641498ab205220a1c559028505162ac81448f3f155c3cf47a38aae1e8a87bc4ff21ed2f963978be4a0ab05bc82a507b82de41ea810c5592041444e2a185698aa613fc2b451118f4e2002887c5530a0215a20a5c5590295404e2ac9012a21b146409a510b804203e2884c5ff0e91441e090836d028f15640a351058aaa0f042744c5d895e317287bc55321ed440e2a9865b0cba2aac1e0848b08ae145c2b350f98aa6140c3e090f8a2031efc55a50ff919e21864428860a1fb21cc46747e7877e40bc1ec87e710b543ee38a8a92a1f3125c2b650f78a8212442b350f58a82121c21c433b86760e3a879c7290e91234e46a854f11a61e02878c7530a9e0d7439287808967128c25950ef8aa615a23e7c01310fa1f3a874c4811ea921ce442887290c72354431482182de2082872c81f115912f625284bc916322cc45850df8e5a17bc3a450dd89d21d242ff83cca03b156480e48159092205286cc48d07d1435e3fd8842a1a3100c29750cb87c213a2862c32d0ee5430622780c0905f044c4175089894a4222417c2e705f220bc41bc8c9106d42c6251839b096142ae3a68808a1230104050482d91aa20b2846c68520ed421e1df887791aa21dc26650778e5e1cc42cd5071894a421a423c849108d419e46d88659166219281ec4e307ed40962ac837120394046254852e9a7702b401848018aa614044004383894a0e0a69cc2d71cad22fe1738831917e20c23f2c8bf0fc934d639687290b3534be05680b301ea00c2687c4cd0fc2235443b4ce791a60a7c46a8ce686770cec4694ce790820e3a663c7570eaa166a5f2c4a90eaa1c225f1c24f1e7d2a462ab875906e21e92260c4a5098112f61d184bc948316c432848c7894a12f2441c885110522ee2ab83730cfe1e8a450c3c509d10eee2fb83ba91271a14344859a90df16cc390486d8e9e0ca43b9483b855e3dc2419c6710cee166a412c5430269208e42488329043185c0f5481f91aa234a406c54f0e4a0d443c048098a9e1c941b48780900f1c941a883189003150c2b447ff87820fe23fdc8c9118d1fce4378773117e232a16fc2af05bd1f9e46488568e3322fc43743198a9e1d343d683190f020fee46388c911ad0f7643688c90fc50eee39585570bde166c3ab86710f390dfe252871f2072166a19dc8d510810c663d682c58e9a1dca15cc55320cd)))) (q (q (ReplayFast.packedGroup 6 0x7aa913d2271de6397c0f98f3aa44f489c0fa81ff1c5d489e72181f91db5489630e9178a44719f424c86f8a4430f3c1ce521f81c60b1a90ec10b00f5486e217849c9c7b3b5471e81f91e69298e531921b1cde080c72c521b83fe08047cc4a639c7a3d1c1028f34933b298c0ad899c9c6b38d474a81f71c9148661688e0ea42f18740f44e259c4a485c79781f31ca5485e0fb81fb1c7138967748ed10402389215bc5d9056d485629f84f921dd484e23d848314410fce1f881c307e548463d087a30e62331a8c5c6032315483e05a80af0061483624c920b8df2113c378520982da05ac0e25207809e014c25f52058b1a164c34952038b021a4a900c547118d47fe27d918aa3fb17c433d86f6a3f7143c21f4ab187fe197420c8ab10efd47e62bd87070e0a1e7a69dd1c723c2404c08a814701ee041469d51f78a32146c18e51f58c060fe28f9c1950bbd47c61e0844f07f147be0b9819aa3db185420551eb89f60fe28f4c049009a12fa8f3c32f164946fe416881f237e0ba2880c31d22020c5a8f2c5b1038940fe8e38149028e041481f51e3a0ee1e8a8f0c5472026471c08a84d5020a051c25f8085009a00c28cdc04b2335477e04280bea2ff11f48bf51dd998e42363cf908d0f41476e246867d0ded47662f391d790fa1fe28eac1150a9204d28e9d1c7006147462948438a39f04840a351cd89aa13941fb51cb8b4a402c83e818c933b05544ce51c985960b9a8e3c11d020605128e2c2cd05cd470e881839ca06f047481b51c1822a04d28dfc23d0f0d46f6227849ca3770ffc22051b983ae0c5a8dbc5290f41048e09182c2a243041489051b58592377a843c04122a115362a69086a36719fc37851b18e9e18c43ba47ed822e102c297413b8fda04ea559c53907362aca8d7c6370ee920a641482dea35b07cc10081ff1de946ae0fc81fb1e7946a60708106a217005488551a7809e46962e090a2a347005c01380f8a343028c09d519f80a241aa8cec5390969059e0b381f302ed465e0fc81ff1dc534e68cb919d1a723dea8cec2cd05a2399a8cbce9d232e3f1a469c8d30a95466e2de919a94c7298c0a689f8a33708a48514b4194b205344ed4a8196822a041b48bcc89670e6c2594c7da1fa0b12634c7052019318e381900c983b0c6c8158316981b303463e8c1105a2318a606cc1d18d20b5c6064c1d859a0b2460e5199843220828cbc2c91f2146560eb831ca327077c2cd5191809203e2411c82311bd20a6439882885bf0cb416f518f89ee01e442a518d8e4a22fe45f88d8a3170f0424683f8a2bb046c8ae5189875603dc15a51878fa218f28c2c67f0f45234e469887ea307005c040512989de44a2442c08f1109460605c845ea2ff18c420c517d8c0a1282876c61721d945ee37285648fdb1fb42215179811207aa8bbc68122eb122422d51738586009c00c80a0a2e30e5c297516f8cfe33628b6c67d08ad45ae38a90c4a2d30e6c7d051678ba2331a8b2c4e70295458e663879ca18b1d3c862515d8eb20c6a88fc1e30639440e42987f88d0f1e9c81446838d0e1a0c2cd50fb8b760eda825c73b21dd40a62a190ee956b01048af4ab38962449c20d48ab91561062558c86111b92abe3ac87a4955b0f0422b4aab84ee412a384c7290e112aa602683b4954f01342df83b895430efc80f40b3815a02cc01842b780da0ada54dc549206604d2549c4892051290e395879c93671c9488f49298bfa166a493c5c320d5215e28a81348fc7143c20c456b87821272282c81f10c61d3432e877f098e110a275c4e308bd1326252852f097e0134211914487b3231c1cc8414856726cc0ad8aaf0a860acc230915d0ad61f0455842b39366056c5578543056613ac27884f70ace2ab4553849722050ace4d9815b155e150c66490fb155a440c55389b302b62abc2a184f921de1e9c15c8ab115661efc55a874d0566141429e8aa9090e2aac1df865d099a2a6a159c9b302b62abc2a190fb155a13e487783d90e661c7c3858ab30f7e2ad43a68a9322062a9c03c87a71562053452184c9155218c43b788cf05661f8c0758a9b10ab03fc08747e3897e1dce02683b689931d342a184f921de1e9c15c8115090e2aac42a8399097e03dc07a84c90ee6458c46244c98572129408a85430aa6249c494832d1542026420f80310a5e041482083cb209d0f6655989b302b62abc2a190fb155a13e487787bf156a1d348818aa700f21e9c15c8ab1029a290c08a84c1118e03ac1cc88551556121c554863107b214f48b243d990ae1f8c1ec84c9021d21561df83d910aa458e431881f22cd440e4d9815b155e2ac487b86551366056c55790f715520ae42458aab07fe2acc318853d0a8613e487787a7094a154c3df8ab515261d3488191630ede1dd438582cd05ae130446380f711360284729808722031c1c80650fb9366056c557850121f62a9c559853b156226cc0a68a43022a056c55785430ace43bc3d38a930e2a4564435871910c6207c46591010e9a459c3b78aab0c62121c5545167877e1974221878301460d0c0a3516590b6106a266c54f01fe1c9426688dd0efd43ee55889b302b62abc87b8aa90a8613fc2b3848b15560ffc87787a7156618c429d87bf156a1d34881916321f61dba8b1c8c5119a218c4588441019a1b0a8aec46109061204557915d154d458621f90670efd) (ReplayFast.packedGroup 6 0x165c2c983972589467e2bf919ea6b70054050535988be1b5422c5357810a4d5603180baa6a7308460082cf18d9249e0298926a6a3185c0f7534f8d9a1e7293cc5b924f14d362c085830ebd4d2e7e08f6903fe3a529a4c4f9070642ec9555347824e14ba973c68d25cd4d1604a81eea68707fc74b441b8c2e07b220bc4170a0e106a99dd33b0b7614bc3ae864ea04f0f948135341a5c2102a99fc11b0eb20c7299ec4490a5d4cee2dd86150c9d4ce62c4864e809f013c07c53378eda400299ac7010ebd4cce1e2807d07ed4cc610582c0a65f16fc026906aa65b088c32a532b89a214ba994c55720f60224297875703d9130e2dc85bb09854c9e2c185910c9d46ee33180ab23754c961e283f8a64713ec8c553218b7a428a98fc1dd06394c7631b83370ee14c6e2a392dba1124b6a98ccefb1dc607fc71b53178792117a98ac5470a5d4c4e0d98e66a62315541e0906ca61f075c14140b7816e00c2986c1c91df54c263a79308a617190c2cd5223a4461bc2984c32f235d4c1e31b8418a5db123497652dd822a404c0a3808525b915ae1fb856b07e9234e3a688d2a06311cc1cd90310a954c1622d845f07821282981c5570eb2416c18e515b8ff6216c29e863722b54b6e84c84c2965b0d3c1a48b2ca4e349c496d8a66a6030e3c86b87708fa7198497e87d30d854bfe23e866125fa1f4c88d52fd8cc246ea97dc015002e02ea2a8c8ad115e207c42d85510fc714243f152f981ea03dc0184a99864a0ca41938a98916b218445a5191a32204d26b2ce4523563b7264dc36f0eb23592649cc5719261aa464d52f794ea05345064d6582360cfc8ca4d599b0235640fc8d649eeb053448c4ee99dd23bfc7c082f11f313ba67ba8ef505da3ba27bac2f305de3dd278ec1ed0b02428a3f6c02709561fb2770c6350d8538d671a8ee1040207cc78e4ee19ed207ec77052f59e6e38fc1028f50a5e73cdc7a084af1ba14bc67cc8f93081e3e5296dc34925b54bbe0a98a7f82be29fa52cc15302be296241bc8d7106e0be2362d1bb0fa61b12976c68115594bae3c292e9a0ce46ea973c0b108114b960f081d701414b8e1b6901ca5c313fc2458566a5bf054c4d4499582a62652259c53909654b7608280e100614b6e1a2834b14bd4ad60a9815f134946c629e91b08a0b1ea428244538a2e114a45cc5b1117149e630b92b4a4d70d44935436b86d649e246ac72511a94b660818142a35707cc8d552ad8a664ab2288c74d0a2148de0389236a4531874914515989e245620bbc16302ed21260b788488e0b1c142c8858b0d261c1c3d252ab89f24aaa96bd04f116e113486785d7092e1a4a8fdc65d23f61e0a398c7310e5e331c41987a0a0db129483652d5894a151c969c52f08a7024422948b387fe22ca968c32923614b3e7878f5703ea3eba3f9c7150fe612d2966c53d22b54b2e27e9200a593165c2c287209563119c55850f587260e5c87a52c789f214fc46352c58ebe14ba961c09f0ca13fc67f78f550d463fc2902d20514850c3e187852ea58311dc55952bfa45608b295ec1150a5d45b61cb839522d94aee27e92b98a8e12fa95bc4fd097d4ad61068652820f041c27452b385f60b1a958c7bd14854abe919864f0c261e72956c4ed0a95446e23e911a9193123446452ab8a7e12fa288c7ad10190bde1b7914c85eb0bdc28882f4925317d44944779853a4aa23b8c7710a121de2954c6330d8548ee047861d24754a76954929d186207fc602529d83ea4a72954cc4b181207e461552a7802a007c0505299a5324a9c0ff820518b14a9e60482031831436e02685bb21b54a966108c8503fe318290dc67b0cea166a49ec5550aa6486a49dc93b127a166a53ec0ab14f932866508c85040a30828ccc08923314a8e0b8816f063d4a866048c5903f630aa82fc16520bd4a7e8eb85e4a53b07cc608529ba5360e241c58c60a537312c1c68c84a53331e4625820118214a5e04481e6a52b053c52242bb8dfa0aea949cac10f662b1a948c87b111d4a3e3eb87f6a51b155c2a986ed0f852f565ea87b3179d4a2e290851f23294a260338063050949be2ab855924de4a249359267a4ce29da944d26f0aae156452e8b3d250f0d8c59452858c160742941cb9702aa29d2940c65d15e149fe1b58b56a4fb02a4571527b8c1218f293cc35706d22b4293bc7b90f5a2be293acae70f562bb2939d07d0f9549be2ac926f24e30d5c1a8834b14b549be2ab855924de2cb41a48a5ea4df155c2ac8345069e299a936c5210a3e155c2ac837906fa075c18f526b86d20d7453040c584de0312934c05b24ad499e1ad8b5682d31bf40b452658f761ec43db8bd2a4c7016c0c7526187ae179a92fc5550ab20214922525d8c1a07428ecc5a50d5217248ec8174a4b71aa492cc5c90bcd1f2e02f825524ad1bfe37f87caa4af17340c652558d3648ca322c6450b35494e04280bca4a3017c2e5818ca49f1b5434a524d811e1a5a925c18d2493179c923c87d1009491603180bc818b15542ac808f00da0312921c08f04de07aa920c037201548fe840863ca47b0f9c84c523b84ee07aa2b7c56f0aea18f291cc6630f0548de273879d0f3e48d62ec827b033548ce308864ea46319e41e38456956713bc559522f8b6216e43a4522d89e614dc2a544bd940212f4501522b811207ba1f5c0470b6a0fac1db522984be)) (q (ReplayFast.packedGroup 6 0x15fc9d143cd87c201a41e6435b95ae293c1ad8ad0959f0bcc12282e1159d3f0627490391f8119662178658a8cf40e4223840aa8cb1bb4155533d827e4cf282dc11b0622416a4d6c9ad0565518e27e83b8a02b518c80a8fad0d3a3ebaa31cfb11f721ac47df51aba8c646b48d58ed2a8c738ec73081f71c4d518608f8142a66f4cdc802531f8062060c98f413b877e11b4054813aa8bf1b449394035806a16841ea84af073e51769dd85e8a4c700dc931907d2015516e11e8668a8b31974238874d223622b480fc863103e407c263877e957b18dc3188abca5bb012496e538f8a824e3aa2bd429232120de157883721e145263a69148a8ab150c6645453a25a166a939c3bb0eaa4ac28b2c333071d44761b6831a9ef33f0c73381fb1df539568b287a49c9b191c2cd4df58eb20d023c7c26b237a113c2b191df0d2a126c3c788a0959b2b343c047a38e561e8a6f3c79304fe1a523d7c7af172a2e643d48b969bbb1ee455f41d38c16074a6d9d27302f136a688e837c9b4f369c7bc8ddd05ae0b246f34da79b4e36a473282d31c9936a616582d91ca9369e6d38da9059a36ca6eecf791bba0b446fa4f7985b60b541678f789bfb00fc01d8dfca8a31a8c93d544f8d4249ea6f6d44f007600fc6f6544f9b5200f472d544d8b5a0b6c01d8178a89716940bc480f900a203c004c18d00120742a24c7ad27b1511e33e907722c5511627f8564a28f207c431865d228e04e48fd544380c6477aa20c159135d26560ac8994a87f037c077543d94b2295c0aa8b10a877276c0af89d6a87350b42b584a0a56b4ad44cf8155141150dea1b94391b6a0b2c72b543985aa0b246f454379cce37dc1678f7aa86b34941ea8faaa8670f0c1fb401d8056007405054318052006c050542f8b7e1dcaa16c5030a021282a15c40708bd50a60108027017d509e35486b3200d509632e9146a847023c0f75421919e220c956541f811e079aa0ed41d1eca1a9c7ae541d8d5a1aa47f9541b8e0615eaa0cc59f0b960f5c35885e6a82f168c82f9415873a212c3fe53fb8b5e1fc442593fb02f1504e0318081002e02fa981c7590aae4c0aa08d2d322c9503e30f81ec974f11bc5d3540d8ab204548b8540ba7ae31aa8a3c863103e451aa04c5010ad9116e22b845b079202eaa03d2b70e41501602f823b0319500e08a8146a8031c9417441e98c3e07a29ffc4a509521c828a3c4430882131c8a353fd8eb21e729fdc0ed073d4fe61ea839ca7ef084c99053f580d601bc27484fd22154fce15f857b0042162c0cd53c3a7862dbc2408b94a7e3056415949ad82b226b29f7c5010f7e43ba310c62103d54fb628087bf20514d1657587b515d14bf659c87b516754b665ab865d16a52f3696c87b30f722f3296ccb910f562e4a5d8cbb10f561ee45ba43af8e3e13f41d7527188ce4bf2596cb2d24e14b463db92d088a714ac22948b98a0622e2259c4ef0965047608e92d8960b18849a2433984da0c34582833903dd437686f90dc8993151c26451258aaa44923f3c4630fcd4b4629e92d0974f120c23f8ba689d713ac3d153eb878e117a9f4c76d1a0d4f9e381872095ab0d3c1a98ad4a7cb2f2c3dd8b9097632dcc3d98bb0a7c70dbc55753e18cfe4ac29efc5c10e414f7638a9394809f038c02753db8b721c829ecc74d0ee94f5e25584a9058547ee3c284c723f54f563de872b0c021d229e9c74d0f054f4639b93cf8e8a13a23d7c7af173e1ed45ce47af8f5e1eac5cd53cd8f5628329e5c04b26f50d7e1af8b28a7931d6408d8557063a416c91284d9155d45c62539170a78f14dc3ba53c588de2daa9e1c47f09062dc27e0c5d70d253be67e08ef903ee3d029a7c6e1269d4f061958b54909f1f7c427539f8e9e18cc9cf5175880645d2868c55521a14bb620192eca77f1554201848924622a4c3238641202145de2019176816f3ed43b68ff8816302c405b53bd8bce0e749ddc84b11213b8614e8ee0a773100c2428aaca023166c820901097cb2f9441947318e621e7a9dbc5bb20d54a8e08d92a2a76b00dc2d48178a7330d3c9cc53b3907e201225fc4bf21761302596c35716594ec697c9088a75f05c40b78316a75b14643cf53ab8b7616e446353a98f3e1e7433f8374a74f0d7c57653a582a2280a9d1c5890ca14e862ca8650a72b0cdc9ca539f865e1dd23f9c53b0fe529260378a48a73b018c01841d5849e07529cdc42b15512bc60548af0a7330d4c56752cd90b61fec96644958a8212542b35397810e102a9cac6330ee14da603680ba8827104c9b4876e9543118c5505137a21644da9c9c3a307e94e4614a838ea71f121c2b3538d880a078c311538b813e0d029c4c83f0ff14e1e297903908154e1614d92a88897112c27453838c6e1f8c8d7450f8a7a1dd42878412a70322c4466537f8d021bc2943c369250d4df619f8134a6074c0c297537b84220b029bcc1f122894dde2dd83b2a1af435c1c7537580da07128d7c53d066a46ba4e4c0a7015227229b9c4ff09161592981c75926060c749b8c62108154dbe234902ea2df0dbc8b7438389f20e0a11fc395047d1f4e23e82970fa54db627c91e926914dae23e863508314da61cc870b258d4d9e3c5852e8fe703b43f9536583e6399a9b1c74d0e9e2d5a82dd05b11514c2629e9308a6c3064c0e2535f8f9e200a9aec3cb0bbd4ce62bf9338a58b) (q (ReplayFast.packedGroup 6 0x14044c89028a9d323e4a7494f502b22432a7ac7b10cba0a7c238945929ea05644788351013e2b1447488ad270953d60ac88f6a9d3150c66481591209258e4b194f0936f1ea44db4963a8aa1404a6588f912a6252c4b7847112e6258c814874b0eb21e9c4bb94e90cba236c45894f38ef20acc04f88ab12bd53c6a75896aa9df1cac3de93fca9db140c1fb54eb82b6057c47a42f78e561ef417b54e98cba1c943bf54e78e560bda4c9d4e70f661ee44c954e792e61eac4bb54e58e561ef48a754e385860c82a70c3fb0ee9537e77b8edf03fe38caa6ecef11db207fc71654db82b223f2a6cc159122123960a988e4a9af0feca2454d39df63d0c0fb8fc2a99b056c4b554cba996534ca6654d584fa02faa69c15b11e940c62769030a99b5334a65896a826304a409854cda996534c17594cd1231534ea65814d11e9533e39593a893231efc3e08990a997533c0a994caa99f057c0ac94cea9a31c5440354cf85d623f4a66c5010ab2129c2a1811520521efc96254cb82b2239224ac50109291e0e3a9865d0f0553261c983970a9210e2a63c72b0f7a22ea8b8c75912c7154c2a1811b22e123e64b1815911f1508608d8378a7f3149428f84e8a10318242d4863b210249029afc61724854d6e57c834716c119b65c5866115d919ae33585750cd92d961a48b64a61715042b252958c924c2a949d0c7148122ae318853d07fe119c94988ab08814a4e318853d019a446c45a8418a40f17049f351fb8a6e50848b551a599f6459e0668caca29b02149ad91dea28730740f5859105851c1638282c290470d74392882321e12a8646d8865154127060ac89c0a03314bc20f91449eef40e434c482390463b9607f90189d67057c1594ddd8a06462a4dfc2b302b226fa562c81f10c6197423891fa958713f48384ac184d60aaa55dc4670c621d34a24865d1547407c46249b78e9a14f4318847d07fe197480f8859083126d64db93f1136926e605c9106936f2a8c9f890f7136e0acc16f85430ad24b844dc829f137e51643df89c0954b09ac1349402954743e4159815913792a7e3d390ee953b481c8d24a9989c61ca48a14a9587de1282523d08102ed291601c93f890531c5441449af8e561e8c8b3879e92633aac6b582471da51f9e1cd87e6925f1494521492d9d3e3aac1788ea8925712ac2528527232120ee02180f887bb0f74087482f818235aa415c34510750b7e88882de869f1c94080834f064a1d4c157882e85bf0acc41582df26be26ba415c82b15821eec562482b8f6e377216fc7a710560b7c395914d23f20d0415987a30cfe26b4496892f0f720ccc4dd8a9d12562aec1a687151f3924be54f8aa5069a2a6441d492d90560b7c3d387a30cfe26b4395879f0eaa453415984fd27aa1c7c49687b9126224bc419492d937624ac560482b95860aca16fc2b3298e444416f815d15810b7e1598a4722222b0ca6387a70f6e1ee455f8a95153a24b49ea84d509fa2aec076871522b2053c43a8a451056409416f8aa2925b0acc4958371252924ae38582b3152a0ccc54e892b125a0d0455182af1d662aec414c0ed10524562759c22f0e3e1c74419857b14863ddc0f48ee5049208dc75981a51e4d2b0e94987b90f5a2b0aa63c2b30f4e26fc3dc880113754d7e0ae8a94958f4d7c92b4a47935a1e9c15994c7137e291c56387b310022b02523ca470565531e3d387b90f5a200456189bb06e64a52523c373029e291aa62c5b10d9219422f1c2fb0af50bfe17f83010f89116e9dd85e2811b04fc046845b0181530e5748af50f722bea813c42b204d53062da87728fd7172c3f554bf8b92179c447906f0492417a3f5c5e7248e1faa3e4c04d0f924512924c87b0cd108e62e583d50072169ca0b905f0c6a492201ec03d047152f62db909e909f10c401e84af109d492e2e5805f249552ee1f380808577037c15d5089809a0edc844906aa973224444a93fb0fae01eaa5bc5cb217152d602390faa96716442dc83410e42151c08d90c6a963138c3a454af8e9252b639482c2a957195c2c88720a9534eec2f5484f909e03caa53c3cf010152961319368a94716bc1cf9103a20605daa50c0410101527e0ac89daa93b4484274549b8c6e105a221c3bf08da110aa4cc843071d448e3319122a60f0ffc983538b9142477a939c72b0f7a49cc3a451d5a716475264ac6a30d663252a4bc72b22995256090852ea2770c4c89d549392521d22a48d1d70bd546de395914e89d746dc275548f8c0a5202a46c6630f0d522e39587bf229d52262968142a90f1c7438f889296731efc17b49ef967205644f7461b8c36102aa42c57f0ba21c843a454838e0214baa40c50307f151fe2278694a75b1cac9d693eea7f3168c9fc547d82421d641b8831c80131734306824900111e0683790930fd615d43c0547b9de63afc1238d7ea17342e40c64cb19962362a7f5cd4720060f547f54cb199620f546c44cf19e0a0f54678547987aa39daa3bd2730ddd51d67e28efb04923b1aa39c37301721e94294852d08be13940a55471816609cc8e3546fa0f6185c04981eca8db008c01480bea8d712a416350ffa63a43fc983537d82364df2a34c0c71a094e6604880be9e9314f49834a5ba7323d2452d834714953d261a2834d14993d167a28f490d3a3d1a9ccc34927314e5e9cb852ea747023408a80bc95a3) (ReplayFast.packedGroup 6 0x1fbc8378627035a308a313c23d24d115965ec8037057606fc15181a50aee30e461187f90b9621f42b28c3728320e222b2c627006e15dc3fc887d0b4a159415d822318761c3429385250a4614542f3869d018e30fc5f6844f1bce2ce40604627806e15dc3fc887d0b4a0aec62185e50d5e0e222b2c0370d3630cc61d85a90c4e30e42bb87f910fa159436b86ed187e30dc2e492608acb189c61c8c33187616a434d8515099e159436c9069187d189e28a84cf0dd21bac2b24577857607c480585ad0b4a310439f8c388713088c61d42bb857600dc01d8bd90c4e2fda15dd17b07120aec3a18c390aee0aac0de81a5045e2f64611905f0ffa1fc4a2582d127ae30b22bbc57722f60aec28a84cf0dda159a386c4a529a9189e25284ab107515de3138eb322f60aec3a18c390e1a15dc61b8c3b0d622c8c1c49449185e16b44a145778aee45ec15d84d70dda1f0c026842b05560284973849c8aef1c3461d82bb22f61d0c61c8b23071216b461a8577156e1fa4617863512874a7c9b6470d857645ec3a18c390dc61f0c32a840d0e1a30d43f4c2bb16460e242d6894310a222542f483d50fd1250e52287e9837a2f62386d17b05761b8c32a94e916460e242d6852509b216ec2148651186e184461f87a50d4e179444887f102f20b5c1688c2f256630b2313c2bb22f61d0c61c8b23071216b40b184a50c4e1b8c32a87e90e1a250c2dd84290ca230dc303861122661a9c61f4943a2f61d0c61a8c3907120aec25484ab09ae133c0de8bd907ee0b0c1ea8b1905a230b2386c4a50e1a2f1c3888b248fd3250c4c24627857645ec3a18c3916460e2461d87e90eda30bc386862712fa51ca591c5cb0c57069461146278c4e18243158c3f0dae2afa386c4a50e1e1c34591497d871216b40b184a50afa250e4be8715128551ce1c487ef26db5134a3947e9937e512461783890fd22c928bdc38909b20aec38584cf037e1d22825c3d526d930ce28a84cf0dc645ea1c4cc4127f631041c49449185e1cfc15d8c33025a4ffc39d85bf188606f461a8c3917ee135c2678bd907ee042c1ea8a1914021ee450a4c338a2a133c82543898712310255bcc35007e30e415d82b309ae133c80581bd034a1fdc5ec83f718461f5c1ea805b156e057403d42bb98520aec62093fb187608041c4c2df0e76310a15dcc2929e6080461d838905761fa616d94728577129486d8c3529d216b41c484a902f21fbc3f4812d06822fdc17584af05762c3c61683850bc630caa79cc29071216b425484ab05860d0461682eb05a205d43f787e9057651ca1c4cc2f03fe0e2415954e9894a00fc86d8c34a9b310ac99754d5879e0f541eb8c35273630daa68c56f0bc9532e0638beca98b034c5ec54a381ae30da959c4a909564acaa39c12d17ed4e7602084a7095602149ce5459a892305c0fe8c02a89308140fc8c3aa657133c99554278b9a1f2ca0bd3b30cd14fee2dc93fe8d2315fc2c08690a7e711fc2418ba4a62b129498a50b189de42c25d1c47d09062e8a3cdc4e30f36115a228c55509ae11442975385879e43ea9c0c177208e3e92857c60d049242ba895c72b06f942be93490af03a10c3e188830ea01f09e49f94d3785260a7c57a4af187a245c249cc9391ec21abc7b349398d3e1a947af4935814e2bc2475c48f22551c6e49a815911d51c5e1ea8d368c7f18fc4b78297126918fe14f8293127116ae1ea839e8af31b7c9964577807e0b5ca2587f910fa1f443fa900f0b5608143b687170e3615e42bb863f073617a289ec085089e01b4a6a42418b3e1724120913d0bcd4dc636c91bc86b7296c1ad536d8072505a983c03b27f5493614b924ca2e300fc8b849218a7a248297fc03f29454b1635e9426a06314d481843a18b5e0e82182c1f7060943b610990ec85770b4c15d52ab8c22531201ec5ab0079114e2918452812b02549b84621812a18821d7c545075d45b68b68504a1eb43d4282528785260a4415950dd8a0a4372926c0ab25fd1b1623386c4a4271edc9c24ee188fa3b823e9c0ab0fa544a629c9128a2d714ec8b5453f8a7e4db28f5c357250d0e8601f83a0a0cf1dfc8338442952f0e1c54b51c38a92151c83551718b5e470c0bb5149809a436c21a91eb21f5411e2d4900a860b08d4041928481cf0c1407390469cab0b3c1698e9c9673156429784db02892a462c885810e4126469098a3508fa287a4b1c16f002e00ac047903e823f507c0f3811f028d254e23d8477142924962d492409247042c6ea492188d24c1a48ec2772499246e3db83552291246634694728f130dcc34680b909d651cc3c48e54922b3fcc7fc869d1ff5244e25392c491f32a4427390248a0b14144c894cb122a258c47c859328aa2ce42c6868f124a248c49089190f621974238829f28b2246c48e8953066a027c4894953813e248c49085930b0a244c3288633025a3efa48ec9230f620e4c955809f123a244c29d83350c664e149c094488a0b258c0a989530a0a45c44bb450592c6150c0a9896311f253443d387c112e625bc32e80a908e2141445694f2a9a3443c4b1495382a6532c4a94b3992c6164c2c6872b0f7e4ff459c86928f0b19743d88784a75b0a7c1c752058a7648124b1d4eb12c5481619994d0932353ac4c8896391fa05644b1499192c653a44c8869b29b21efc9f793ad0a320dcc9024991a9d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f169158c3e977b2f143dd87b917792f165db87b717712de65bc8bc50f6e2f1aa8ec4590a09546e3db8b24aa332d743db8b5ea72717fc9c9551782da05bc14055158e5a1ca494a436b86aa0daaa89c35106962caa8c0d21b072e460428255118a4e052aa87c5ff11914ace26a926589ce1d228cac5ff0a06232256cc35506962b625a3cb470f5a1ecc5a14b47968e1ee45a24a5f947e1ee451c429586aa1ec414a833b11a9292e1a9834d14bd0dae1a8836b14952f562eb9044958b11c432e8ac525652f46090836d23291936932864c8f0b1e14514464d97aa1ee43d68bd08c8b193432245f9855217e2a86c07f0389542e81082c2aa130dcc48c91c70a0a501248cc373123202e4273814897c735ac5f18ed2aa0f0dc466c5139a29e0dc42739138aa0b0dc40908320aa07107c216852e9513162c54448938d1a14144495501998e290aa7fc5030e912a262c88692950b2a2454254fd8f761ee451d4a898f761ee45444a85950e1edc54254fb8f761ee45b1501793de1eec3db8b428bf319242fc86f8888702ac22148b586e2473a174cee1116a4daa0c3c18705d1110636188ad115e218c3fd90170881101e20386228aa3154488d54f98c6a26fa5e5cabd0c6a2f2aa7bc72b29eb48bc9575305a60a1272419c6a71e751cc64198730a0cf19748334b2383d2290a17cc345064a0abc1c78b2305f153ce8e380b3029139363208e4ca9d307ec7b553e5a33238c292ec45f0a09471632586f0a2c31cac3d24b79a7ca1ee43da8b8e943b2de40ac8a1c97871d64090855906e2453c92e8cd890130254187476f82364042286c74d0e4a04041b4880911ae23643fd88310ede47143ba44cda2c2143426644138cba1d3429e863107fe407c42c88c508251e0e1b1878295fb4a045e1866115f94a0632f9280a7330c2c18480950a5d114603784d70a5e11449cc5103a2060e82a4ac01b0046140c04053d78ab20b0c15f93d70e0e5252a6ec2c31b4d53560b8816b1b4d2c9e3d987b9164d4f3650793cd1411532e5e68b8ca35704b483851978a360c7a798d4dd1e6207e48cb4f31a3563972605c2db1e612fd65fa8c0b05a6306aa62c1f91dad4d962d08c02a6333bdc1218d60a35b486c14151aba9ba07d472051979de207cc79c4e31a63238c49b28f429c63465c0fa8e4a9c470e541cb84570a0935968d58d651c4607d41018e309c4739140fe8e229acb46ac8d682051ac952c604481eca94751ac22b547389a652c2a35d23b0d02188422c50b18a7242c290dc6810a0a486a6e4cdc91b49512e11d8ea0a8933b8c1008f1ea82738dc9a28e4aa82301149905405816640fa23ac4750736105a9b6c40324612a7654e88c6a68b07cc0fb8e969b93368c0fb8db09b7f07ec6eb4da39b9236fc1008da2a5cf07dc8cd8e0a8813485407c40af815e1022839c58b20e54ace45686c2a12b0c5c84a831ca5231cac3cf527b89aa404a930c5290f32117a2a2c54509fa231a891c0ab2245296e280856686bf4ad41af815b06cb0534538435f82b24ad21adca5b06b60d7c1ac836514c10d7e1af8a5ca4bb1364a0851098a061cac3de9108a467136481c8d34a3cb4b1c56483828ee318c43db8770a3c709dc031844f22f5477634e927aa2f7023c05f5131889e126a873cbbb0f5a2ee2869d3ff0e9142e602691c29887310c5738af50f6e2bda6f3c4fd09d1322e03590e698874d143dc87bb15f53106282869323ba1a3a61fc22d23560b7a61dc7550eae224c8f14c398b962b3261bcd231a4a1d9468f4c3582da05bc14148338eaa1d5c41991e2986718c45ca4c2fa756193a616d3ab0de216d42d988c698530d147cf4c238b3e18242f292910ccd300e02f85cb047642e25fbc2b71d8d2fb6123824f1d852f662de91e4964720d44204985895651aa4bec33b1365250e139941e913f504c0a1489584de507a2bbc23d0aed215e1f3913090772ff464e84af19151fa622786d51bcd18ae36692328aef17340c5456f846e4972253c4a9094a4f7a1c4c851113e22542b785e681bf0e2461494c501be06dc601438981be06c460140df894a12ac1c480df10762fda1dcc6e10c9d0aee2e5940481bf037c620803b0c5630e42d283890aee1fe443e81bd035630a461185cb27f6434c61d417b85aa03ba06fc2bb03e200ec3158c390b4a0b6c0bd838901be30d42538c23037a18ac61c85cb0712011c3fc887d0fde41bc2528c29280a2fb43f483b9079e0f9c38686bf186d1fa62c3939c894f129c2558389008e05b40338031012e0aea386c5a501e3172c2f340df857607c401d862b1872169416d817b0fea1f7c25484ab095e03c406f82c3185918ae0e183888acb149c42b43898fd230a40df8bd918721c3461c8bd9006e15dc3fc887d0b4a1fa461482bb0c5630dc2b28c3f0b92179c34e83888c572f6401b85770ff221f43f48c290576088c61d94190c5515965ec94cb0fd230a436c856512fa46f23f4cbd929462f643f480c917d91fa65ec89430e1a30e43f486d1079e1594227849e8fd32f644a1870d0fd230e24a1cbd901922fb42b28943187225f44c28ab78da246f24c2cc3917b21fa63f48c3e92fb0aec0f8897c928700dc2bb80c917da1fe443e87ef20de169492d8c3f227a308c2e5905f052e179a2b2c56512862f624bec40d085645c461a494381a630a23f4c0370aee) (ReplayFast.packedGroup 6 0x6ec90547898c163bea37ec1f10ca9194e2dd87728b9f0f5c1e98fbd29823eaa1b5c6530c2e38c20a3c801028d063e1b58ad51495061e15393af18762f440eb930f0eb619ec90d92951091051e2e7835f028e061c1b693af18761a6c1538f430c023ef40c78a090dfa4b746fb8b1101da2e3456c854709fa02b48f480a08dfb2dec11781f10f120a845c2881b08d20ac47da85eb0c530f3c24c418f854e3d0c1b68af8830f173c1af8147031e2b9ca728b9916f62cdc1b3872525d62e1450480ff030e4a1c7a181bd1a4a01e46ee8b6e830f2cdc1b38f9f0e4a18047de896512d21a6c1548b971e8614f44d98bf711ae236477d87fb10620c341628b651ef6168431486fd030e44ca0c7c5cf0c023ef434d9559031e0a4c7a1418f851a06940de81b11d8e349473385cb00b600dc2d285e5111e224483787f1031e402c1a6838f1086216c3fd815901aa287c9c18a368b9f051c1af954b03e2551c3c485cf1a6e3d0c0de81b1037e06946928e671f7a3b1ca9585a50b961fe443e85e9079e0f5caa4478982360db405c81d7204242522e7cb9516f62cdc5738789052e3ed42e78b990cbe235446d88b122362e5a2e7d507237a44e2030c5cf00c2063291bc2bb1d8d2be61c28f9e95b33d0c6c280c91a4a01040d592e505012aae2278aaa847703346c24147828e53e408a823b205250242a190f909aa13e42478135202640b402491511a4a515c133846b81a63d0a11dc46b045e08eca7c8147054e3d0c56c8af91f3e544c05c827f04e609e47e28efb246e3b1aa89cd85054e4c360668f42a46f18342e6829901b2034c4078fb51a4a21f424c83cf07ce0fbc7d58fbd0b46496a91ac1f101414416031804123be12348a8446b847611aa424c17f045908eea7c8147298e53e40a38849220a3d0c1c28f9f047655645fb8efb123a48da11dcd85205a5564082824304763f1491a8ec6a20b2124882955902b227e4154941f261a26ea91bc61f256144166c2902d2806556427284e7220a19f4930879ca20b05640558a2690932b9c4248f4317ee034c0668efb1a4a3614a11891d00c616247e2819b047a3b1a424cae716a22cdc1ac8f9f10920aa4a0f95509093361405580c7170a349433e8849034e51d25b0d4351f79051e40081468c3f187ca114147aa8e53e40a38b45972a28d60ac8a349323033c6c2478988fa2dea0a3c789022a264405c814715b12be6a898b4516c1051e0a3834302b22be25a2c34516892be64fc89ed1472339c8784ad996a22cdc5048b9910462c424c8c78908d70ddc7cf8ad915f211ac5734789822a1e244c88b95176e34dc7a182ab03e244141e784772a9144160df81bd036206947de8d251cce3b1c2d2924123ae1c324c8d1051f6a2644aab955aa20b1cac2508c81285a441408a87892ab248dca0191bd0f4548de0a09236aab705645bd523789420f0408a8d850286498491b8ec70476091c7a188491df5556657381591399555e23e8fb4aa8f12747da9547176e11a45e05547893a3ed423e954695f32d845a2835915f15556aaa927d814e49f2aaaca6d0156293aaa8d5511df5554ea2a835eaaa32b9c0e482b2a33b03b4278919c97ef08c411a823717ed553e30b8b05012607ba005c00b0a5d553638a8fc6aa97195455c8fc2aa9312847da54f58e5650b4a7a5547893a2ecc2388fb4aa8b4fb41af4b658a7a4f62545ca6b0c6229d2532ca652a8a2d945ce4a6594e62a2c1a58a64aa8b0d5c1b18b52a9f320041af5061845a4afc5e7cb0521c52ae655c8bcf29f22ee2619cc3316f52afe359859f296d2ae6aa28abf0c622ae26e4c58320c136fe30f875e9b4737246d181f31b7d22fe1b388beaa8b18cc31b8bb6aa871d343f9554186ce26caa9fd53f147618dc510553f8c6618d4511553baa7654f6319863516fd54ee5cd863716f954e65018413140954de5b8839b16f94b661228ed2a327464c571c65f0cba2b8a8c9cb870cc62ba2595d2d916991336820919288d70d841b38b2a88cf11ac27b87250999104e2338412899b19741df84cca5d7198c23480ab25d554d65898715171d54ce3188a0297ef3f145fb8d84a51f3ccc1678e4aa38b00dc03d928f2a550a9615291c4aa63183402d85cd049254be0c693b30ccd54b61aa834b149946b60ca91aca8cf16bc0bc545b9c9a10e28c9d193063926660a9899884831a741204abb8a7a2aea9c6c7bd28cd4d6e2e6945a906f1d4c41b51dd8a464d6a495c75d27191ebe2cf91dc8b57168c2d545158a2a24aa326c64d0f5d30ee1ca8c3aaa0b1d64a82552b806e40ea813c04d204d114e28e8452aa5309ac86054b9812e19523c7c6d90f1d43fe29e90fea8ef00eca5c4abb8f5a2aea54cc72d1531519e7119476a67b155499e483786ba20da9adc51728cd2b6656c935aa4971694925408d8a560232a38c16f28e11fce27887f2aa4f08fc1fc552593fe0d244d5417382e646b221ec43d23030954a13472f8e5e4ea2221d0cf0291101e331844283bf19cc0ef8406a11b11342744c3b8b0a165c8c04bcd998e1e925e5c395072e49725e4cc3b2119292e1b58a4b14a5048e18b812306392af65e58abd137d2f1e5e48bcd0f5a2f1aa91c2710d315486a149020a8a719f49585393a082514a91cc493272544b63968d35208244b2550c663154248e2a8fc4a5275643225e4cbcd1791)) (q (ReplayFast.packedGroup 6 0x1642068e6712ca3ef421a8af11f5525960e1805c909306240e8c1d10c1f06dc02e45cf8b82486a20cc1bb00b90e263058231230e203a0e8cf4303a231fa1b5d0c3113908ee10085a9289e08f444c889d20de41fc92b8001208d07467e18f431cce08042d4805d00b210342158fab007e070c7de86b3208e1fe43e8887d29a1059ea548a4480bb01748cd8166831310bc02c405d9f86059c692805d03e2534c0e88fb503124894110822f1d8e52f47de905f248e50620c4cfc5113606220e8cd2500b210342158fab03123f149128221045e3b1c82594bd1f7906267d585a71a4a016420694bd1f7a051ea1a8a452776377202ecd251e8601747e181671a4a3d0c02c840d08563eac2d38147297a3ef43599435071229120b3cd2500b2059c7a1842f00b9059e7a18d2500ba01642068f431f86399c2d482011a4a00dc82387f90fa251447e281470b9e399c7a182011a4a00dc82387ef212641bc91d913d1df63b1c305805b0462073c4d68189056609fc6144147813e01660a3805902ce088c11d8041014202140e889911f6907460b3823b00820daa0b3d19b047607447da8f430082059c05080851a6d059e11d81d11f6a399c7a1804103e2086404b8efb08323ef435f8167079e183c7d5839321b616ec8e1896510923b1a4b2c2310cc921260b6806720664be409a46658b4a172c386888f112241bc3f8818d0cab000480541678d7e52d47d583d12922059a2b7c56f0006402a20cc2191df607c41f58fab08323f143648c3b079e0fac7d5860f88f645c220cc1670fde41bc84980090cc907467338f430082156c0e882c11df621247e286cd0ca907462ad84610c4a07c410c8efb10923f1436691bd094236141e783e7046a020c7d5816725fe45c43f78533255a424c44081d110b6183c20c48498af23ef42d28849079e0f9c92d8fab11221fc40b34849846e15e47de86a9093252d421d8fab20464e240b345798dba2a5211dd19b04750dae11186e52972028211dce670af23ef42d2836b1f6a349411d82231902321442483f5009a16ec8e191450c26195a424c3d70ab630ec3298ba30d9e3eac7e285c90bce2244425847b148915e62bc823a86d708ec372932c8477466c6928f4300ba34947a18e67006e156c11d8fbd0b4a0dac1e788492a5605e40f88e31058200640248df7286e51348668fc6909316943fc887d0192496c6c289651f890dae73385a51a4a3d0c25086cd1f8a194c7d5943524b6223c448906f0fe205dc06481f11c6236149af86271d8d08ee7338f430b621b7411d81f106d508ee8138fab0b5e156c36e84a1079e1184312924125fe45c43f78533255a41bc84988810192216c6c2841912ca10047e2856f0c4e3bec763826f2331016602c81bd04750c163fc887d1bb908ee02c814715b23f0c7a1855b04763ed435c804126f63beca69860b060a0f3c0dd8fbd0b3e1e240d08ec6860b156c11d8fb5187606ec37c423b9e8601049bd94d3060a0f3c1f78ab704750c16020937b1df63d0c7e184a1093221246c281bb060a3ef440590d5034248da56ccfc31e86399c02c814715b230e46414d3781a23612641cf4318ff03647da4c39879e08041f383ef1f563ef40bb86b329212b667e18f431cce080456c8fb518721be461dc47b27e530e61f58fab081e11fc8b84ad98ab6128424c8fc31e86399c21d8ad90ea24c346c24ad98d3608041f586d11f563f140bb86090fde21ec9ad8665835e3b1a02cc0590cca34947e181b51f7a086c025933101423bec042860b1b0a2b640ce8ec7048e08e457cc89b1f552b660ce8c391d8d199602c8147009619940f882c129a51c8e0f894bc8ccb3d0c692855b0e4601747a18d250cca0f3c2e78ab79f863ef42cf8f430d66012c04280a104223bec30587891d8e44f47e286f124b6172411b849d111e10ec92447898462172c2f3887d101d19967a186651a491d4690684a08e473d0c6928fc300ba3d0c69285cf0ab634943a883cf204e3eac01c8ab71f8a1c8c02d862710061f5c57c47518b9e128424c8ab70d3610ec7e2860908d61c8e0d18ec688d7189c9d9935a80b334940a3805908d5199625084992416173e0648d8480bb035c7da40599f86399c3c481fb1df602240f892291f8a16a46928059079e4cc4024804d1bee3eac0df8fbd239a377444894770fe2015c02d93b51b0a3b1ca1b94a504ba445480940599f8602249148fc50c1216a401b81630ab631fc64185cf1f6a4cc425084990092013434d86eb087637dc7d58fbd07222b641ea85c9111e2244a3b857d10f61fc4425805900ba19949da944d073e1c8c3a882cf09da1bfa2e7c0892452173c7d58ba5809a4cc22e7c5cf1f8a3f0c3508461081e2e940df86ee8f13399c2d48d250ab61e247da892518761fe4813887d1f7a3dec1e78d369ef73ed42ad84a10d361b648348fc49a6f37747e293711a6d377634e925898773eac7da855b1a4a16a40bb87f910fa2b6425083cf18763ef47da855b018e36149b8815f02b63f1434e8a0a987705dc3fb87d7006e30ec0d48ec69a6f031c6c24c3b80b62be60ad807a95b31a6c37586d91f7a3f141ea92588f13399c56c8fab009a16a469289250ff21f4423d848326621e2431e4ad99cce34941e98ad5881e45c2525c1f1113525a62de86170426195a4b2c6cd237923560f893209093) (q (ReplayFast.packedGroup 6 0x16402e809f15e20b7a44ac05900ba107c21680d3081a38ec79e8f3f0c121a7c492889513213dee136830f252d34de1ca925c912b07c479e869f0c12311c6258c3f01120dac44a8eaa924b16a491f8924912b15cc454436b912a490c56c812121c5051e2d4945080bb01640a3836b00b92bc61008f7a80bb0b7c3788c3f00ba38ec79f8f3d0b523cec1608049009a374479b83d51bba2244983953e80bb0b7c3788c3f1116180c5788d3700b940861e783b69a6f398472f859f0582013472d83d524b6223c8378627110a1e02578c2df187e08047db8af10b4a08041608049009a37cc7d283d524b651dc02d878105320a441378ae895b309bc9b4436b80b2051c0f880d31c763cf479f8f3b127216a484089250eca1fe47a0887d1bba0f3c1ea942f1e6d051e02c8c3f0112051c37a8ad906d60b7c94c8d371e723cf46238f3f0d42182421e8d6b0ae622a42a1855d157134de02c814715b20dac69b8f7b81ae3eba69bc05905be0804614c0d71cb90dae0f88c291e7238ec79e8f3f0d420daa614cc290c4e1ff43f880d71cba24947d74ad995b206b47554c83881e3cda63fc0cb1ad52b660a38ad91873035c0648d7c9853035c7d84ad980b2051c61f85d301ae3af22e9c26f0ba5180e7df82011cc5051e0a3805b204e016461f8ad90c0638ec79b8f3d1e7e1a7c3048c291ad61f2c12a94270ffa200c21d87d70c0200dc160849b00920f3c6e8930700f530a63018f3d1e7e182434f8c4705be4a6461f8089058218042b9929711524beca8385430c9915ce2e6822f04e649a42b98a6295f31734a0b92688cd705bc820940e8c07222c301866b15e303246c0466b85be080402e4603987e02241608015009219ac21d8af10c060fb4814849c8cd70b7c61f8af91f7e189c11e846b100a181c41f81eb0cd609cc3be8a6295f30804731860908d52bc624c93a310492b6681381f101a638ec79e8f3f006e4e042d4869f0ff21f4439f8188956f1ff4402906f110e20fc40b8a418c76199c3d682a08f031e0470a4991818e35aa0a3c1ad028d222e35b86ab1f7d2126400864c8f5f35ac1008d808f033aac1008ec086d742043b2873f1e8107060bb888b152d062679e8f3f1e8218243b2863a828f034c755405d8192355202cc05d00b206f4692405980b203547da40598312051c02e80591f8607047de836b1cce1ebc1b58e67043610340ce8ec710921e047da4849884e3bec206842b1f56412c12385f11b091e06a0c88911096291457c45f184d61b64155436b884e3bec305840d03f617c469281a71d8e172c2138efb03f6182c2cf8acd1b0a09ac03191df089e3ed4358836b0c7917c62cf840d2a561fdc3fc88510fa2291431e8fab0d6210ac7da41c1828e017402c85f11d8e3f0c0da8e67084e3bec0fd88491b0a1e043f78925038121264248fb501aa0702424c26b0ba21b4c6408c8528fe10b422795290a0a51b43498581207204fc4d7442784be18744b2414780ba01647e28147084e06cc4248fbd0b923494206842f086a3ed47d594350d4e168c437c45b1489212602e81b5084f3f142138fbd0b92399c2d2814700b2103421784351f6a3eac353803f07a24ef2213ce67028e3f1402e8059081a06a4763842728ea10bc21a8fb51f560704307c5af007e016c1e9941524ad109e02e81470dbe109c30b8a40884f051c111805c828f3f1402e80591f86109c0a3860f1df607ec989460f836607c47e18c81190a399c2d480890a9222a4117825d04b23614763805f0c1e3ef434e94b68c1f399c2a481f10112320464288a904b23b1c12e8d85045e017c2d48609081a495c3fe860f1f56264421586a11f69183e42585cd02c60e4401f83a110f221bc6d94147884e07c47e28fc300ba01642068d250c1e212477d81b51f7a167c34e8147036a3ef4215819d1f6a3b1c54ac3d7297d21267e1860900ba0164206819d1d8e21247de859f0d3a051c4c8cc81190a2642307c42703e23f147e1860900ba01642068c81190a399c2d481fb1df62a54763860f1f7a1a740a38991885626447da843d1b0921be25687110df621bc7e3499184ba02244c84a959f86109c73381fb1df602242d481f11f8a017402c840d1902321412c85f11f7a26440a3cd25028e3eaa4c8c4331151109e7e1805d0c1e3ef44c884270f5f06cc692442793223f1402c840d0f5e227442682b1113241bc02e8c81190a29147d58a951d8e506482f87cb1f6a08bca3a82531b0a107421382091f3e0c3ca0f4a95833a01724c8cfc500b210343d7889d20fe399ca958d2505622264837869d13223b1c38687cb02ee0f3c6c28fab00c6455a4c8ce672a5634940d3805c92cb082c8bc4849836a01720e0c1c11a49183e0df805c8be306a402ec60f00b90746447889120de212c0c680010739017602e88491f6a07447a180591cce25947de86bf132207c47188221247610d48cc8ec71b0a3eac11783d1249510660f892aa80bb21247da81d100ba0164711841903e250440f88fc51e8610346408c851cce38c421a8fab007e16bc2f88fbd07a20e749dd925a8be310dc2129055061e185c0b79199008216c40d7828900c6060c80885f1148110664248fb51e863f1435681d100ba01644c884191f7a2a5477d860d086a3eac0d083d10b461e247634a959322074402e804527ed26464248fb503a2) (ReplayFast.packedGroup 6 0x38ec01f8391045e07c479e869f0b5218240b18c47189631146248c3f01120dac1398eab14c617343be8667114e229483f90d5109a41d4443817900c2062c1ce83a10c720b8417182e509de1c4437f414780820b0461f40c5800e016402e8cfb05be031479c809f1e7a3cfc34f86091c76051c6b5843d1d5606240d78f3a83133cf479f869f0b52172411d8f37031222440c88ddd1e820f3ca1741899e7a3cfc34f85a90fe2221c823818900761f346e84147808216a42bb8f3707d6421c79d83cf048237743b288911e821fc43e6904700763742062c05900ba001c67d80411e7a3cfc34f86091c76051c0628d6b04861bc479d830500ce3aac12a94270cca104621d83ef879e126a182c5a92976020479b83cf060a05da121d027035e3cdc3e58eaa828f16a4206842b0c7a291c79b40c580ba001c67d806300823cf479f8e3b0b5252ec79b81770ff221f48a883cf07de377479d400780ba016461f888b018a388c37a8007028e1044301863f181e39742e982428c7f10443018059187e017406286f5000e051c711888b040231dc32a85d3a53207c4020808902de018c2a49069206609cc531877d070e2e7466c9328882301646148006828f1044614400780b2017461f800703e218fa003c0c5000e051a121c0d11aa9051e06c8e5c800f01640628007028e090c7d880d11b05090e02c80c5000e051c44581ab0caa03642d482431d7a35f42e6805f148205dc7d083eb0ba519567d780d11b01051e02086f5111630fc0448063028e3efc7d881ab1d8615dc7d383eb1f72421c1e78665045e4d5405f8aad0a2e2bc4582457791322b520a3c041187e388c37a888b0356051c1f586550aee3edc76088990cc9195611e80d91d7915de2d4860907d62adc031808902de290482380010076174c2bb82730caa02f421d8669114e21ec86a881724ae2a5c75c465581724b745d08dbb1be20f3c33245778aee2bba2e9cfad296e3af20a3c147038303647d74147828e174c75d8fa1047a07041398577a81215da2e9c5a902ee103c44a8ebc800f031402e8d1b000e0344656400780ba016444580c51a36347c690800719ca0b7c7118c3f0ba6347411d8d1901122b64036816f013600c48e3826f00da05bc19c903703364be48cf457788f62bd211dc3d115a9001e2d4860902c6173411e823b1482103c82381751a320004003803b24ae33143fe87cd110e21e4691870f0c75031602c80c520460164062888b00ba195444e8cd30ec215da5e1ca630b921df46114761987e022494c81f1181e41a41178e61085a107c139836b14c638543be81c30b9a308c72f46ff8ec21bfa44ed29903e210b420f842b111630fc044820118ee347c7d28041007e16bc834889d03562aa63d7929903e202243c082891b660c3ca0781ed203216042c8812720ca501c6d3489d987e022494c81f1040231dc020842b1f4a10b420f840d06d61e040e18fb7103a22661e79150903b16bc01f839d27761c3240cc49322a1195602c8c290189051e0a38899113a41bc83f8177208e3aec00081cd847a495a062c1cd018a03346c140c580b201740e68d21187e010430182df18f6398c44580c51d8645441e783ef07ce3ee47d38ded0e1903162b980c4839b016402e8c3f039a18fe16f82c10082104666982011a3d07360e684110aef03346aa4411839a3984304805d19a6303c60881f100b2222c61f8577018a38542e6823d0c7e09cc72c877d152e1044333457780ba07342bb8cd2882320fc40e41cd83e20164445805d039a10443788819124a090c55b85a914821952121c23d0486357a32ac17722ce19541f38aa9242a128255bc5c90b9a3afa492c0cd1b0120660d591668823409c0d68411103236047d287cb8f9641f40bb4819847a173481385a9148205dc32ac0cd1af5104675d8d5f02ee090c3f88819071a0a820e6c1f100b2222c02e8c3f02de2f0c2088c791a3e249455b8ec1047a18fc1398f990efa2a5c40d881720fe435443d9257039a195231fc06301124d5405f84490c7e150ca614ab780c631e40f88c3f011209bc56c81af017e3edc22485a50c7e150c09784a11be60f3c1f3803b24b6475c9c0492580ba347c2bbc1c30de1104602c8c3f02de01745e1809b03e2222c30485a90ae60314208822f04e607041cc85770b9a29048238001156e495a0e0c5a90381104661f888b02de2f0c06285a9013607c42088543025e12841e7892520c208f4a6150619d7e15dc92d8deda3ae05da492c5a9204e0fbc6f68ce5270222562e6823d1481104661f888b02de2f0c0628089082207149aa925f00c602fc224863e8aef3aec67283e722a110462d48609013607c4813892502ee1fbc3fc87f120de21ec3e88819028e18ec20887650aee225467240c5811203141378ad900da02fc224863f0a32150c326879d0bb6066a31fc11502de418409a830f0c7e4b725e1d39d17bd2bc65e18848838307042e68a4102ee411c7c98001152e42f492b4a418c121fbc3fc87f110f61f4440c8a4083833aec0e08eb8924b346444ac3ef22a115de2e6823d0aee0a8440386668ae71804378405d80b2017444a8af1081a38ec79e8f3f1e721a84304892503e2311c6258c3f011231fc2b990698a9222a22b9cf3d0c1230fc13785731d5531fe63f8f38a047180c614c09f05bd2bc644a8c29112a)))) (q (q (ReplayFast.packedGroup 6 0x1be22bac0c719f500ee08d8c4b244a027c04491dd1e761a6c04d81f11c7616a462385751d5607142e591e30bca35ac448805f0fe252dc805825100763cd46e8812f061d15d634d85a9227a062c0d5913519f654ac3fc87d110fa17ac2f283d50aea3cdc31d90bb11150ede2fb86d10bfe3ce41db8c8291171d947a04879847233ea424c05f296d1f2e61f830d0aed173e0b5816f187d15de61f861d1789085e0b585ce8247001c02c81230aee085a3b0ca8514e515de2a4910f0aed180e2c585d5290915de3b08099013e1934a73868d0d0a07b461f87cb0aee180c302849e8f9705ac04f864d05be027414c8b952a1205545394761813e0b7c14e92872985085e02c800702461d849f682168f032ebc3dc8ba8842f085c3c082e50f962124346849d10f206dc02e4879809605ac042827f014205fc5e44849a9860a4c5ca8b7d08f6067c11a91bd1de208c475e47cba796085e10b87818d6e1b042bb917d1f5d085e61f80890c3a05bc1728781045e539c138827504ee1a3434481ed188207c42fe888b042d1e0661f861d178a0aee8db835e842f126c5d08fad1d7a35f47ca8217217a0aea3becf731cba0b3c6f7476180b2048c42446559f5a3af47d085a3296d180e35b86c11f5d083e8398c3f041e17543be864c8aef1adc35e8fb68247001c02c81230aee12542a4809f013a180437c82df0cfe48946b286030e56155c852874909aa18f42968799028a0d7a31ed019022a0d7a2bbc6010df2122404f869b085615dc31e81b7031118f604f82df092a180437c8489013a026434d842b0aee1954301863d02d614142a4866504fe0d7c89094f28ccb430444e81151eed19560b585050c3a213491d81ed04ea046c43c457785be30fc32a8665031648ec2d18781180615da338c3050736532a0a3cb8b0f562e22091c007024601643b0867d0a0a1cac33b86710cfe155c368898702d6012c42687cb0a0644242e090a5198e025c017861b028e18e445393a8930f19c433f8c3f245646dc3e5849706bd1f2e36894552445174e69a859b0e9212a4a41412382461d8215ac47722d1048e00381230da2016415a85d30f962476281889b214a1d240db903c8f970ad43688673812e140c34085050cea19ec025816b02fe486c69a8749036e1c04017871d265e47341fb933309ba08fc81987ed025e03a22e9c0070f96048e0038059056a19cc246891d091a025c30d81f1092e19a428183cf109a1b44025816b02fe174c2c88619024643042ac86388247229c1be838d024655541ad8d788c7343048ef811526664c5449345d38cd21a6c34c8d350bb2175c86989810182174c31c49818ab2527248ec89d0d32160484f489d8afe427a339d45500b2001c36887510932155422386790ce62274452c2df071a0a440c8489d8cd20ad4426804b02d6025c453866902fe22741bd88a4914f448481648a5a8060d7a44ec16b1a6a046c80881470a8e47dc903874909aa36a2334c9931316261c3d68668909b084491242b58ec20ad43408505187e09dc13a8271011205bc368884d092e222a44ac7070af5222e0e2950d00fa40cc43cc14b06bd213615a87cb8d021ebea2a8498856b0ad43b0c6010df10ad661f861d011205bc3688761091a140c282818b0d32437c2bf858b0569052e890814a856b071415a87208ec31b4461f922501361874915808902de1ebc905848f0ec2151c37f837d1b521354273912125921d223d7c6990932162c2ea877d8a024854a4247618da230fc30e922b0aaa482c223848f0a2a0c3c37fd1cf06bd19a64c9896a8ccb396c1008fa48cab018472f463f8182453c48e4235846a35841188d5e8c7b31e40fb8c308c7335fc6b08d811abe182c30fc59f0f1108d611a944a8c0731dc0fb80de8ba70e34aaa45778f5e355215ac07d07ce4be415a405d987201722b9ce151aaa397c9b28e64831718742ec9522800f0164003818b0ae6200479e8f3f0d3e193452182e50eaa1d5c3ac877b02d624a479d85c9184608bc0db819f19f63aaca9882551da6187c6b542e592de263c3dc898085c70b94171443d8b9a54ba0c5c18b000e016421e8549221e1524445804b013e429416f90a3075e1934521892f0a5a1d649948ef9071a54d45cd443d8316001c37885b7013e427a1d0c5df22c50dae0478ad8860b2ec45b742e5a1ce1ee43d98bbe85c72dfc5c087ab16f50ac67628ebb095e36ea0c5c18b036e001a0c5c18b000e0164025937b05c60314142888b03721bc457d86f1018a0a144458ae905321eb415880c91ac2360ca988d5e85c7012c9bd8085014207c40dc80d30563222c6768d1f1a42347467282490b3e182c2e49117101d090e52187550e56331c97c85df0e4209062698748835f06bc5cd423b8b3e016ca5b4009a12600220d7d2cb171e54d4a9b8fa8832349d4575418b833e001a0c4c0d322cd051e08d904281a32df423d94091729031698c8237046a360a030c2011f6d017665680d11a35001e02c805d000e3cf479f8cfb0c121a7c06280611e72051c6b5843d03561e020a3c1f1028e3cf479f869f1c7616a43048c47189630fc0449069045e09cc1378a631d561df42e68667114e0ac40e185e51e7501860f88147081a010479e8f3f0d3e38ec2d48c47189630fc044842b083e10b48348f37045e00fc0308aa9035e3dec5e18f3a80c3) (ReplayFast.packedGroup 6 0x140c1b5869b291e029c8c5806f23bd15d601d800713161b6421386d300b2027c16f8099054e15d40ce81a706d6199444e83d7060a19f43b288488aeb001c0d88007054e00ec4c586d92992109c3698059013e0b7c34d836b0aea155c33e872b06be453c0de809f05be0d7c3328099013a103444e80a70aee0f5c867946d017e50a415f9121040e414c8858da716362c243dc8b188aeb001c4c5842700b200ec04f82df0da6199436c836b054e026418283d7037a2272182c5750609262e00381a51315059e1ea81669317262c4c9c1b1000d18b6676862d1a41262e00381bd1315263e45094b69317001c153803b0c021bbc215841f00b2027c16f80990a92103434d889d0aee4a5c815811b2656026404f81eb0b0221bc83489878ab20d7a437c4d921a515de33281230aee22842e583d510dd2476a84835e913b2f845ef906911152126065843c905f398c0fd8ef68ecb01b48ef45778aee3e9222ac4551f460f5c68c424b849620ba22ac3d107a6347201dc7650075029e0918665114210f444e88488077016401d80a705520a9c95384550bb2066a22ac42705520b7c36c836b054e115433e914d019e10f2450c59f0b4a3982332c6651f6d14c62ae955888ab0aa421386d9054e1b4c0de819105be0dac44e8085229a028422a8049009a523c298489d824610f412380cb19d9092e1258d5f048a3582125c25104963a82445ccd31a3e07ec676487981c203e2417cd791d72091c77648139c4e38541238d5486d70dac7d74811818e033c00247e39dda39640fd8f988fa32f1ca6540a78eca029a3e5c5f703211d960d8803a8ea3172431f46d188be1262344c79d27fa07a2342d4ef1645029e01d82a7014d19c613387a28247048c76046659cbe07ec7794531a57614c22b8c93514a110f63398d80814f016401d86010cca0b7c05386710d0a06f43bd869b034a1b442fb867302461a2402f85710b3e10f47dc46d19f7e3bd468f95311d811a262fb86730246017ca5b8fb91a3a54c47794685832206942fb46718c021bbc95382df010a45343e380a1091a04540248041009a4aec298910d148514c617185311f6e347c7d283d50ce215d65d885750f5a2eb2298c5770c6e14c2339cd5503f63582332c2a9007518fe2d2929f2a5518e6453835e8c5b092467245318c7a15d2103c4a51bcd06460c8927702be2bda053c059007618043779331009a0104024820b01121a6c103822f04ba096c12c85310c5a3edc7308d1f1f4a36040538ec08c5b0b8c16f869b0c5a18dc31c8517012a4adc86c82e3093210ec2ba863d1af63e9ca138eba8c7b19c41cd8bc68c7318e424c91cd029118e622f84e5029305241af4531a2de503c3d042078c021bbc998804d00820124105801d05be02240e3816f08c20a344b285810b125404171863918ee31e47df8fb7040e37cc68f8fa5115217244098811006a14c443088cd02161f8c3bb93cd02be28da31cc9650b1216040b7820b003a4cc4024950105c64a5c08d8591011240ac310801905be18dc1618c1d06fa156498a87211b4e2c545938b248bf73af467280cb1abd17de2fb8ec31d42093c6af45f78bee2fb41248d828bef3bdc12a8d608aef396c0fd8eee86d73bc40fd8e5c824738540fd8ea0814f0f54925403b9002001e1b580a700b2001c09185771e7619343468f3d0d5e08bc01d85f71e760f3c2f5888f033e06dc8378eab20be33ea2fbc49f1e72173e9e18ba70f0211b45e0457786d6029c02c8007024600ec2e785d10b6e19343468685188209fc6b58605037633ec24f80cb1e710dae0538059000e048c30086810df23cec117803b1e7a0dac24c867312390dae04f842b05be3cdc0cf81b710f23aaa053c059000e048c01d836b0c9a029c79e40d1977a2df2053c1b91e761abca61884d1da61cac62380d10a92027c16f81c9076e046ca3e87590ec24344053882e876f2d74a7d8b5281a33cec2cf86af109a311c62580d10a06067c0db820f237a22843ff91de81a342642508f3701a23ce21b5c60100b2001c091803b109a3b4c025836b0cfa141437c8c471896173c1db8549013e427c31e85830eb21e640cf857b1e6a3aac5678f268aeb2ec45d5436b8cd200ec4268f3d1e76167c37c869b188e312c2e783b70a92122404f866506d50ede4268f3d1e76167c37c869b188e312c1db8503091a067c10790c123be114c31c914d022a228428c817f24650ede79e8f3b0b3e1be434d875106d735ac10781a10ae9083e6b58eab1262212201dc20f0c9a083c61f803b04e23aac13b8d6b00be09d41178f3d1c7616a4044861d0b9e525c344868d03da310404f849d1e721ad45d094b70bf63cea107cc3f007609c475582771ad6017c1178f3d1c7616a42e7869b296e3cec34085050cfe19ec13b8275011218742fb86d10bfe166c79c820f0a9202741b5809f03d90dae79a8089188e312c08d81d720820c6c38182bd1e821d943e4814b1e6e4b2c54084af01f23742107c2e32982320a01dcc3f1e7a15dc01d820f236e0edc79d86af29861d840538d6b06d64d5c0e243b7a44a027c04d860522a6128479b8f390d6a0346068840f1779083e107803b987e489404f85771c76311c625803b0cfa1cac8db94970c7e02543e5830f1ad63c9c09795551ba20b3c52c403b987e489404f809b0aee3cf417183b70076)) (q (ReplayFast.packedGroup 6 0x83ca08806305be1414003929d0f32021402093a30142191c21284370f8a020428185d30b324ebc3af420f800e466c003808d0d9e1b240e2405f800e466c003808d0d9e017c0c891990469017e003820f04320234107869b000e1b243668395045e017c33d86110502191c0b79055084a10dc3b74281800e023436686c90d9e1a6c30882e30cae16ec2dc88b9060a4b2c31e8f371d7615cc7d1420f811a1a0400386cd0d921b3c34d8611041e192432588130052186c14043f392ea259c3d589708503166401181c500820a04117805f292a020443787ff06be0db43af852f2386050c27283f29027001c04686cd072a083c36786c9038a0104158463989fa1c743a442b1812e18e202fcc27182231d45f7805f0b4a52da107c007011a1b3c34086cd0d92071430882df041e195c21a8437056216640118799253a0104a4a808107e6139427190dd280e049c0a1835e8563001c04686cf0d9a0b7c1078799253a3cc43649227050219ec90d8007011a184432b8437084a10d415887c50fff0454a1042b1800e023436786c90d9a0e540e2869b0c2214b438085d30a8a140c3e88305226e0f4415892f30ae735ec9b28fa8841f001c04686cd0d9e3cc436492270d3616742dd85b91172083c182857307a20e5e0f98eee872b0e541cb951c811b1ffc003808d0e564ff482a47ff8c9a1a9440986f7011a001c3ff82130b7a185c21786569027001c04687ff042616f415390a910411ffe352800710261ffc21786f69037007c8c14813811a001c10c808d0ffe1a943f581c48fff001c0468617054e25923f5c08921211a96300864c8bef17dc35247cb845202148a5479ba336001a352cf3f0d4a3cea2fbc6ab0d7a3ee22b7c4570f360f1c8b1408d800e466c046424396de118c5c2408d8486290c3aa80070c2617dc046856f04961ee42178e23125207140209151013e22e432847b98e5653dc9578503210e2f623cac12721910e8683b83a08bef090c04680070c024ac437b81c5085e01042fb879522a2476ca2147958a521cac4978557000e08d45e587b90f2a140c865479581021264316c06908bd17de0208285298e4a24042915123b602f2121c64d048602340c882350c021bdc88281c48487023414280850506001c33486010dee071421780412512497ca5d80810142140c24683e10a2a02f40a084e92a2a1cd401692cb01f25354476893f02ba2502046c243011a001c11182aa848717dc13387a30485090612085de8bef0a2c121837306bd090e326808d800e1b9471186df054e0aa42fb80850c5a155c49787a30e564ac404685190a5206f409a804927ea02848ef86472462090c3ca81a68c5b001c37282a70322263c0de862c8bef001c3728e230dbe0a9c2fb87cb0f4653bc95887b906ea522495847b98e561354272922f0bbe069c663479f885e53d23cccc0f188e07cc06f4795931e18b606a862c8adf08d41428c42846f08dc150881b102e41fc849856e818b03145f146b59e6e0f5479d405d80ba31fc67d4689828a4bea338cd8103ee35822bbc59f2832182c89f4189a34a06244c84575879e1282275c0d51f5d10f603288c0846b08d449843598e56290c134879e849722742bb41afa07217543ca868e834f16642ca893b12661ee449b418da02e4bf459b403b8e561a22003c0070362063402c81af013e0b7c003803b034e092a01dc18d00b206bc04f803b000e13ac155424b884e0d642f8824a85cb3edc34f8fb8831b01640d7809f05be103401d8007055615d411781230c9a19c421e805f05ca22743cc86650d6a22842e586a50d5e10ac0c68e611f7e3e943fe803f0d1a212c910849e8f3317f43cc8597072e224c69b42e580760164326822f000e15dc1728799109119c61558ac10ce11e662fa85fd135e09a4a8041af932606ba3c0c6a50d5e3efa3b2c5810b2201242fdd2bb0e4106be0d781a5000d13ae13083938f4619321acc88b018e10f2125c36b01aa222a0d7c03b00b2001c3b281af0942127415585550782025c04d820b0c0a50b4326872b0e9206f4a1c83930b7e4cbc86991c30e3a4494125889d1302262c341837509d5092e32685550aee530c4c586830bed06be02c803b0f021ad40038765055607c410580d1298606bc28181bd0ffe0fe41ac83c523bd06be003805900761e0435a87650556082c32680d12986290439585570aee0b9404d809703e2092c3cf81bd06b2322c8678515040e262c1da8741035e0ede0af8a3486b351ec2fd88131142172c31f8d1b19da32b423b87ea8497016401d86b50c9a0344a618a410e56155c2bb82e50a4a1d643cc83b70496433c4c584fd13de0ed41ac92f09483290c294898f08d2157423b8bc1155a2ea24c7cebd1de209247d8498b9302295244ec89d0f6e1eec4c1489d92ce1ed44b84781837e001a15ac1af16f20ad43c047a189022e8a3b2c7650076001c250849d07820164326868d0f46290c13392608ecb001c02c803b0aea08bc1519431003a0b7c091836b0eca1e8435a8849931e19923d0c03b00b219342fa86050bfa2e8434695008ecb016c02f888b156a10f235ac6b51f5e1abc7d646b58d6a1aec7db4577931a25fc3dc896c8aeb109c105808904b619343d08cd9281d029e036917a8077001c0d280070362016401d809f05be001c4c584270da61b642ba82a7037a) (q (ReplayFast.packedGroup 6 0x143e28783190f7e05644f0450f8a62027c298833f0f7e176c18c85ab0f4e0c8c2878159144a28cc4ff863113e60a7c38a86688a1f14c419f85430b561efc52d84610bb60c643d383230a1e1c2c0ac89f3144a27fc14f86310cd30d14980450fa5960e640ac89f3144a27fc14f86310a1e0d14a4c45318a8619a42d587bf14b6118428085db06321e9c1a08531271e1ad436389c10e2a14149ca88cf119a21cc45891592426243c515866113a6026404e912125c51ad633485010f4e16ac18c85db0f7e14c49c7850506461ad44e0829b0c661b049808343069a05643a8c90f1a76274a35ac54314b61c2c21592ca8a63150c19185310d6a1d441e792e1136a1dbe36393dd119e21844399159124228aa3a8c6c70e2a1d4487e87708ea31c548ac90b114351b1e0ac8a328a630d042a18a5b08c2140408a8553064614c41e792e122aa26d414d86330d6a1d443b888cf119a218445886c70bc2141487f949b12420ff41cc8979262a50cc82047518e1604b41c1450f90b61fec28746c182b227ca35ac159144919a63df83190cab05640a989aa8bb70c643e087bf0bb518f62c685db82b228f219dc543090e296a18cc319067e16ac3e083230bb614043d38655053e056419d89b10c661ad44f58ac50c7a0d0c4568669239d1ad69c789e916ca231440f891b13722712334c0a30b9d19564f7833b02b20a644de463f8cba451c45692a88c7b197423887788bef18c45b245db8bb60c622eec7151565176e19187c10b560cfc2ed87a7132a0a6c19d815302b2266a19dc51106a20cea2edc7a713de14441a888df108e0e3c14c8994863316ac18c83410a021e9c19185dd271e0c8c2ed834b053e25f414f834b0c7a435c96845db8bee18c45b288c5103e14442ed45f782b227da2eec5dd069617dc67385108bef027c2fb8abb0c7b05644f445f782b227aa2eec5db0a220d4467345db82b2278a18cc5ab0f821dec2a187a70aa6176c08a89130bba17dc1a581150a02150c191863d02b2240482889ef0a224814392883711b228bc28588310632406c38580fb070647a469781428c7b0c8c1c78841103e14444f745f782b227ea2eec15913b9176e3e085d382a605644d345cf88e250922d5c1590f821e9c1918a3b0f7e28fc2d5833f137e0a6c96f89f10e4a0d4414a838f13a22104883881f01721e122d5ca3f147627f419185ab11be211c1a593ac8b5743c44f8458d822a1d641b888f91672114ca0145738a721f9a29fc3ff21fd14c6096853e88e714f450e446582b228fa1c9c15925bd090e507814d14ed08de2a191190acd069e5368a770cc6293a02fcfe51cf207ec783405980b2001e02f81a5000d061e00c804929b9001e02f81ab072618040c3805f034e01b40b68007033e0adc0cd86f70afe16242c685c70bba176c8cc80850f8e10bc8ef85590cae12340f88653046e129427e809b131508de300869b04861154a77823708ca034c79d863f1c7511961c68cfa846f08dc2328b73165e2db45a48b0910522802232c0d30d6908de68e8cd319f633b469085a3046d115615a82e2841f11541074393830e017c0d3806d000e066c2bf85890bb6193496192ae830f017c0d5805f032a069c13c827d04de001c3d181ad033e17dc04283930dee10bc23282df0142013402492bb030e0c1428183f709c60234a55874888cb1e8c003842f05c619a40d3808500be01b40b681f12a2a4a5431c87d121b6090c1cd8305091a47342b9439780961f2a1c9c05f034e09f413c8392834f017c0d581a6856315fc15841a780be06940c44187834e489c1ea8186856b18f418241a7834e33ea11ac23516f50ac62c4865684873e9c72d8fa30ea2346211ac24308e611945b541a799da07cc66941879cb60e5c79b40d199a633141678d0a807300e42d5408d89a6138c917405f80be0234068867d0cfe069ca218187000d069e003808d01a21b3c02f867f233208d43cd86cd034e0b7c798867f0a61069e3cd808d000e034436486cf038a010402f867f233208d4366916d0cee19240d382b0850311a423d8b84830f1b2436782808293050427440d180be001c04686110e5603441118651245e13541558ac104d20522068c05f000e0234308879f01a21ee404f865117b222e484340d1800e017c3cf85d3030e1cac046861100ba01040688425086a027c328857f117248bc269808108b2015434985cf045e1952068c00700be1e7c2e98187011a184432794f701a216ec2dc88b909fa0ad22e9c007011a1844847809f255515ce80980bc8abb1caca7f43f381ca0afa1cac0b906bd0a068cd81c4841f3eb468d83d51f41061e0c386c10d763cea0c3cf390d7a3eb202fc64d000e083c114805f000e02340c3820f072a018c003864b08a6064433486490d9a1b243678611010a4d5c92f8041017e045404092310a06232486d90b925aa174c2cc875f26fa1f34140829307e50a060b88e3b1e723c9c7a0855d05a22502107c18700be001c04686cd0d921b3c91d820f28220b7c34d92271e62021402080a1114a103421a8eab1c763cdc1e8881c830f017c2b98063011a001c140864b0c921a04282827f0d921844042925f008249149d181870102140c8e985990ebe4b543909265202515ce0038281011a0e5636486cf04520712140c08d0d0219ec02f827704fe001c36486cf0c22) (ReplayFast.packedGroup 6 0x4f123a8c46f170d1c1634e8f588d8f471c05941dd83ba4252360d5210e091ad6392836729191a168a190948cdb1eac59e465586e21952334c649257d19660ca82711799195647c866928f904ee34d813a8ca71a9c54a4047808e52ea2edc4d90bb516ae2e485aa826f118c09b463f8b3e37720efc75d03bd18f628e91dc814f09bc05346398e5218e2316c025104917de21a86528bb7133c86945cf89be48ca2d5c69d184515ce9fd94b288a31374228453f864a20aa059c0b90a0a02ca298c75d223d001e0038f428a1f1e9c003414f829e29e2286c46f16ed1426133827f0de512f625e8a0686c30d2c1b044ef82b6057c50644cb8f7a485c342447389fa1d22232c159146d10fe5cb841382b628321c1c47f08f62da219dc02506bd0c666a68d77059e357209bc39b0a7204da174c7a90bed0a2e2778572821714f40854025804a2002121c1531341069e3bb90fd22b104de1df88b282170e6c277871518fa12c2054cb750f522dca040cb2d0a6100963df8081004a0c642a1810b0f4e0c8c5018a0f0a021e1450685f7118a233c466881f10c222c405495390a7a230c09b8081004a0c64501854302161e9c159936b07063b82054c3230f4e0c640128a0f0102280c50687850bee231440f80a9026f0cfc28740a9804a0c640408a03140e0c8c3d385f7119e21cc4eb87152162280423e854305664b8421f40818f7e0a2c87b85430a02042c46181a7026e009418c87a70f0a090c0409151015201a4826428b834e140401283190f4e0c8c3c28a0d141e275c503853b0e2a0b14462881f048627d43c184ca8487009418c8785034e04dc3d3833f0676173c15941a7804a0c640858465133d00960a687bf034e0c643d3828b14ae29dc0128a6110462972012c3230f4e0c640d38243051629dc174802514d62a2c5b288cd1162233c430841314da11f42a184f90216230c19f82b3053a3d249548383a5c20ff432d808122a218b2145c54309f2042c3cd8a5b07ce206a121c2e90f82069c01283190a86042c3d38323173a29cc5898b7d0e9a1e6c29e8a5b25c211841f38b87258e0ffc38590ff058a0acc462833f103e1ad487889ee834f1efc1748025034e1f0418c854302161e9c19185090ef21e6c52d92e108c2090c318863f05160acc19f86c126c61b1c58687750f322a8a145c659162e14fc5c54243973a090c5c741a78a7611ca012c3190a86042c2a984650f7e140428684a511860ebc87b808122a2008c012806700d21f2c69a904d0e661ca4202838302524c54919912d1b7e14c41bc828b2aaa361c0a681a68a1b1efc085846505d20c643d38323029a14262868a7685d30c642ed8b7f0f822e6c2d583190f7e2e7c23e854302161e9c3cd82e925c214245c4865d203e22b4770863c85d30c645cf854302161e9c3cd92e117120ba431ec2b3067e19b2174c3ff0cba0ba22edc10b08ca0c642d54465a1ee1e6a18cc7bf06321954232831902161e9c191879b21ee18f42ed815913fe289414f92d111a227cc4238345071d18f62a1810b0f364b8428290f7079e11943e083190f4e0cfc4da863d02b227845128a2b0ede49343a8836d13a5206e09692b888cb0c64232453f8e2a14fa409c0a1228a021426d902c8d171a2c8f947e786ae54b23e5c06500d2413a3cdc79b004a52823cdd4a1103600540118063114d1e163e08a0a8eff535c288463f97261d3431f477997022c2caa18a1c8d6b2d5c5a58b2b203e2d3231fcb93143a18fc5c14659887e11c43c245cf8b9e11c4502463f8cba2a8c2fb4507829a29ba21fc74d0c661e643bc88ad115e218c40f87fb0efe4f6426385070a7610fc5c145cf941e28344cf8a05053a18fa054ca0f0d6a283c4fa8753015116ae0a68a748a1f27d487889e489974e3c502410b8f7e1f04085850f025a2e6c5ce87a70646132c39d838289972c4c5c795431415090eaa18b1282171f04085854314b611843a1873b0a1e1e9c191812d0cb20e0c265828d043e0aac1598341220e4b8c0518085017214143cd85cf173e2c5c5078b930e2a090a265c12d0706150c52d86590b560cfc159829d099654ec31990f7162a2e445068b7301da01e466045ab822a150c2a983411226025c04d82250b5648241bb879fa242404a2d5d209038a16ac13c88a68d8751a46b745cf8f321b0c45688af0b9e17b45c48a05161a45645c147998cba1e623c2cb0d2a862e0a336cb1508832e7c3cf8a0c86c709b4137940286c30d8c1b08a4e848703b4704413ba32619b2085c7430e76143c09d833f025a027c115821f07060de4298810b1a5a090c67e410b81a6132c6e9810b0225090e35980d31a5504ee39d850f0f4e150c52d812d07060acc14e878504860c8c220813b029a29d4286ca572a8629ba265cdd71ed234140858a0d13ae1c54503413b941a275c4cf89e5140614f42864113aa662832054c99f1402281408980a90996419a089c9f5133e044c4cf8a01140a197409d47b987f64f623cfcb5510462cea3cdd53b0c6602744b891208f3328145c18b0d2a862e22298c53124ce2cf23c2c63325ed110619d92f706461d343c28461064605345038a050a76197405484408f0b295c53787f3133d1dc653a836916751b1e58b8b9f1726283c360d3630fe514c68f585308d6b27d41b1899e8cd348ec8e745aba38e5012298d26b14b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeee00e83ba91db007483b48e3803a331a470c01d206521b600e9040908b0074821459b803a166a018c01d00610fee1fd93089087161c9d0484190823a2c0fc8f14908308140fe8e2e80c3210472f80611e75210642081ff040a3d7a420ce8b0406390a41ac7930d21209e0fe8ed6901b399474a82031c91138600e84e109b601ac0c1905900610d861b093a714ed1e7e2dc93e68eeb026404e87128e9f313462e8bf88e4f317c0f98c1e8e2700743cf470fa39e2ce409e901c8017261400545fb8a920ac22b9d1c705f640da285c953143d131628784bf933a0cbc3c144098b2217ea1efc4fd257612fc1ef8206871f301460c81f718110e361c7838d08d211bc5db438f88e211f42418bb2871b2f0423d8bb4868315cc84e42f9a06e02ca17acff51e2207ec74242dd9cd63f3c0fd8efc848f37140fd8dac846300740149492805b1cac1bb4029805a00a40ad88f282c31c5481840a183e636d204fc09f056500b60af802982de05b40b88029014200b44a0891102a6247ca828955129a0abc0b087a70a1e092c1a094c7071a08c410f8ea8846324dc0b781710c020aa49048ed1048e35a4115920b28850586016817102de00a4050894102a6247ca828955129a0abc0b68161053e25fc3de94c71dd63adc118893682c300b40b8816f005202844a08153123e54144aa8983129a0d14157874f122223840b082f9071e142c4208843108a20b441a88270ff61f9417a916b10da1dd44bd870b0e1e1c4c305854709fa130447d93d501d603fc772897f05ba1314393939f021e22343fc924085cf1d6495140a192ce00b69f68029805223f44868913121e00b448b814d11e500b60508951005a239400d84090f4e24fc4a4882311e50286050802d11ca006c20487a7004a4ebc1b68949128a25c44d982b911ae1bb4a3287fb12da027c174895c814300b4472801b08121e9c49f802512e20cb419b895105664ebc1b6809f12922514499895d05721544376896c805323f44868913121e00a40a9815911c500a6014815911d900a6014815911dd00a6016801b11ca10244a281150e7600b400d840905721bb43d385430e4a0a340b580290b0e4b2c39b842b01422b2447b82a325c20f6c3a5924f209e203407d88d911be20c442382e7071e0b3416483331d324a044c64945805a04542a180252321243e4ba8159121d244e486802502de05c41a18317122625144ba89590a7e253a489c16f02e224340128343062e244c4a8835d1291244e0b78171004a0d0c18b83510696251a488c333130523f647e890d92ce056447d49059caa48646da48fd82de05ac012822d0a86140447a48f78a86154c2ca80290b0e4c549a091e491eb16542c3856721de10bc1dc422d845a35941594097812e0aca478c9dd02b22c4a472c543004a4702450c72511411c6e2bf92028ca3326c15945978a3247422c9c50f1f3d0cfe19f82b28b0b368c71282d31c69141668283d51ea100762c294eb0ca2007447585048b0b23d4282801d11d6165a00ec8e50b0a23d4482801d121a1edc2c9859782be23f22c9c90d0a0a164c2cb8543013e50349f788f711e224443af89b90aa21c6a472c58511ca23d22c2c5850a864fbc4b585850a861404282855512de04548148913271e1e9c4dc871b02b225dc4b9894b0aa2257a4b7c1591ee925ae0ac896e92770f44695465182b225aa2c2c159299900762c985850ca2007487a94f1003a43d40af94da91f3081472548e99c7239241698da4871723e4a698ee303fa3daa1abc38b0a1d0d5620290c708710d4e1a98a4d15ba0d5c56b435386aa0d4c93f435594ce0d54530434786920d1c52942b39d660aca473c7590236155c8ae831f06de416a16fc54706fe41c2159c2b3137e0b7c199944085bf24ec2a1802505be04d408a899485bf26544bc82df135a0d5449d8025136a0f3c3cd88e711d205642a180250a02332482890ef0ace0aac4de81890cbe1fa479f48e9a5ba345c03c88e885bf24ec024897911ce0b7c4bed1c70166500a16fc543137e1d3416f834302b226c4664880d19ce26f2473c15911cd25e64e093ed12774fc44dd4931866625f2469c53711a508fe8c4823f20d9246e01286548d6f0a3435b876e91f3534c0fa82031e3d23367bc88cd1d2e07f471b48cd83f2081478f48c988e211b45b848c3918638441278d4e918709541248d508d431a743508ff2918350747b690030d7e3fea459d0010d46400a458c21522f11c163828f551ebe1a847b047058e0a1ac43538f668e0b1c147ab476f9fe21ab435c8ffe8d6f1aa435f8ff48d571aac35b8ffe846b1dbc11a48ad83fa354244dc89b15391e8661d87a0914b046c18e47a18f422ea423b8bb68aa318c423e8367052e197c392855091430d9c97541ef979e07ba44ec6b11e75133603e9324824b0494820818300620c6c15e84cc912711fc91648738d22117a299c5350a662872334c58102fe19a2437c7f315051efe68480cd19751e0e3c1815b0f7d1e0e3c18a368fe71d3c19687f29093143c7de48379f0a0bc4781482b865a5532412c7691a8507766a48d33095e332a092c125004e077225ac4f109691efe0a68a868f0705544d4410182020da48c690aa805700ac00f8017004e1e0a3ccc6f9085617123c2ce59059e3dc23c1d3af263d1de68cc84388eef1844347476f88fe) (ReplayFast.packedGroup 6 0xa3c387832108a6112416182dd0b16066c2028e731cda38a466a8e171ce21684329440583f6370416d8f00851f00a450b862505f6101414780de880b05042ac92d3267a1bbc4a393ce806b02142b982a7025604cc2ac81bf0052087c50b8775013a0dc418082fb05fa05044bc8451288600d4525842b0f92133c25280df2a4e2a9c147c1fb17e900d6153812b0266087c50b8025036200d202fc025146e282414789ec806b0274206869b257653b4557852f144a10149e8869b0c4a1bbc34c857f0b16171c390805f156607ec74e8e91156a36d401a8e7e95673bac72a8dcc80bf18943e88305156607ec02f8cf107ae0f4465e8d0c80bf017c6e384af1e2d2ace55a8ab31d020f4c02f4ab5997a3342559c16707ae39da557c0df03f63054609816717ad2aa65a2815103912a8e9d28b7a953b431c2dd854c8cff19fc494428f942e00944e68a39051e14443d688df108e459254dc4fd06fe41c254cc4fd23552a5e3958aae9503546c5884a17804a285ca4f8b10858b14ec1624a3d80521dd2510c53729c1285e50b8a20947703a40184a2f81ee129448688a700de25ca11fc72b005223ec1b890b5047d13061b6897c847f151c27e8559256e130404f809b012e42ec4538941262250a411f402d89ce00b48094a2182b6275a50bc15d004a50ea078c59f01e1282e30e81ec93f716f4126498d93f626347a381f51dfd2636101898c93f73e6477681f71e69273e30e81ea934f16f4113476f8c420bf438747059282050a35bc7050d6e1acc3b7498f929e081a21cca4b0871250e2878c80925b168c1e885c92779240e012832316f62e345888b971732042c5b749019bb63ccc1698f6e91ff1c9407f8d0f11110ede5c487151705072650581c90a860eda0e4c1c9131e2d1211bc4fd2a3d07260e493ef1479072e51d8a0b066623c20e4ca0b0392054c4d341c99476263c50581c913f624045a288e5121e0db482889cf13de0d443d6954111be211c8b288f08393263c3bd8b451202239448782eb06ee2d144728049141624044f781c9012e229c05980f5145e23c49028a3a83932d1447280490a8607245108a0b022a2a0c0a1823709aa118487787a721e2235c42d87fb270628ea0e4c2eb1416240448188ff131e2d1401288e521ee027c48780490132285c3cd83270532229c4a18a811da633ec0e581c900ea01dc4e780b304f209fc06e80e3125a2b1c79f4a9580de00c24c7c15f141507c60f8898e951f07c4a58498583e226120d6c1f1035917ee0f885fa902707c4409465583e21952113c1f1044d246e0f88a8e908707c442148e783e2239a1a0c1f10681226e0f8891a856707c444d4125824a0aca334c66905652a2e8dc82b2805700ac15942b183e20ac2541c1f122bd132e0f884ca8d0b07c43424a8183e2426a53cc1f115a1299e0f892a6807707c401d47eb83e21faa2f8c1f10be129760f88ab894b307c46e44a5583e241a2335c1f10cd5077e0ef82b2854b0a94159495992b20aca322c6450565294e5e882b2904307c44104a5183e22af22fcc5f9056529360f8946a948f07c4a514a4183e2429208fc1f1023d28fe0f8946e946b07c494b494383e2250a20dc1f1083528ce0f892929297252c1594a2b83e24532512c1f120311f260f887c893e707c456049f183e2416a4f5d37d056527a60f88df493c307c4a3249dd83e2503a0f4c1f103d1274e0f8941e8c4307c431049c583e250c24e0c1f1225d26fe0f893c8858307c416049bd83e24ca24ddc1f11e3926d693682b293634a2c15949af83e248924d6c1f1247526ae0f891a6915307c48b944c983e21322442c1f1110908860f882208caf07c483d464b83e240aa114c2290565087610e82b282fb05f4159422b84560aca112c2250565084610882b2842b0854159421b84360aca10fc21f0565088e11182b284330864159409b81360aca109c2130565082610482b2841b0834159420b84160aca0edc1db056507660ec82b283cf07c40f342ab83e20aaa321c64305650aa615482b28c93192c159454d83e2195a0f6c1f103d907ae0f881ea82ff05fc15944638c920aca151c1f111510a2e15182b283af075c159410988c60e6c29c84a3051640bc42c885d0a9a1c6408484b2933b15eca0d90f293370cac19b8b62898f11a497584c722452656a3080309327037c4c981f503e6303a4c9cc4703f2301a4c8ceb91a2e3e4c7cb82391f31263e02481270f8a45124c6c1fd1da9262e4c6898b1ebd26360fa82031e29262e0fe8eda801341bc0044985811241a495349818a1e3f0a4bfc12f268d25ee7d78e5d04023ce20d6c221035a1bc216fc61d0b35007600e82de824b007409240b1803a02c24bcc01d241d196600e8658874300741d0456f803a15ba4bbc01d242119ae00e866a92e700744c048a7803a229a0a5c01d029525be00e950092d700749c9495f803a516a4acc01d2a29191600e864492ab00745f24953803a39324a7c01d1a69173e00e85ce8e630074398494d803a2f224a5c01d2529251e00e8a98928b0074a434941803a448249fc01d28e124de00e93b092530074939491f803a517a48bc01d288d244e00e93be92230074808490f803a4b72486c01d25f123f600e8928830700740c148fb803a478247bc01d207d23ce00e8d3a91df007454d4683803a1a0a1bfc01d06fd)) (q (ReplayFast.packedGroup 6 0x2f2619289fc978f2bec5e2c61d0c2208b2162c71505892f0e03180309783149c21e88e08637149c292831f0636096c4b24bbf8b3e172c1c445658aca292c2b284a5013e249a5d5c09700612cb65fe8c9d05a6319a41dcc8d17f60b4c632456589ae133c41d8565036a06cc1fb483b809612942dbc4ab01f1159626b84cf0aca18141fb45658b6e20ec112856490774f2c0b5939d09b62cb4816833a8b6f05ac25584cf013e012c87085b726662eaa3a7c83b03ee1d3a5decc1f184214ba5ddc50f1f8d1aee7188f310d76489a5dbc3370f052ed666d81f919e52ece59e82c71b4d2ec66d38b3c92c7258c4e7443991aa10e25d6c6bf0d4e537c79f81f91c8d2ce680984e5022a152420190830f162ce25d5c09900611c3e8e3897911ed047e310811f12c6192c3874ba9a8061dd45414ba79a7e34740fe8cf29747160487043e988c20e341f487a096cb185c12648ad93ba14ba3f1cb650fc519ce6ac8673040a22b21b5c36b174607f41028e2c97473c3c0fc8e82848f091c6ff4ba1999a07f466e48ad915a35625cacf1b1f7e07e47494841921e2392049c621061e024a332c8410cc92e0e19b8b3c83d3354c0638cce83cf185c2de854c812718840f4809303cd15062a08a5a96f3009c00c923496ef4b6479a4b5d96ba38c25b6c1ff1c512d965b281fd03f239ba5b2ce29040a3bfa5b1c435280d2c0e8f38b02967b2cf4565945516212d768cd838a967b2b2c59e4b4d926a21b259ed455293d025604a91ed04592c1e19a8327160d2b2e2ad815b287511d6259912708e9270e56589c2965b264c8cd8a7c965704d402482c0959705645654b2784f20e82496c54706fd15bea2985290f7a19f49c68457011a15ba469c6a71259042627b810884831cb412044098b0210223d5c7ab11a519a61548668830f012c0c34afba45608b249ac58f12690d061a0822a8d431a7c3504ad98e0e2bea4bbc16d15b10b7e0b782de83bf190c0ef438983ee0e222b7c56f12ed2c9628c919696470df48804b1b8052468c4534b198052243a589cb6b00f2281253ec0df14fa07d40fe8c5694fb311c0fb8c76926b162c2bf82a7235915c62b8893514f92c2681a89c9132d2c161e883d719de07e466b4afb862a36fa57bcaf7180e305c1018c0e95ef2bdc0ff820518ad2bde63b8201188d2bd6a2c80df18ee07ec6074af19836305c3b68c0e904b30dc57888251a912bc63b3876d1a892b7656e8f5695df24349a4421395de2bc41098cce95e308041018cd295df341466e81ff1a3d2b761028e408427081467d41d58836084a041c60d0106075256cc08500da00c20c1c183063d2b5e5ee8bdb0a5d18f66298c550a5d174637c863d0de10b7e2e882de80f703b403d4447888e186a56ad0b5061604c2568c64d29ce310a567c8ed27f919b659d866d166d23a63de873081fb03f48d0467991d219e46e782d11bb119e61678c0a8ca719e43294ac99d22381c16d9004958f38dc6e682db1e49178e2f191c70585039e842870301ce178c0a24ac19c96376c16d8f6e957b01b48f7453b942e14eca054abb899e4fec3a4453b983e0b4465241a7942e0c8c38a853b034d0a3e012828e95731ed45a84ab399461aa464c444b8aaa112a557cc6d18420b446534aa98e06501a542c559257929769478dda920b390479582cf1ba91d8655487608edf47ec506475194ea267c53087f314dd16864828e570b423e4233cc6791ce60b4c727467985b60b3c7c146539bbe36ac1688df88a17142c7438e5105a636b2285c50b1f160b3c70045c79d123ff416d8e028b430b6c6f44405804a10145cb450b85a20b6c6f0417388c605cc4a54405942e00945a88a09166e20a45c642f582b2142a16ec0b3114d0ad616e82b527850b7623d847d16890ad616e82b52772120c5be42b5856a1d4216ecb4516f64ee415ac48308e22e12147c15315090916977816794de05545c6403380660cea02fc25d04b6500a019c033004a017c0a4cb4502b6072202fc21f006600a4012863300be1dd42778a5c80bf00cc10f82ab06da42d2019c21f006642d201ace1f1b420b4c7094033854e04ac09985590052087c0128033205a500c26a84db09ca139c1a18371060213240438973013a017c17186370069017e0a48637143a017c0ad815f1405017e50b80250646017caa18bba8293009401ac4ef172e056402f4033843e021401a92350096010402682a71456299c0958133037e00cc0a4819b0afe162ca0341498ae643342c6869b0ab2009495d873b0e821cd4a87814902ce11443b78321028213a45578c1f056a304a0b3c02506020c2c0b3828f1cd239fc70c824503210a3e22a8e7519c63a4471082450471059e71b84551c55052650b802503f605241858167059e373422a8dc282cf3b9c22a8eea82931564228876f0642037c0a44033843e0a9c01a8a2b0876021491a804b00820134019813314ce15cc34d812b037e285c31285c5080a11443b7828f05ba1c3c190845308920b0c2c5819b02ce07ec17a85c705b63c842d08ea48b8f372c2d08db685eb33dc16d8cbe82cf171c0b38cdf19b6335c006840f1259059e30586250ca6091457c8e7d05ea059c74646539c3a386c70c8167881e059a2e3ce33199a38442d0c60904a62be2202c029060221b48098679078e139c0d285de85bb15cc50b862508a2) (q (ReplayFast.packedGroup 6 0x54c53f87151875059e941871502cd011602288d4823f15548464091804a2692037c0910e76163485a811f05f601bc37181b10303285c096803305a501be2c690b5023e0c0417e82fb0e761d1439b80910f7a060408a855900521d0c50b812d026640dc1238585009606dc8708a4b102615fc2c08099122600c44a088a70d3201bc37984e9083e037c3a78b2d107607dc31e8c5b128a2b5a123ca170dc2466c5e6411f8b1a060408a809100520514a0184e5020a047c4f082f50eea091a17ac621148e45ea123c115028a13943a1811f037a1d142c6818113c20fe40d880910dc6138439d87bd142e00943d3812d0066091c1c182f51205091e1238e8305b63fda08fd4030052047c0428712823f04540a2810509ca471ca01858d216a06040488743002e02fc08f914103d60ec43658457210614a448d94e28763027437982b70761047e0489403022a05140828181002e02fc2c6873b0dc21124244812d238e047c09993d6823f500c5fc8a170b0a04cc08f458d81221ef40c0833f01360ddc0148533812e1c4a270c73b15310e0e0af838283031cec3a287370122138485a836d0ab200a43a192e31372441c479897d09b613940c085330d9616341858303110a1c242ef895302664e622c6c115216a0db4883802912fa14cc05692e309ca136c8e389b9054e156450b80250506067c0d583f9025a04cc04e91ed18464f5c11a850a8a670a9c379809d04fa0ec65fc8c368303139439d8737054e1d0c01286e10daa060414181ab013a01348e68498830300a4185830303c6221438485df0b3606042e283b110ae0712284c0f5158513d6305878889c308ac04882a700521d0c012809b012e089404f82dd12fa229c25582790a121cdc3a281c515a225ca229c12d0ee64aea140c28116f510862108a9c88a3139426d936708bd107620e902c812300943e18091116a40b485a8029083b026c15ac0971281024601282b5028202443e189e90052021409ec09b0e25024615a8141027a139426d80250f861cac01487430f4a138419f84510ab2113c24f91bd0a9247542978091083a1c4c02194ec88a300943e182b502821144270833f07e6136c2ac802908a602144a04453804a1f0c39587a5142e0274229813102fa1cec28544e18e561e9401489ad09ea138438744f5a16a541401486c12a12138604e858c88a30ad40a0810309ca135401287c30e5600a422887a50a660e3427a8549216a0274270453388c200a43a1802516721c3c3d0807f23e113d626d85591861114623080250f8614a43c589e908ae027c1c642b5825a0ad2191cc4103910ad622888d1004a1f0c8128a170f4e404c3c9840523aa14cc15a876f09ea31042a588810bda1fec62284ef142e0c8c8ac91b1169d311650e915916fd31065a98b9b0fe62e3a228c0250f86045439585590a8e081c809878d06e6114200ec4fd0bae0072468c0250f861e9c0af88d1004a1192468d02502b200945a28a17145a27e48b588d1108e0094191901306860dcc9c889cc987f540c24c4c3b82be2a1a169c2d318763e341678e0898770b6c1688de485a73a546d882d31ca530e63548fd894ff29fc5374c31825604cc04b809f270d309e4bc88a6979b142c06c867892d7046c2a4896a934b28240a989a48edf285c01289f5140e1dbc5044ab5956a32f468982db198523c659e88f0964f097c8b04a95a06e052c54a897285930b246f082d51ca10b2616582c91b592b4622683e1093125162e48c308d8f14bc5de82db17fd16ae014822f0e7e1cec363864d15a2309c3ab8701187616ac61c84e500d617045e68945164d30ee13982770f4530e639d86c70c9a08bc5688029045a42d404d891c8d8f1cfc39d86f104fe30e401486c706bd30e639d873f0de209f40258c37808207122d5c22f0e821cd439d864d15a2309c38093f900de16ac4a2c029128a1a349ef822d216a021404d9509017916ae39d864d0ef608bc39f87a306e616aa618c3d50b46517401c4c29a7da00a4024891c8ec324fc08e45ab8b561d82613ca4304fe4a421b1c36306bd308e50b83410a5e0c1c1808679070a194a551caa314d5307638a92c09837137c9174c19825a00ca60bc6130ebd16b62d685af1fcd30567ec876d1fb5304e6098e73059a393a609c2d705923e0a608cc1119a633841668cd09823304468982d71a15304616482d11a45303e0b5816f04592b7621786fc92f725ec56e820303fe3a0a464c8c9170e12045b540158a8e005407b8bfa981702c498b80309813025c4534c05923a0aaa5fec4e101c240922c6c1330136163485a44e18eb20dc481284e128052fee09a91e911c10dbe1b7933e97f3012c5414b95972a20bc0fe82051c652e8606a836a9117222c5d0820503f233d25fac26720591dc63b88b9e9287250c60f8205193d2fbe19b928297db143c5f64ba588562e925f6cfc310923eac76382391a492f967488e7f1c42338c11c8e9692af0c9c19a895697c72cf45eec33111652f6e2878e5d0dda399a417c82f1729051e23f846f08f60c140a392ed05c52f667c782d31c152f5e7758dcd05a63c925e8c2fb21692f3e7db904b1f492f360b585c1129922ce19b93c08b5716ac96286ab116516ae49c8f6d1ed616ac7b24bcb9e6e33ec79d904b1d552f261998bc896b32d645b9832d16912d66199832516b1) (ReplayFast.packedGroup 6 0x94650b80250fa203b40f2d3cd14be1eb43d98a36826304c401a90b4826304b485a813103ca290417e8303005201bc50b8025152204cc458824b06764d4c3d0877513724e62098c1e50052009485a8a9105fa094409890be84a301bc85a82fd004a1cfc37889ad0dfd091e20f844683cb04b401490b505fa06b647d833a806b06b40378303142e00d41b441ad867e1c8c037833b25660c2417e8144833751cc11841318eea0d7a01ac131004a0bf403794970cda092c19f830306161c240148a1728e6066c1288191006a273c4b1861d129e166c3a4847320ba468c2a485fb0ca60b4c171834d0c6e0aba01ac2fd067e00a4181830b0e120094125806f28e6066c12886210bb6525c3368a17035a079430b86f1034a00d427384df15aa295416982e3203a18dc1234035804a0bf4037949703220cfc3108303142e1d2423984d10a062b5452a8653006a0ecc22a82e104a63e220d6c06f0052253c2cd81eb0e92090482e81a50bf606b2128c1e30461066e01282fd00de525c125830b06120c0c50b873903360a9c09686f10dee2b0c32986790c8e1f441c38133279a186c076874918361364297939907fa123429d830483371ce42c0857f004a0bf403794970cda0cfc18583090606285c310819103d6007c047819b04a2468c23984df26290946329803505c209441298d748e7316742c0857f00de51cc17e802504960cfca4b8739054e1b6452686988e730bf419f89ad04420094125869b00de525c3368303142e04b456186530cf200d43e8838705c24f340768de31806352a30dc1e1142e009417e806f292e2b0c3e883030cf2194c1c393cd01da092c18583090a064cac18283fd0a761a0430d86470f3114ee03780250de21bdc312864708c244a41714231a436253c8f9859a82631d7c19f830b060601bc50b853b0b422abc1188621026108c6185830300de078c38487470e7208c23afc2fd0d4b01bc01294970d49173e0148025067e026c096809706be229c3898977201e40da094c33f0a0604b43028129005200942e7807f00fa0d7c81b8baa8b9f01bc50b812d067e140c30281290c72168439a93530f4200a4012821f0256027c04b809b265e07141af8941152a229c999827923dd0ebe68a82cf199504a6037899c803b08ac252802900de0094326863909fa151c19f801d0e922b0c26f82a902521be437890390b9e1d7c1d79315010e111a00ec0250c9a0aa4012871f04561934037801d0de10dfe26e837e803b151c27e84a500520094096812b012e026c00e85cf12e60d7a336cb470cd90dfe2eb837e8f474b147b5869d0d663db23d0c06f142e31ac60f82cf17fd1a4e7058e0d0d3a381a341cf3910663cfa327c5870b2a193c60746779596527a20cc4190f762a0230cc42b009a0b022b5c5fd0b890efe58a8b9f141a2dcc5c48b911676153c03c84f7077e128c47f45078a0e281a229c097121a2fea221c99913ad0fce2dc8b6487771b9437188b6801b51e40064369825a168200ec4dd003900d601a836905b60b3c75a43699b7a0b446dc434580de2f6450b42af973e0da453a428f9ff23fcc3598f5c84971934046c7a7011a00a4a4b90b527da026c04b80918e260d7a046c7a70f460244046824b0e564614a4b828f05522f1a147d2910eaa4fb40b5873107761704884809f0436488a125d3ed0a1e1e9c048949717c502469f68149012206363da84ee81231e9ca4b8693216a027c349828f0f4e4a443a593ed0e560634239874924f602420c6c74127da1a4c14787a7142e092c94887550a5a149428c872b0f46155c0c687cd0b7e253447186830e42310c2eb8fc1210a114c24e838d052e52040db81bd120906363a0869310361d04349828f0f4e525c948874b0a4a4fb439587a30aae02441f9856b142e1e9c20291f9031a19dc14f8345037a0abc79443f3942e12843d0844307e610140c68f7d0ced110e22184e8851f1e9c94887a327da092c3aa861911f902461478091172e2e3461981a68d274fb43d394970a1e2a0434982b7172d1a4e1928677a9f65462046c9130452244c111808c8abb487c9ed910b0aba52845ac80791821106658a87b516210ade1968ab8811b4fb4489867704961e9c94885290f46186420c809b0c9e423ca7b9339285a023445c891d0d2611648a882b7038919de48987a725221d543d180290ced244e3d3949727da4a444f4850f17c61e9c94887a30c324fb44fd89128cef19dc4a5494591662c041978b1492772544197897092271bf420cc7a70c9a4a4404f89e90a1e1e9c326949720aa10bc3d1824b083202744818c050d75240e4cd88f091e723cc6948fc907aa3f32479c8f31a4e0f5c7e548f387a624ea456c7370879195e32b88ac91a30c3c45648b5a5322bdc52a489d8112289436a888588ae1f0a42bcc93192a314c34e8c5a90770cdc478480d97ce080c5ef47938f261a523c4ced903fa3ce23bcc1f519e91dce3b986b911391dce7d686b31e711dbe79e8fb70d523efa2ccc5990ebd1d3e2a487788e1f01b43e346c18db61b2c9ae8952862b415418a87c48b1b14b429085270a360c4c51f44e1a0ca04d4071919087630ec49a544578eb22772005c65700162a3a1d8c80d040a08047a043838e3a2b0a17acf4505ea1acc3518fd485eb30e47e94247804a1e0a037c06f0675059e50b802502ce)))) (q (q (ReplayFast.packedGroup 6 0x19cc22f850f066e40b42b840258c02002c37694730db2140428180250132021404586d0804b180427e85032736171428084d1099e002c37682a7004a007428d811502360a8c26288cc804b0074281850109a2133c0058b3d0c021bb495994730db20a9c0489503246a2de424c8049176204ac4b280250d1250aa095c01d0a022334073c50f01430cc419b843e81230074280800b167a1bb4153864b119a143c19888b300161bb401486d90c0221b40d2824080170074300822d25322bdc30c85c50016140428180910e8a1bc2048c089141626bc33d811b0d0219ac61f400b803a08b40448af72532303c0058049024e04bc91a95031992195c188890f06bd002e00e822d0112186430085c52532303c5d8809116f21fac01288e915b2002c08d9455038a1a1400e83630459024600e8bb1045a022457b9299181e29542a4841f0cfe2b642978313001501be74d8205200d00ce00e8356804b0c34163859103d9002e00e808903da16445d8800b176610b45bc401d804a028400e864d035a01ba00ec01d233600cc037c225003900d657289cb02ba2bca019c033003a1c8c520806f004a04ac5fc823f06bd00ce00e806f00661c8c37886f9004a1224096835f0132007487085830b0215fc025802900de178c45390370166059c34c403383620076012835f006608ac01a80970136009405081310c9a0cfc00e80290e26229c0488133201e18040e240918262028401285ab06ed00d610f8033a16a00cc048802506be0284014806f0ab2404c26a84e70d4a1d243ba83408067024401290b501ce0d7c0df8025014204c40f2811b025a00d4014806f11f6404c8e387d125664334190815902b600cc3a581a7172d039e048812d0262028401a8029004a368c1af88fb04a1024685a802501ce02440c0835f0ab21d0409887ff025a028418081e5099205640ad87d1172e2e643a68033034d06060df806f25660604098837917ea0dda073c091037e07cc5e881310ffe04b400e80a1142e009432690b5054e1b94180837d0ab21f141a08ab501aa142a048c0e717a204cc85a802506be15640484133825a007450b867901a62ad2073cbd1004a00d4099812b01ce04b46d1801d02620284014806f142e161439f81c50c9a1bc412885d9153507ce03784d91575063626a8747028609e413381c481cf4a841c7820103e630f200ec12d031a1cfc38580730262028450b802501ce027c00e81e505c61f4407684f1233a21d43ea88550cd9039e020818d0052009415d809906be229c073903706110aee0998041004a2a0c1af85592806204c18090b4831b0cec0de818d022a42d4014806f0ae60c240e1823e831b0cfc0e1806f022a063411fd2b3028506360e1822b02620284014806f004a0c248e3837704fe1bc43264131835a04c20b3d1b7216904c60c68029067e026c04f8097026604b419d9509114e08fc2e781670262180481b8309038906360c682a9035b01bc01282bb21690636037821f13d20d64155418185f606020b3c025029202840c680a1004a10143db84648263155c014806f0af60afc2c1858b0b221c1c48b87ec82530a9c8d94091805200949fd8341013a026417f8090814304b409882250262087c17e806f035a02840698ce2814306b40508167025106b6050812900de285c012830b14b9059e17e806f142e00941af80e701a60eba094c2fd00de35240698f6e81430284098822481431c2c012835f014242d40378a17025a0c642d091d50bc604a406980d51582171c15484a0826342d4050c12d014204c419f811b006a01bc50b8dcd17fe30046da81fb1c1604cc86381670a9a1f14183875b16c616820b3c06f02620cfc01a8dcd014236d409981fb1c16285c2c185b90986383c2d085e302cd0286050813100de04b48cd8c191c15028609680a102620cfc01a806f1b9a4b9c6ed40a182620cfc01a806f025a37340508dda82630cfc08d802900de285c07581ad02622a441818a4105a61e7c9ed85b9217e04cc21293530b162442181c131067e29040d68131152203ac08d806f142e0c0c3cf93db27f642fc9a987010f890c0e09880eb00de285c0128c191d2e0d7c1678573219a3e3a098c0eb067e01bc50b813106760c0c16d834505a6306474b4345806a01bc50b90e10b06178c1a28bd686070cfc037830318324022098c13301d60cfc08d806f142e00948cd85a1060e04c4212891b0bc60d7a0d6c0eb158603ac014834d05f606b21a6d2bb067e29042a384a5023601bc50b93530f9200a4012830111f60d7a1a2c06f142e16840d8919b00de285c480830303ee0d12098c06f142e04c429786c719490c6617e806f142e338c66582db1a910c0e01a806f1e4a40240fb8f6e85a700d4037941305a6512217ec303004a0bf4185c0e706bd0bf6012806f036e04b40148a1706be06f481b8a5d0612033417e4309808202145e14303860601bc50b812d036e1684012835f0bc604a43cd4305a38e4912181c1b7008204b40de806f142e16840958035158e2b0439382d303e6308485a83070f8a04cc9bc42fd80de0c6450b42d3806a01bca09934529d10abe49c86bd0d5508563d1900320021a8c7b24035806a0852098c06f142e329c5de82db180100d685a803502620abc012805f06bd0abe31090b506160c241579315152222c2157c5590675) (ReplayFast.packedGroup 6 0x747e3430b803a3612183c01d1e8508061008000860b2c0c19b832b16bd0c0e00e8a3511990c0618087791a090c060fe820319d50abe3198000842b0abc10a42ff840623e217eccf11e190bee00e8fad1e1a07e474042d3803a04841b6831c85970074452424f849e095475142c98132027416e42c5803a10bc11642b1878e1a2a02cc01d00b10a8600e82a10f0a37aa150c2a11b560b2c72742a185aa46d2128c3cb09d201c42ef42418dae09a43c94233823a099c8e3422b803a08cc7188617167a08ac2a68583115108ae00e822a8467007432493e51c62415421292a5086e191c320816f085e08ca11fc58d062908ce8fe811b122108ae69c81a7286d089610f822507a633e40fa8d08844b3d4c0fa8f0a843f3d740fa8f1284131d5439741cd803a21341c541c1803a2ddc755413f803a4fb43de80588247007409140479586025c5174001803a011c79e8925003a00047df82b1039a260436a8047089e46f424f840d079e04fc730822d135a10ac0e0413f803a00047df90eb003a0ac40008fbf039a260436a91bd008e10ac89e8ec1010a3cf43f48f991dea08cc227840d181e04fc5e78d1f060a0c2209fc01d008e3cf40dd813e839b00740238f3d124a007415880471e7a303c0008fbf089e0734472890f01a609fca218d1e839b007415880011f7e113c0238f3d010a491409f41c1a2e23e92053c1170061011e00e822b003a011c0008fbf0be227cc36b821e808f007411f801d00023efc63b8c7901aa031c7d78d810db2027c8de91310f1e444a000c01d00023ebc053804701aa347a053c01d1e7a0704000c01d0002347c05380d31e7904c62d18130800306dc00040a7803a000405381b31a3d029e00e8001014e073412e80c71b01073610493cb003a0aac4f08224814f007477a801d0002012c0238d1f036a06747608249003a031c6c08085043648d415d840d179d011e0d98001803a0b1411682b1048231dc63c82c90002011c76080a7013625da053c0a708921c3c8e38339011e04bc81b4047803a00041648241039a347c0239356839b00741628f3d05623984313907d04a1011e00e82c5059200041208c0f1e7a07347cc823d0b9a08b41588e6118ee31e40318309288610ec224808f008e04bc7d2903702ee0c343f7942306ee21ec303877b0cdd073600e834301a6347c18491c726ad000600e82c9058a08b479e82b10482398432d822f04de09cc7608f99070a00043fe906f0fe2205c0bb82a11f4a409c3b74001803a3cf41c280d31a3e196c0e6800103863edc3b790b720750b2600e8241058a08b479e8c0f05620b24139813f00c60c243f58041238e494c24291508593007412082b1010a08b479e8c7718f2274c32589850f8e0484a8187eb027f034c68f408f811e04fc18781ee858b007416281bd1a3e0ac41208e610592094410587ef0ff23bd443e80091d8205b403681a91f6e16942e482a90bd2007404283cf07aa3e94215804d076a2bbc25042c9803a0aac4f08981092a123c51542c5803a398411781bd1a3e09041318ec124d21ff43f882b104a20aec402887d0b9a00747d281bf1f6e16941ea85e8857710ac0268a82856300741588d1f037a00747d780d91e790ac600e84ea855b23441444251803a54ac0bb8fb7204e3e92120c01d0482249479e4241803a08ae115823f837a347a115c073003a36040638d1e844b12544c0421fa81226020f9c6cf0dc61e720f8c01d0ca907b600e83330e2a3eca0d6c01d253a264c0f841a7803a06b44d581a70dfa270494e8993084a184c4bf41ad805200742dc89ab035a07440d3929d03da00744d5929d0b7206b40e8859b0e0207c421b854c83a30074254899302de185c2cd41ad803a06b4158842f092a26ac0d38e310a1e264c2c78589009216e44a785ef0dee175c04c8741167a25cc5db41ad803a26ac2dc81a7253a264c0f6854d03a2162c2c7873303e602640d641f38b1e162c0cb86c083db184c30a897e83a300744d581a713264a742dc854d084a25fc38080290b35069e8cc86170b720fcc2a6842f084a10dc39d81a6835b24349ed41a7892a47f400e8a8f024e02240b789ab0cd600bc488911d254a4a6c59e8bef0a1d061e36693eb0931060600e8e3d03ea2db20b3c01d05921df209ac01d0a1e0d5c5f74133803a19c46b541318b9607442f3412d8f824a0c3e087bd02be2d7c5a18a8717a60d3c59e412b803a3282012c01d0269002e300801d28aa0094116808900161bcc4d689af1416441c1af4025803a00940de87bd0f4e515459e8029054e002c073812b17623034608804906be2ea428a812f06ee27c45d0412b851a0ab4095812d17322b9c5048b372a821c9407f88be825b0cdc0ad89c7141e2794aa0874d11ae23743fd8883278e0b144498637097904ae0af815913da28e41a8893081cf13bc048c465172d009600e9455167a00940738d38804b0074a2a8b3d001618043778427119a0dac2878331066e00942818b9708fe2dca012c01d004a00a4a578021003223bc5bc4025809231a407180f90c0211ca005c01d0016515459e80290dda1b641538601004a1d2486f892909b2137c048842b0a92026420f84890b8a0a8c4a788cd172a188c287886d066e0cac56d8b670cc62d6a048c01d0e921ca459e818728aa4acca3982a7246a4cc4541808b119a)) (q (ReplayFast.packedGroup 6 0xd459e8029276e041c0cf8193027e0764018835f0aa6150c47587ec827f0a9c0c1808106f20a8414391a9023e494a083c2a7006a00a408393f705061ffc36b8378820f180415381c5020e04de2a1835e820f0a9c08381370879041e32182a7026e041c8ca94a0820f0f3408341378eea23bc82a8282820f1fb40834129854e18043788643245e00a42a386390b3608c41e5845280770a9c30086f1245e1d2437b80290a32149428f87010c264f6c2cd823104a20ac40ca83c32942071415982a50f5d00d601a93e11852234a01ac03529ca551201ac1370cfa1ef401a872b0c0200a42ab803b0cd21cc42ed8375083a0504274938b219d00ee01d87bd27da04a209bc0350f7a1cac3008749007600a49f694ef256224bc3788755245e4f6c25a813702532f8c2658128826f146422941298a1e22c2073c30d240e1e7c11640a582361b5a046c28108f6143201dd3ed167a0aa40738337027d00d601d82a927da02343de87470e825514a728129007600cc27e84d5167a40b407380a50666415c003894306821c543e38034825300ec27e87bd0e5600a445d82f70252461201dc7bd0e564fb401d88bb06bd00ee04693ed00661ef409b88b1117e00ec8cd81cc826f4fb41af94e5011a4fb401987bd0e562cf43a081b100161c2444a81f2811b4fb404694e506bd02360468945027d023604f8029026e15bc28193ed046a023209bc7410052247c28184fd09a61ef439593ed167a0aa405284630c924d3c36686430e62238c1d085290eaa061c0cf900f11fe1c24073850f0aba0cb44fa40a58a061ef49f6809f244502363a087bd014a140c27e9377167a0aa404683211fc63ff45ac819b07361c545bf40a58a061ef49f682a90e8e488a046c503167a4fb40468033005215bc11a850f03362d6426a87bd0e56180409485f924461bdc08a88bb0c4a196c09b889f014904de03c8b13026e280a052c029014a1d044aa419b969e0cb45c841298c020824a6783750eae04a423193db03350ade04b80b90136229a125c049114d072e01981cb0292143c15b864d04960dc41af42b7856e10620e5c1cb172d12d6395855704a225ba0e5c50f02b6072c3da94fd14190f761ee84b491a714642968024917f22fc17f478184560bfe3c0820185fe08042e742ff85fe4d0a3c0c00705fe3daa2fec03f11a517d62fe85f510d904ae415812b1226022452a468380020c7434e85e883d702245d181ea85cb1e04172401d803a1a0a107c01d041d157600e855c8ee700743b9480d803a203245ac01d11691e2600e87888c9f00743274453803a114a270c01d09c1005600e801485cb00741724781803a1e02417c01d105d250e00e8bba909300744244939803a2fb21d8c01d076124c600e8c0e925300745d6431b803a0c6a492c01d1821247600e8bc6922f007457b46bb803a1aea489c01d1285241600e8bca920300745ed48ff803a2ec247dc01d178923e600e8bfa91df0074853436f803a0dba474c01d15e9239e00e8a7c91bb00745d3488b803a222a412c01d1049234600e8af0919b00745ca4095803a025202ec01d00b9084e00e82128ccb0074332436b803a0daa45fc01d27c922e600e8b2a916f007459148b3803a2c920c1c01d03051f8e00e87e2916300745ae48a9803a264a452c01d1321224e00e8b60910700744bd484d803a294a422c01d13190b9e00e82e680c300740304833803a239a2c9c01d0b250e2e00e838a905700744664007803a001a40dc01d1055205e00e933e824b00740924669803a19a2409c01d151500ae00e802a8a630074298450f803a143a062c01d0189034600e80d0831300740c447f9803a4bca3f5c01d26051f2600e8ab68f8f00745fb47bb803a38c229fc01d0a7d1ede00e8f308a2b007428a47b3803a369a3d1c01d20291e8600e94368f3b00744df40b7803a02da3cdc01d275d1e6600e8ee88ce70074339478f803a4bd23c2c01d23211df600e929c8ef300749674775803a26d23b7c01d25311d7e00e89b08e730074913472f803a298a393c01d15f51c3e00e91f68e13007469c4707803a23ba37fc01d1b5d1bbe00e90628daf007442246d1803a3852363c01d18e51b0600e8ebe8d5700747d946a5803a3e5a345c01d1f391a2600e8eb88d0b00747c9467f803a3eaa33cc01d1a3119c600e8eee8cdf007479b4655803a3e8a329c01d1d75192e00e8fa08c4f00746374623803a35f230ec01d1f4d186e00e8fb08bf7007479f45f1803a34822f7c01d1f7117a600e8fc48bcf00746c145e3803a3e6a2ebc01d1d85173e00e8e668b9b007473145c5803a389a2d5c01d1cb5168e00e8e588b430074669422d803a08b22c7c01d1ba1163600e8c468b0b00746254573803a3cd229dc01d18e1142e00e8c8489df00746fb44eb803a3dc226fc01d17bd132600e8c80898b00745f044c3803a3c9a25ec01d1a2d128600e8fac891f007468e4489803a3cea239c01d1f75115600e8f40880b007469143c7803a3aaa1d7c01d1c750e3e00e8f38870f007475e4385803a39721b4c01d1a350d8e00e8ce486b3007467d4357803a35fa18fc01d063d0c5e00e8316869f0074778434d803a3a821a2c01d1de50d0600e8efa867f0074769433b803a33b219cc01d19590cae00e8d6a864300747da431d803a3ef218cc01d1d8d0c5600e8d248627) (q (ReplayFast.packedGroup 6 0x436a869b06b212241e385fb08764f2c19f8249047510ee376842b0bf10e261ac858b091108f61a283d50ce1071e02e842b092602a428f86d50a6208f43e4840d0dc20004376869b038e0e24351823b0b4e19521c3c1f70c3d03a61ac8363091e0cec2cf81f709e9035e05490990932147c298843b0c121f2406b8359067608f49ad883f03ee203a06bcaf908d6092419f405d899a083c02e804d010a19f48cd816b0b861bcc06b9099124e47fc27d83f92a4e13941e2811701ea50a407489370e06486a06bc20f2336000434d840d0566084435180d709120f1c1c78577067d035e06b838709422efc1a746a386b20d8c2478bbf067519f60e284cd841e0aa415984cd009a426487d90bb0015133610782a90566133449390db265e002a266c4fb07f21374266820f07560ea425282a90566271499891c311c22a7487c820f0552143c33e800b0e7620aa33eca4b055119a600f84532345053e0a78a1e82a3054457346538eda1e0a0a8c9c702a2293a326d1610f8515be2e591ca86d31cac3e140cf86d2033c19c44cb803e0214265456d8ada15ba2fcc3590cde03541c784930dce02a41ea84888227044c0e445c192ba18c44b8414f829e2dea0aec55b02ba2a8a1abc48f018e0d5a2c5c3d50cdd15be1c780d506b115b606c80d306d115a61c7848907a219ba08cc1190096046c4dd455d8d461a7424445318be218741ea85ee8a3f0d8c32983d50d81146633788271ea1145e3e18fd0841f0fd410780a882af26840ab8a028a1b25145ee8b0689ff283419789f489a713fc2b644cb823a265225dc5530a2a25fa25ac035039507c603e80a880570454012851906e20b9c0f8802b0279114e2a384fd08a512be1b68840894f0f04054449b82361e7404f87ea888b0acc32444218ad202a2152c6330549107627f80a8883323942a18553094a13e490a878d0f22021c51743cda88a02a21e5c4af161d0efe87c80a8816f02dc7fe42b3856614b429585270a361254542835e8743292c116439592ae24ea17bc50328c50ace5258435001610cc15984bb00490ace21a800b056616fc3808720856710d4211842b009a10cc99582b309ae12ac25282d911d205bc044800b00622a9c03e91f485b312942b290968567108c2198495130e14ba158c54708a50abe28788928503200433b8280854b0cd40004281900209fe5658b1084f70fd40544251a1ee02a20f9c403032b2ab4054c0a903e606520f3c097012906569f681e6815306540548159143508c634d87c300b108ae3188000832b02a40ac822b0a8614048778a5b04a208c4054821713b2060c199809f142214f4318819513cd060e319833503060002128c0a90f5a00cc3d89455175d08d604f842f055d08c60548159143108ae0f981e6842f51540e441f382be02a605481e702b628020d3c0eb004902a60548a69029a2802054c95b10820d0ca2a8b7127da14045b98b75015207cc04f938f053a18cc56281a683e751545b893ed01522dd45b9904912b621045b4849b03e618c456f836d056e2d2456e8209865e00020f9c551165d079e5b781591429073604d8baa834f284c0ac8b6a83374fa41ac41958f7214420c6c73b11fd060e3708adc828f1d8416e4141805e00a415381d7045a118c3e0813f06bd04d627782db128502860a0812880773b341ea8eca805f00d40148601007600bc3669409014204d40a34181914e0d7a09ac041012e0d7c09a88a6828f02841538029028e4d840e2827b04fa026c04b88e102960d7a0a3c0a1045104d613f897c814302848cd82a7167a08ac0e2850f04f609f4110833706622f74165831703021d6ca85877081431b34153804504562cf42878331066e0a9c0148bdd172e046c09a836d028e1edc13b80890082052a017c03b0d0218041538035005200bc116818b04ee022413a81c50082061caa9402fa8aa0a9c30086f9005200ec33a8681005e060c0bf894f01421d220c1c601005e51cc0cf81b700761a041178035167a292c965893929da0cdc19883be805f290401d82170e3a1c0433a867b0b8200bc2538741036e0a9c30086f90d0200a404d8097013e12644939333239a0fdc470818309ba04bc9cb4187822a052a0c1c8e11475041e138822c8143140c04f84988077180415386f70de2041c01d84d30a02140c05082a50306145c24c839508bd060e0148601054e1bc437b81070076134c8f984fd0a0202844a584630306046c0eb86d7057a1e120c1c2a70c021bc437b81070076140c01a850101420a9424c821923360e5414382850ffe0de40d5818c82830b5c16a8e0e82533a742e782d91b69028621782a701422cf2083c2a7167a00a4394872d12b2254ca2a80a1820e028428741079162079c115403b8c020a9c378803500521d24917803b2052041c32185db027e506c99a8129054e1bdc15286f10c86050404b85590052026c4bf903705b9050608a85590a2e4e5c28b81150052025c222897300321e1209fc36d03ae2d344264107822a180415386f70de210bc083854d06da14c2083c2a70c021bc45f1854d0a1e185c458403b854e00ec08386010de21d240d39455245e1bdc01a85db027e046c217891b0a9a4f6c20486170a8e0acc3be8420827f02041bc8be30b25041e04d82a70c021bc43a4803b02524f6c2c5922f27ce176c32182a50dee) (ReplayFast.packedGroup 6 0x3d5201cc4fd14922432005c0390362002a008c08b048d002e01e80390016004413281a9041e1b64155401181060042065c0d51115020e01c800b084e1b4c077888b13e6032a008c039001600f410786d915ba00f41078039038e002c21380011116199409182390b5607ec338400b807a00e403d8083041e002c0e38011019e0974155400b807200f4041820f00f609648cc82ab12ca278400581650eca0b02008c039007a020c107807b038e03440678add0072033c155825b011204cc0088885164e1f0a008c0cf007200f410782ab04b62294000813302de158442085630022072403c80a909220fdc45c84e30a5a046c3d28a64802300f4008413380b204cc17286828267150c0e480790841033e01c803d041e022415380cf00ba24e42a98543092e0a8c1ab80a881a300f4041820f0072071c33c85a10be20d8c24783390b5e1f24928880510fa034434d85e481a3168401e8679007e16bc2f880390106083c6d9848f00f604cc37780d1080a1c0c832813924f20004304869d0c7e10448c04139885a0092099c0390556096c25e808902de01244879235085e04e4000869d0ba629ca03dc03d007201ec0df820e80f701ec21780cf0df901ee03d803d00720004445882f03f619c4099834102ae2784065822f0002098c0918239037e19920abc00103f600e401e888b02660d04338820f069e1ba420781a90556048c117860e82671e9c28781330876134c054413380021a7c28787a7026602a424b8491055e032a099c079047a1bac0e4407b8b9a01ec041c1bf007101ee01e85ab00f600042d385c50b4200e4107866508c20f542e4869d015252fc368863f111e424c43d8083092e2402041c60d055608bc131826113de199c33987e306ba020a03dc03d0b42033c03d8add041d01ee06a807b07090466175921e81df16c411340cf807a00e437286df041d00f601c80ef05660aac215803d04ba033c06a80c70c4500f652580ef085600f444580d506d503be525804d15060b0401e888b0197031c339403d807210d401e86fd0dca1b7c8a4403da1b617dc21a8039078a0f041ed86fd054e1b8c1dd91df0a1e0c2c19080cb062900e601c80ef086a1bf42b6803901de17dc21a803c81e70fdc05440ef8ada00e4217807b06320e24054803d15ba00e203dc42f0dba1bf201ec6e1092e095201cc18901e600e403d80ef007a068c08c83890cde0004244859f06b215b45fc913d081a17ec06b8a450b92116a08cc56d05760622079c03900f603bc01e81a30ada0c6415d842b0c3204cc064832a81df1634069880c80f700e42c2872314960c6201ec039000201ec0ab818901a61c8c1e3833f00722fe4206856d05760e2401e80a90382092424885fb0fd2001a03dc039009615b449880890c324f2c206854914aa046411781e3023628943ad88fd007b0c6448240398426034c03d89170ede08b401e80ef0b1e00e42b686190cde0ebc109800107da02a403c873d00160ec43fc92bb14a20b6c427407b922e1dbc116803d01de163c01c856d0c324ae403d87f710a21cfc2c7866f0002002c1d887f914a210c2077c089025e062413782a280f711ac1d74039800208b401e82210bf618242b686190cde0e441d785a9042600dc0b18089071201842e4863f111e22442be87f1109605e401c839d0e2210341d88b79246a01242c782cf219a130a01ec56d045a186401e80a90712084c1e380890ede245c498807b0092049c09781891172289432b82a3135a24ac3ad88fc80f702a403c83af0b1e01ec16d843880f7163c1d78037045a00049da87ef0fea41bc3ef80f3287e03bc3fc84c301ba16cc38182df0bf649a41178253112e1cba01ec213078e016c00083af0b5215b411686190cde02241e7833b246a01248c4858f28ee01ec31a870d0912124c01e843889270ebc42887f708d7513421cc73f076101ee01b839d143a214442987f70fb201ec0bc433b8ada08b430c8089081a22d411786051209057628e843882af0d640fb833a829f053c0ae8156887719c41e9834e809f013c419435789be189c1ea86c686330a741488299041e0c644b68ae901a6137c2628357085a10bc20f8001042607dc025833b0232046c187843b095e29cc0a681c88877016444e8a970f85046604481190cad0d5e37e832b8002084c0fb93cb06750c66a2a850f041e034c26f84c5062a01743708001042607dc025833b0582022452a826f03110bce24980a8855f299c541854300920724472807924a64dcc05442558a1e001c18a878101922fe418541c7845e0aaca2a822f13c20aac0b28a670dca1b6428782af063217a441580a904aa022424680bf061505962498495055e02a2008c01106ad03a63c587c280231a742f885d704721872001c05d01d2071410882290002035c0e3835909120f1c19f805b0b3e05942e5860b159a0cac3f481c10ae6417c40787fd100642b43eb92850abe000c00882eb05e6223426186fb243e163c04f9131079e48720e3c0e9038a08a400086b301a6123a074c1c50312012c14e839715060aec000840d01ae24143f489ad0381035e2ae85fb0d6617ba02ec05d0dda07143e0804b00ba1bb40c480850876035c21681c701a6137c262833b04220a8c49f835e81af10ec02e86ed0dc2000436a869b2796035c1e780d301d110ee02e86ed0dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x48a007c1e3001d0806146820085ff009c17f43018602002a0eec04d03b9006e2d285ac802b006c00a4395879e127a1c8c3cf07650e161e783b481530fe4054437f87e202a21bcc3ab01510d8e24280a886c31234054435f87ca02a21aec3e701510d661d180a886af0e9c054435387c202a21a7c3db01510d1e2ff80a880ff01fc0544345875202a21a0c3a501510cfe1d680a8867717cc054433987c602a2195c4fb01510c861e280a886330f0c054430b8a0602a2172c7a90aa1022e0b6808a85c70ccc47841df83be34f216fc60501510b3e24b80a8858311a48dd42bb892202a2157c7730001098e4c58001091207dc1a24261853a43a206fc1bb09ae159406f939d08b202a4130829903ea232429d42618a4e14946268c4f07a218f2112c225001509560138780848f33c41e883d719dd08e67868f0707a633ca01ec3f5015208e4123803d1a01091e1e883d719fd08e61fa8239015108f61e883d5000908e67aa8d0307a63d3a10fc7b70e720f442b494c51c7d07ee0e485d3029a29ca0f4c429276d079615382b30c421d3a006c00b05f60fd40548cf103f200320efcff307aa3f8a0abc1570015031e063888a83bb10ac83541d1a00235141ea8fe8839f3c347f781fd0941072e26d9510838f002c0e381cb07a639e40fc8f0683972ed400541c7960a002a099c00b0266237409c83d303fa3c1a0e0c327001506b610f832083571e243bc41a7891602a20cbcc130d16168c16884ea8323076c0044185988a280a0bec02717322d445048823166d05ee0f480d3019a32a209ac13501a6031c6b841359972033468340e7804e04a40508134811b13f407c407d81a6031c6b9407b854e4dfa019c2e70729009e25a866d0396143c01382a901ce00cc5c18b96804f039c019850f03962cf45cb832d16a2046c19b8763173201ec013819103ca03fc0bd8185032e1f8442c807d02fa069c075808d231e02a2046c50f01ce2e5c3b18b99004e06440e5932324722e1404682e30156198c97486b4834f072c59e850f01ce00cc5cb8547066e1dac95b809f07324264171936f26462e1203ec547034e01cc42a84f7015201f4229419786ce1c948df418583ca143c0738033172e1d9c3b581cb167a1f4427880ed01a60f720bdc1e501fe072c30080270322039c0198b9906ce1c942878b970ece1dac59e817b032e1f44278915901da21ac1ee882d00e650040c281c4832f039c01981cb0c02143c59e8b97065a2d4419b87670ed201ec3d38639032e06ac4a5871f1ed1065e0e58b3d0a1e039c0198b970a8e13f41968b51066e01ec39689eb012e28bc1af417d839618043d38639167a143c0738033172e151c27e81e501fe0cb45a8802703222e641b38725066e1d8c03d81c5030a500441888d90d6a1e1c5c2865b03be30b42cd819708a505ee0e5860101ce00cc2878b3d172e0cb45a8811b066e1da403d80270f4e05f40bf81b70bb605ec27e863903561cb486f919b0a8e13f43788f4706fe0df404b89728357046c436894b18b21bc437c8011262905ee0f281cb167a143c0738033172e2e642a783370ece1dac3e884a309e24564076886b07ba027c43b8079124e0ef406840e782b6079203dc98312ce1eb44c4402783961e9c01740198e120a02004c5890b2a16441168019129623ec00480270c264a240e684ab0c2a003c32280e70a5e150c1af807b0b1216542c8822d0032252c47d80090c264a240e684ab0c2a003c32280e7013625fc2bd82f880f723ec03d8008826f36440668f5c81cf15642a98557127a49bc92f81cb07d20de428b4009803216542c48591045a19144a5858101ce049c0978137001212ac0bd8559219100260d581370b2a16242c8822d0032191404d80971296185447d8c0b12ee0e3424e8008835708b430a86130976039a09bc591001e039c90f822d0032049c04d86130c2a23ec143877512fe4c542db40e7803216542c48591045a19144a5861511f6039c2a18137260a0fa400281a99022034c6b6413781ce04dc2c485950b2208b400c894b0a86146c04d80970c8a250405c8145071a127413c8008826f04dc073417b804212ac92985552191039e0128117022a0d7c00c809b001e23ec0bd897701ce0a0a0bdc00f11f60a1c073d3ed06f1009e020928911c1006647d85950032009c184807b83560a12013c00f11f601ea00cc22d0c2618542c0858903a21df44bf85950042009c00c87072469003e11686130236003c0bd854305a60d7a007c11b001e0dbc116861305a60b2c2c085890b2a029417586070b2208bc4a5809b0352151c2a1812f2386072c3e180e70502091456381291582073c6fe80d901a6202c2e381dd20fe15e481d8ac8835316242ca85910b02029480689ea82f708b430986150b1216040e8877d0a5d003e11686130a92027c0d68024801315b411686130c2a23ec00280d318a2313c7ac8ed91c823ab44bf8037215e00244918dd5001e1f740bd407b8a1a01ea0bcc1cb02f105963c7820302c905e63e182fe82cb1e3c0ff8e7a82c7046c18f415799e207f438b8fde827334fc1e98fe482670f5c1e88d3103fa33ba091c3f5015232c41eb83d1195d03be479827a81ab03541b0835281af13c41ee40d58fce0d1c1a940d1a9da02a2067c0d70001022e1368658810714147af403b807633a201ecf4d07aa) (ReplayFast.packedGroup 6 0x55e1e48163062e14a4134845f181644ac52440f18dda4852064d45527da001c215804d070a13e481085bf20e248544988097121a03d481380c90e6e1f2a064c931012e0fbc61381090b064d8434880cf02120e4c06480f101a60b0c49240f18666066c245807902263da2064c9c3052e066c03c844280a7018c05f40398676116200ec49f003a1afc35685ee800f014c2e182d902d6470c04f8927204208a4108821b012e00e434d8b3d068e03241e683ab0df248f41b0802708420cac158807d227a055c0108027084231840038f6b1eca3b8c7588a4901e2167c30585cb0baa224443e8887101e18ec117832d01824f5c10b81150dad055e0698d4519f235041c38ce880fb01f43df40c98192170c029809f204200e41df816b012e0602064c03928aa170c029809f204200e41a38097043608a4493832b05b205ac064923d069e0d8434d82b100da017439b806d149225cc060873b045e055c0698c5518b208ec612415797d2194c5f540c9868e0cac0b582b1064207c40544039812e027c49385c300a6408419582d902d600e406487c30aae1cac0ab849114920e920abc03901921f0c3958557098e027c49385c300a6408419582d902d6055c1fac3f50561055e01c80c90f861cac04b821b0452027c02982d902d648f40ab81890e760a3e09a878309a60334069876d1969032601c84c70212086c114809f042a0a148de80c8850b009c1578499051d032601c8027098e0424114809f092e03240008285093248f47fc40c98d661ae47f98d97247a03246a044978072009c084821b013e001c24c8f5d247a01f4684403980722002142c2850192351435e8d3e850b367435e8d928073170c029809f20420b648e189270212131c82481a7247a4fb42a9809704360844114832b02d60ac426680cf00720a1439d92da850b1f340938497026a229c26988b70946085a01cc16b03261cec39b828500724c6a266c05500424fb42a98109012e086c114816b0996493c11782dd03261cec39b931b007204d426684d38d861db41c9c39325ed133606680d3195632cc55f8cb48997000c89e8188898f014c04f9152893311f42418b1d17720ccc5bd4431842e10c424c44c586c2042225dc8b3042d066e0cd8d04896b0a9c08444af813e41aa123c0270d5e0f6a10ec21d21da25a437281e4847308e413d40a5814a085a11cc24704710f0625e83d50d090bb617683c0849b16ec12644a3852e0a7c4e1832d15d5127e00e84a10d52186a0e4c34706c2072224cc9d70652277a002c38d093a0012228c45104f50bb641b82ef05da3baa22ec45d042d125e0148493894a1cdc01c449180521294395803881df03bc107448f80d602ea246c09f0902220a245c76d05ae3912244cd8f1b161a746c6448586ea0d6c34b82f488ef12247b182cd1e5911ce37f84731c0a0b54747446b8086529a22ec36d1025116e0eb821685fb281433089c682af15d424e830b094e25ca077c27b01de120420382fc826704cc0ab81ce838f0104a53801f2469003600681c704f5116618c80a888a312040ef443b88760cd419b8b0c88772e241988b2088732c5c32e8b0c8863085c5e4832d1419108610a86f10211106626a84e506fd104623b847f16f5103e52d87c2880f0d0c1778817042d0fe62a087c287ef10d411643f5864210f4054426984d220d21f8c29715c104b610b8b3d065a04b21f6c6db092a09521f4c543083a159a1c3c60b070d0f9e35b86f302110f0618b8216870724341c14323868e0422174c33b0645085e10b815916520ba4a2a83ec85d30f9c1f4810912a229841f883c1100221049f688e50f4e0d0c1bb8b5716aa26cc46b85ed0ff601244a88217160245645a780f505920b745a586690a1a0ba21f8c15b042d0f3616783cc87db085c0ad83c087d3053410b43e782b2085a1ddc40307750f961a984e8811723b404543d1892a042210bc9f507a2085c4fe89d507ca4fb42a189f506660f9c4fb823514b50f9e4fa89ff0a7a18c43bf89e287cb0f444fa43e3806a04221f0c68102110f76324810887b7515408443d78a1a002a1e9c09f20410f460af83c0878b129c1bf43c196a205644fc43bd85520422191c31906fd07ee253845c83930c2c25380a8821307240ac8108829312bc1b6879a8213052447881fb077a2d4c4b68841039204245ce841913de2e6c4148b8e821344441e28b7d03f6150c4b688410686042457483d1077a2d4c3a988e500920f0404b88a711e22a845c3897901ea0c8a1e8c3bd16a61d4c20e90ef0ace1e9c0d384c7170d04264b681fb11ca01241e283c1012e229c5be81c9108223c41de8b5306e602cc15b8b9d01ea27bc5c38b8f0e4a208c08483cf8f4e107481443c583f62394024854312da0ef404f80991206229c0058063294e0f0e15d8a5a87830ef45a986fd2a7608245cd43bd93de0ef44008148877b25b40fd87a70392056c5a28841095e522c1a18ae9173a14048248b9b1366236446d87e510ca0ef45be938f0576101c5c343bd8e4a07ec47280eb12da21041a192eb170e463c0d343bb894e1162047c273011d0ed62aa84508767208445a43b197fa00aa1d6c4dd17a90eae29585d0875314845e043878d660e1a037c06f0bd108fe11f8218874f30542f143a58a8e23e21d1d525141d0576289815c873b005c26541238bc2)) (q (ReplayFast.packedGroup 6 0x4240d382bb06be0d3c1ae8007006a015c035806d02b22c22036c0c1053e05640a989a3132e49c433088691b2a32dc6ad85e7102a47141c0805b04ad01ae2a190ef012e04242a986951512111c120842709361e2c10b852f20ca05cc3cc405782b2090a01ac8e500a2150c87780290e6e25ca011c01100d60d641a28057000e008c08d8117024e04541ba82bf06b64224150873b0501008e0358029012e001c008833906ba0d3c1af805700460d141bc83590a8e1294013806d006a15541b088a30212263c4a082b1004a01c43e681c525660a3410587c3076a0ff4a1e814f072614f4058917f0002216c19988af02a2446c461824f05ae366a01ac49d055200d459e822d038a062c210873b024a04d416b818880db025c036849d017e0aa49ba406d812e00a40458547094a009c2aa84490a5e01b40e2820b040e263c39587370e6a1ca43ae80590a120b0c1bb82ec81172504247406d80da25dc55e8103017501ae045806b013e53640118057004e00441ae8461000e0e640a78245072614e40588001082e217442d871911024ab406484b1096e3a5408682d513b503261c98715168102c6318810906c21bb406081890eda04d2035c1dd0b065364003806b09c204bc073828080d7536402b80b1025a022c0118011069e0ce406480c108920d8c0ee80970416160405d806b02c60dd408d831b11661e5c1be4163862e05d410b40c98162032402b80b1025a022c011801106c6058c10b820b06ea05d60848799029e05ce318839282c7015c058812d023600441a781dd04160c7c18b852924c221ca096c0b10116008c02b801106be0d7419c842b093a025c09685550212113c05d8857042a0da452440b18116015c008835d000e0d840ee80c10b7e02c4092c2a902f502c615481890d3602c2045c02300ae00441af835d000e022c0ee85810b06161c2ce85bf067e058c0928b3d004e1c2449286ed01a611da092c125201a11ca092c02702e61a6c0ba87f5107a049442493372002350419e908105d6400c36c872682e73a44092c6ed045a0494044871282c7001c008835d06be015c011808b03ba16fc19f81630b3a161c2c0857f06c20bcc34d8559012e102c05f806d02e608b439382eb0a660494188837111fe25fc34c842100ba17ac44887f11072061c49280d32a56301a0c3c17511a20cf20b9c2a90115058e2c38c08824b08b418687268117022c04f849c81170774003808b0b7e160c013828101ce4034384408b8022015c1a7833903ba161c19f808b012e0da44b9408b8b0e12ac2918979039620d422f40238022008c1b08555085216ec02681dd238612943ca808b0b7610a439d90888117436c111801106f2129401183610aaa10a42dd835f06ba001c2a3808b038a25dc08b90c88047015c008835d069e16ec214849d0dca1b8402681e9011603042ac8643010a02fc011806b131d022e013807c80af001c145801106be015c045835d02e5022e02b816f03b200441ae800705160d7c0ed81c5024a022c19f85bb04da061c2df812d851e0622045c16f0115049602b801106ba0d7c003828b038a09c4092812d03ba16ec3e18420825b013402b8007051600441ae835f038a09b4138812503ae07640b781e9030e10840968188824b015c105801106be001c1ae81c500220d640b1849d000e0d741af8057024a009c1a7826f04da117c294864d00f9058e008834500ae0d7c1a7835d0672001c092816282e709bc0e2416383b2076c0b781730b36058c4a785de82c705bc0b14173854e05bc9b0838282c70664158412584be09c40e24057800e10ac02b828b0249055e86d822c80af0a2c02b8007045a16ec0c8842b004e00441ae83b900f9015e003822d21b616ec02b842b00220d7c1ae815704f207120abc085045a06440138283186a01b448683b90b263d2c6fd8fd71fba058c73a4057800e10ac02b828b032208b42dd83b900b1015e003842b02e6015c092c1570459015e0b98125000e10ac117802700220d7c1ae82a704d6099424e868d0f8638dc67c8f191ace3a9c01b80570add05ce0928343004e0a2c003842b00220d7c0c8822d050e0a0c61a80970b76436c036890d07723b8c71b8f231b9a3c640b1c2d523b10496092834305de085c3cd870f0ebe204c003842b00220ce408d82cb0a4a1d6c145822d050e0a0c99d804d12ee03940b9412585de085c1a1812482af16ec31541258f36001c008835f06ba0a2c9b081c5045a17642dd804d02490326215849c816304d416b88f080f7145445e40118022001c0ab809f0c52058c064854700f6046c04b80f10b06161c23185bf045a075c0128547045a409c02684a50aaa1a6c01380f5121a309c47883c9016244ec384849326b102c629483ab0f7a0b0c1be88ee80f7058c008809f0c52055c003804d012e03c42c0858708c608b43938147009a1a040c0902700f6151c25282170aaa1a6c01284b901ea243447880b10f060cb44568188830314ac08b8c0a82c70aa40abc011013e15d200ac2d70501004600885bb085240841c884f90029004600885bf01e301341e9401180220326026809f0709004604f802927da13e483880512042160c06480f107de042407a84a50aa6001c5d28097024e073490a8c270586055c9a6931500220a2c10b80d506f6065c3cc89c307260e9c318865f163d) (q (ReplayFast.packedGroup 6 0x76e34d908e83b3244410b41d7a2ea04220e5c79b042d071634d933883831a6c99341af8d364cb20d4c2eb2699068e34d9044833f441c10b419b8ca2085a0ccca930211064e1759054831b2b4c10b418b8d361a520c3c2bd042d060e3ac821683031904084417b8dd204220bcc6e3021105d6367810882e71b2c084416d8d9204220b2c6750211058e300810882af19ec08441518d361a3a0a5c6f5021104b6323810882571b7c08441258db6042208dc31f042d03c608d821681d30bac15f408d85d615ea041c69b0f85017e175837a80ab0bac1bb404f86da085a00fd3370639005e00f8017294d003e041804f004e027404c805f085e24c4074800f022a051ca848705071620643e1400f801e020c027809d0132017c2178931083e10b421580e900aa282c54789dd137616443b7891720f2195c4bf88e1030210240f888ff07290156217800f0a1a0004041809d00be03a411782c50e46098c0d083930b3e041c31994b702120154a5382f28107003c1eb404f801e0f5c15d809d0132017c2178931294e018c453800f085e12540848217021a0e4a010c3731081003e00781b7001e046c04e805f085e107c21682c50ede245ca81913b061e1d64041804f05fe05e40c68737294e0084046843c809f017c074811b092a121ca53806700c60a240d785010101003e08d842f0856017c074800b009e084c3b7891702ca003ca8187590eb6020c1ea8061126223f2041c05f05e60aec0bc404f813a017c217893101d21304391819f085a017c217842b01d208bc078810901060aec02784cf09ae03ca041c29d01060486319839281e3002c59e83370725013e013811b004a26ac08480f10f86151402740f1801610341c98633266e20947f4904b1d9d031e197839280bf06c4217805f01d20a9c08b882b0212031c3e1836f042e04341c983731479031e02f809d01d20a9c08b882b251a10b447482bb090e158c9f68121023603c4a81826b035e19cc04080c6824303a41538109042e04341c981150466540c16485950b3103c602f88cd27da03a415381171056121c08481490726060c078843880bf017c08bc7a702272004013410d8c66082202fc10d00be03a412d825f054e152408993ed0c9a149429689bc8227043402f80e904b605bc15381090f862104286823507250436217805f01d205bc0f1842b021a253c399856a821b03a402f82a704be096c946810d02de1f0c2b181130e96149404e8841090e0aec0848081001610ec1c9818301e22bfc58b846713ad044e08d85152a05043608d80e903c2115c9f184d92a05017e07482a70212017c1c9828101e30cdc11a40e981d20aac37284950dda009c09581b101d303c4086816b01d1043602580f1858a022407840e983d62354086800b11ce0c0421581210a3203a408b83350382042410b811b024a07f461595030eb2044c243869515fa3b7a092c10d060210ac00581210a32045c08488e718b2540c3ac8113090e1a5457e8f66824310ac14e81f50406042408b8f0881d310ac086830111ce002c28c811701d204842a982bb2a0601e408d84fe8243239c005802707161f0c2ab95030236045425f4117892a0bcc01383d507161b9c13140e9885614640868301001603a415d807907aa13fc2fa826281d30424013838b0f8603a43ac878d042e2114197840715d63b7c76e82530d3a3a7c0d182628227009c3e1838a821b02640db80f0820f00041e381f7069903c61d982c481c30f0435240c986da0484a8b814a80231d1c00840bb86160ba2058c4d10aae13743e1844506fd020621e94a6800b0a2c002407b90221222038c8c1006b1bdc08440118e864c2a002c035000a0a0c004801104320f9a008c09f009a454a002c0050012004402684ae800b00240088005013e03c41f5832b07ce086494480290561001601a8547001200440038191038a001411683f701e20cac1a38c2e800b00240088273013e03c40fd8347057200141c681a8806b013404b816d0012004404f906b006a064c48640358012004404f906b01e20cac0b68193074900462dd85b507cd0026003801106720d741a7835f00460aec16781a7021200d400480710ac2025c03d80b1126208b442b81e7009a075c0a39361038a23840e6826d004a0bd40708867010102c6145803480f700d41458007006a002403d801106be0d740e2407b84ca041a038c01100460ce481440098022008c15d85bb006a001c86d82190446485400483b8806b00440118543006a0ce454f403580220ce4011854321de025c2a9834f006a23940288029128201ea01ac071006a004401181a7059e0aec05893ed0d2901b62b8927d00d902c60608109072601b40a689c902260bf46cc4071806a004419c80230a86025c1678109034e0aec2a9800700e24d4411181572a3e045c0939327022a0d6c1ba82c705420e4c0368095829a275a036ca4f14d64934536403580220ce40118543012e069c16782bb0aa60d74003803500e2088c03640718236547c86d406d8b76085c9a88157094a432408a80c103120ca41c9403580220ce4011854321de025c1678109034e0aec2a9835f06ba001c01a8095045a01b4038885707020bd44048485022a07ba038c91d0d2a1c6c08d878b262a0772036c4cb019d00d628a803480d70ca411540358022008c1678339012e) (ReplayFast.packedGroup 6 0x741598011013215241e8804500c204b40c081e901e201a401a80b10176019a034c045003a026403081e901e220840c0812d005200c42a483d1004e05cc0ab8c6100cf10940ec4061808a003c00e82b3002200c401e8033081a0f9c11081b700c21e3c4788337075e20741e34045801e00741598011006200f402281b70459011600e82b30022003c018803d008a00740c0812d005200c42a4803305660f44008800f081a09543be87390f6e05cc2128067065e03c405d81d880cf19bc1d785fd0bf500c600e83d1001e0a64018816b02de24c44b382550f6e05cc23f846f03e62582018c033003a0acc008800f006220ec1074031853200741e8803114120d940338087003a003c1598011083240b2033c087053200741e8803103e2026403f829115ce019c05e80692a1205f44784031813a021c04880310066019c007809900c602f4034832f016612ac08a85490ab20aec06380d923361eda063c291003a0acc008800f081a0f9c131800104fa07dc08381310ce101a605984ab0ab2152400e82b3001e013c58c82f9030e01a41648273042101a6008800f0a52109416189ad07cd00c604e8091010e0a6404c81f111c200c425580d90132152403480a70ab20aec06440a782aa056c4cf4069801e01a2048c2990522056c4e34087812211fc04380cd001e00cc00e883b0c450246007801d00ce021c14c83d1170a11b4066862317e602440ff81a11aad024614c801d07a20a44573800f013215240138d910c462fc410181f5059e36346b180f1084a05cc156408780c60274a53406785320a4400e83d100ce02740438ae7113207aa043c549003a0acc007840305da0844254809d00ce06642aa809907a2009c23f889903d6075c1518173035900ce00e83d100660242033c00f0a920074159819907a2009c0f984a703fa021a019c00f003a0acc019854907a2009c23f8067080607cc25381fb0332021e0b988b080cf00cc237815f171100ce007801d07a20e4c51e80330a920acc2ac8c4f071e004401e809900ce013c1518069836e1eda033c32708260b3a019c299087d007614e80330902003c00e8883009606ac044801107ce09944d789ad019204847ab4033801e004400e83e7006601340338089135e26b413280c90242019c0078011003a0f9c0448265006626b41dd89af04ea08842118433055e0a7462c8f5718ae3abc7a382c908e23cbc1708b3f066a2cca033c01d074200ce0078011003a0abc14e8033035611c406384a7087500ce00e800f053a004401e80410b2e0f9c4988089135e099413a8287006600c407187068067003c008803d00d2031a00ec29d0022003c21a803d010e01a4019800f053a004421a803d010e019c031801d233208bc15f81e7090209842b48f5b1c823d346b68ead05ae00fc928907d28cd021e007829d002210d401e8041003a02241208031294e10d4008800f0066004400784ab003a064c30b843704561374253823f0476054417383c3004e01c200ec00f053a004421a803d008210dc120822b003a1aec10f877d11521edc39c8929018e0c8425382170f16021c05387c4818f0044007803386160dfa00ec00f053a004421a803d0082109421b8223048208ac135826d0b7a057406f8355003a0b2c08a80c68023027c0df80330022003c0dc81c3091a08b4441800b08e20c42019c09f07a2004439181bf0e860bfa008c01107ba04ac39181088023027c019830f0022009c04181bf03721eea008c00f002100ce3a180330b620494113809e824b24bc01985570a92290c29681e3013d00ce2d8816d07ba04ac0928181021206dc0058033029609c20bdcf6f060e1db47b541658aa6155c041414b82f60f44013800f0376052c0da8165013e095c1c541bb82f60f44013800f05a604241ee809903aa06ec1128322836b0f44013800f0296027c4d7838a82f70f44013812b096a05ec0da82c5013d042608483dc8623003c18889ad077610ea188c00f03e610ea187c5b10579003e007809e85bf0b7c186c32101e50bae1758430842f1a6c3bb40c98192085a084c3ed02110c1634d879286071a6c8de42fd8d3615d2179c69b07dd037e34d80de8393072408442ef8d361272176d36d02110ba634d864c85571a6c15542e78d36103a16cc69b07f1093634d824c85a7111408441e583ca042206ac2eb01a905f6175817c859f0bac182402b8056085a0a4c149042d0b2e4b58216859344ec10b405d80ba0422159c2b30211095612a8108858f0bac2204141842e0504084402f805e042209fc217027e0422162c2eb06050b0e1698216857f1a6c1f942bd8d362d9215dc2eb0cad0aa6175850c854f1a6c32742a185d60d6a147c3b1042d0a361758c1685131a6c1d6428791de085a141c36f042d09ce49a810884e32b3c10b41d585d60752137c8b7042d08de34d823684db1a6c4d3426b8d3627ea134c2eb0ea109961758a0a84af0bac547402d85d600b2129c69b0df9093e4f58216848b26e410b424385ce085a113c69b044d090634d8842847720cc10b42359136085a115c69b14f1088e34d8a5884331a6c619421585d6553a109c69b155508464af810884130bac1d142078d36547a0feca4d021107ee523810883df1a6c86441eba2ee04220f4c2eb0835079e34d90ec83c71a6c51941e1928e04220eec69b28fd)))) (q (q (ReplayFast.packedGroup 6 0x8a09fd11b004504ce011800d24a904c65588022825b46c4011412b801a1f32092c18b0045048e14e802282430a7c011410f8536008a084c65f0045041e3178022820718d401140ff8d66008a07ac633004503be318802281bf0034859802281b3003453d40cd801a2e02065c00d143d03260068b0a818f003453540bb801a2cc2059c00d16f502c635c8022813f1afc011409d8d62008a04cc4790045024623e80228107120c011407f82a2008a03dc481004501a60068b7e80bb00345014053801a288a022c661004500ee14b80228063020c011402f801a2b82013c00d0046094c1524023808a056c03483db11e2008c0188b8c804701a41ed804506ca0034029871f0a8e00bc04d8097004e1554011806907b6259c4a08039256e0f7c00481e0807303d46134031801a011403483db004601cc5bd80530e16467443a87d511122cda013c3e300d20f6c5cc800d013223c4017809b012e01a41ed8b85004601cc4b38b7b00a61c2c0228027172e00c45c684f101da46743f9886b10ea218c3ea8713058221540c64031801a0f6c04c8069170a00bc5bd8053004e151c38f8b3700622284573845d0122318c554403191e20f6c0348038805f003403483db16f62e5c31b802300a61c2c01388f1066e4c7400088cf0b72153443086150c2224845c2803b00fd008e03483db172e00c402980230e7600ba011c06907b62b9c59b800d0046014c47883db00d20f8c5cc8b9716f6011401380ff0e4a2284aa08367170a236439d81c90fca20c418a84f72392043a011c02309fa01a41ed8967008a01e4191805d0561008e029873b001a01a41ed8b97008a2e34478915910d6218c1f18b9916f6009c0178ae705822e140e4841100f20e6c69e80231a65019e1a1804f07f626ca029c8f1001a011403483db00f6014c5c6896716f62e5c01391590e2a1fcc43a87190faa232c98e83bd166e05344448a7100e601e40338163039204d402e8097017d026603483db06ca0112029c06907b601ec4b38b97008a151c029807300f20cac463832311e200cc00480a906420ac2048c0070281014e9658ac3001a12e447880f501ee151c252806907b601ec4b38b7b172e01140a68a710ab204540438007008e025ca568c27114e0b740298924810f003431b8337153a000203fc4c5032901ee0ad804480d305640224061812e25cc25581cc80bb0c2c0f8807a808b0f6c0b1806900fe01140438097061640b403081c900ba02fc03dc32105be008c054405d80c2058c03f8045205a04540a28087005200bc033827905d60172030c06900fe011408a8145010e00a403081f108a6057c006834300f601845018a0d140e11ec27687ab0e4a2792043c00d11e200a4022800b00820e7491a407f91e200a40228103020a07340058041061200a4022810502060734478807b00c2009c03f834302be00345018a0d13ca1d3431b8337144226ca005c01100160cdc506407f805223da034c06102be0034478806109e611fc03d8045004e01a45018a0d0a9621fc440881f02c2281c03f870b15862c644f28343136501fe00687fb141a280c030806911e200a403d8045004e456c8628067138e55044f2407b80f60f8c507407b82be0182033c13f02fe0502030c3db00c20f8c51c4061801a0f6c4f68a1f146e14f4504851111ae216c0338061100e289c38583ff08d223c49028a2d0a8e13f41ec4061801a0f6c50f8027146e1d3450489ed0a22235c3fd91af00f6018429e8067100e1c2c9658a2d240a23c203dc02707b628dc50489ed0a22237c4238351139a0a4c8b288f080df1154069840480d3003429b853516fd019e1ed82e3146d01861f08004808b0f6c95a402787b6009a01dc00d038d00e61f1817c806b00349c24033866e002a018c83b00150076006818480230cc4005400f86960d24104886f1519003604f801d037a00cc00e800d096a0044007827b068200d401c803104b6097c15e8117011219ac12882e9122a01bc35086a7200100c601a8033001e004413d8399006210d406540398066003c008827b06ae0d0417b8038806b003c0198011149609ea019c01d001a12d4008800f090200cc0d9803504ba097c10e807a806b007401981b30022003c01a8a4b026500d6007800d003a00cc0d984b51022045c01a8011086a10dc228812305ce099c0774035803a00cc0d9800b02d6003425a84810022003c01d81cf086a10dc08b804b08a20b9ca8480348077007401981b3001a12d42408011001e09744088d8a8067007400684b5090200440078033191e128464882fb1d02045c1028ff31fde0b6411f8437032608ea01ac00d07260cbc1414033803a003c0068033037a08f2019c01d001a12d42408031006a045c0194035803a003412f84b50022003c325803b0f4500ce00e800d096a12040188035006500ee30b824c806b0074006825f04b612d42408011001e02242198435122a0b9c22b916080670074006803104b2096c12e84b5045e003c73b8c87191236247e48ec9040a49447ef87fd0c2e0afc12b823f21163f847c382d705c205a2018c00f06d610d473b8f0503f2192a006c01d0556003c0f281bd003a0aac1e8802705660044007827b001a08e4099819d02ea05e40ef803b1fd611fc1249558803b00cc00e82b30022003c0188035107615a201ac029001e) (ReplayFast.packedGroup 6 0x68400c401f80a2073a00ec03503c6170c035400d801a01749f680cd002a007c3d3801d005e00cc0a680c6806701740a4882301750076006805d27da033401b80150046007c39b87450f4e00a4084814d018e21048248515068600cc9e992c711ae17b400e400d80b200dc00a8023003e00fc9f687370e8a1e9c824851500664b1c03281a70182003409d81251b3e05fc1db406581de3074283403380ce00240d380410065016600a8023003e1cdc3a28065209214540d380410066002402c40418082020202cc037258e019482481a7002a008c00f803f27da1cdc3a285430f4e01641968269029a283c0858a0680b300cc28a824f009221e408f805880d700040358ff680cb00dc00a801f27da150c03292cb00ce070a035c2d71d05019e0ee800906ba00ca032c0ef006e0054011801f0a86019401280f1065a00040ab919b09c21eca032d1a3003e00fc88580bd27da41240ee80490a2a468c39b87450f4e21e427481db06a60166145813503121c541668b9314de040459a403f8e6e1d143a185430052210447280492092145401f887901f22c6c8d1910b09d2038c08f81db017e11740ee828b04f20cb41a98002807f04549658087008d00f658d91a3221602fa00fd3ed0f4e2c5c04a8a5715fe00a4420874d019214f40778725033a04c44e18b0d00ce0ada00dc1a101ea006619b8000802b044c00f80150342000419b8280802b007c01b80590032055400a401980b2007c01b8019002b000480480151d2d006601b803d00b201ac00c8fed0cfe005473f4019806e00f402c806b00e204840ab801b1d22027c744804d007e403400c403f9d3a04a41e58db4803700dc01e805900d601940ab801b007e05dc3fb885100fe0e7c256807d025e138400c407f813601ec03e94a72216018c026813680fb0a0438480e720ca18b2032c03d00b200dc0328071860e3dbc00a8e4a80cb0194035c5bb001204cc0384065824200dc0e2804d01a635246998ce3062a0b5c0648b0f28e60e6c0684059806e00f400f8007233651cc0db81d101a1007e01b8625007a007c04e80b700b2019481481e080cb00dc01e8625003e0164312801f013a02dc07a800901fe05ec0de947301e501661858625013a02dc40081e0809b480496381e1065500f601b803d0c4a03d407781bf02f602c405b8009037208b409080c903aa116c196881b0b9e440c33f403d850200dc01e90090626058c0ab816d0b62185c02c403d806e01340b1815702da16c430b80590a1613248cd87090b9e419416d818109de046401e405980520cb4052900d03720282026c00105ae06e474b403da01a12ea01bc03702aa019401e803700d61cfc39d804d15222004850815d00b201f4415842712ca0a040da822f04b20b545f2404d80521cfc39d87410e3e4aec2a3804d03c620041d2802500b20c8407882a9001202a2032c1bd006d00f639d806b006e06c4032803c80fb02340e24065834220ac044804903b500f6095803700d61cfc39d81bd038a2004046403780d61cfc39d8037034216e40998071001200f402dc5b901be185430993ff12fe102201ec1ab18c100de035873f0e76016c01b803d0012019201bc201006e392a01ec73f0e7600f4032d40903cd00f63a0873b0e7e1cd4035805b045a108447d803d0112019403e807f27da075a03ec09b00521cd43a083a90e761cfc03e84210aaa112c496908510f21e84140407d98be325c07f8c9e80cb00a42bf860327fe4aec486880100ca112c0eb403d813602242108029007a01f413b819503ca022c96b860280b72904003873b0e7e06dc035803d10022904046403d807a016c13d809f016204e2046c1e102c901ae39d811280bf002402681da80b7077c13d4037860e06841028f6a802300dc008805b00bd00de19280370023004408781bd098500de192803700bf0484261403785164fb401b805b81e2016c0c1820b0235016e145880100be03c439d81b100b61eca02fc0f10a86154c01488e5012e145404d87051282296c39b93f50a02047c8ef405b837e0a2c0c7837d04de065c7bf873b041a3e141238f8080af000402b80ef072500de0f4805f01aa0c940de81b1037e069425e85a30d4a1a2401b85a50b96016c931856f0a7e054c0c3808d01b22a340ab806a83d300a402a8840827f439409f416583ae002425380d080470594011410d821a008a036c30500450036011800d00d901ae035802280af003402b41e7801a0a1401141e5801a0c0c01141e3801a40820f0c00d05fa008a0eec023001a0bca0edc00d2469076600689c483af008c00682ee83ab008c00683f0839f00341c241c98556008a0e3c2af00450716228802283870b9c01141c1801a1704011414f801a053a001c003004506ee1188022836b1a4c01140cf819e008a0d9c023001a0a9a0d7c475004506b6144802283572acc01141a38046003411b41a1801a094c011419d85ca008a09dc13b0045066600682190045065610980228327008c006953c831b2b8c011418b804600341034187852a008a0c2cafd00450606011800d03dd05fe455802282f326dc0114175801a249a0b9c1dd004505b600681db004505a617a802282c7008c00681c482c31f4c011415d801a4cba0abc00d0382008a0aac00d035e008a0a8d24d0045052e0d18022828b00343f641418d8a)) (q (ReplayFast.packedGroup 6 0x240074021879e0072003c0070022003200dc01b006900460018233012e026c01482dc800f001c00e841d000606cc0c88097002200bc0b6822d01360082008c00700220c8400e804102920032020c025003a154c2a18003032206cc0e681450136025c0d480df045a00860a3800c802306cc010801c800f007420e854321de0104001800702d6007420e8543004a4fb43a1802f061a135c04d822911c206b4067802b00220034175804f02d10086010800c8083086c001c00d0342012c00082a9024600940ec801d0a86210420e8235029243bc03680410006061200cc4b30031016e0a0801880b30e6c00c40578802006202ac5390031014e001890680a3000c484400582420012026c1070031012e0818018808f105400c403f8006242a01ec003146100de0018a28806b000c4d4403180062742016c00313bd00ae0ac8004804f0cc400240258046069c00e4023a0920076002800302be119200dc153000900461c08004801b000c1c94005803a14043438019001a00749f6800500222e7c0778aed12ea14040e4802502a22e2c00d8a7711ca00b400a8097145e2e4a00dc00d0036007200ac02311c90046002801505160094008843e802b009400693ed002a00445cf4015800a00349f689750a02150c4008a5b012e00240138a77022a08cc47280150f09009e006801ba7da0534507400580060e4c00c800527da009c5cb8099162a06cc012891906e6471ca8481d701d22c640258166800b00140068034800b00345cf80051726283c08b802a800b006428085430aa6156c0068b9f01de009c012801b162e0cb400093ab0266001402d92ca804f045c0068027006200d658b800d173e009419681ba806300640068027173e03bc57680250aa6150c2808a0f00622e4c2528b17065a04b400088c502ae0a349d581a3018608540998111022a031415080fd14ed00c6013800d141e2e7c015c0250fe62c5a013d3ed003b007400184128047006407581af0045009601293ed00560072012c0190056006c01480f1001a2e6458b8b9f0a8614044008a5b01de283c012809708c2002404d814d14ee052400a803d172617740d3401b801a009c9f68b1700362e7a013c027172d00ae006802b02b6283a015c02b04860124097828f014d00ae01580a6803b000c5cb400d803a0034506402f81520024079401d8ef600bc08a801d0a86296c4728049006a0524018803f006e008c0c68125008e025c004870528860b7c05f40478342064c091804183923d9a01bc02f003a00d40a4803f0062239458c85430ab201e401b902d023a136c2738105008207340d081c901260c0201fc01912e224cc0ce8948806f150c52d902911ca00a40ee80b5009202140ed844d0e6e0182018c01d005e00d40a4854314b6045426a85630062050a01ac01d005e00dc01a8023017201e481684d5017240b408284e709ca136c08e802311ca01242a18559008200fc16e81cd015e02240d08aa5060100fe0b8816f11ea0704688800105e233d201ac77b022e00fc01a82c7162900fe5998823161900de017801d11ca2c643bd8054806300643bd801d0a86296c017808500be05cc47281172052485420e81dd00f202d42358d471a6604241cd8ae4803b006401b80ef0ef6045c018802f008e00fc0ad801c808f00dc08b815b00322cdc573803b2a82042409f403f80320244122804f033e075c0e580ad1ff2068409e403782b62e5a01ac179003100ce0ee8a5a805f05340068a74804f006c5884023834e0fa200ec17d162100660018069000605640294015945e1ccc026401183420432007c30d017d000e006800f0cee00543a18543001a009c3a280110e6e008c01480970136006442088e516360ad42b385152216047c27481dd017e0a2c1a9814904f20ca40014019801a003c4cc81590019004600a8745001a009c01b92010012003c00a87370052011c15c943c801f005439b800d004e00dc0078547259600240e1800d004e005439b800f0e8a00dc96593ed00460ccc3a18ac3001200440148155008e0004077814e8023151c0e381270315003e00a87450052005400680270032145419980230f4e00dc3a1802f27da003c0088041003a0f92008c029002a1e9c0068027066600643a18037004600bc9f6800f0a2a0044274809b10f10046004809b2216150c28a8121005200dc07c88e101c6004401981a70632052c01a806f0312033c1688397075d00d607c815500ae08cc01e403389ca04840ee8389089a05548168056801f150c00488e5004a093c04d88e1001e0ea418687ff01c100be28a802903c2075c04684a7087a13a400e81cd01ca06dc3d9401d808621e200cc00d006e057c8248019012205640654019a092057c0f681591459003600a80230f4e00dc00680310e861d1439b802f003a09fc5c687150166024429e8199003200cc01a81e103ae023425380731412145427480ed01f6035a01ac715016602440cc80190d563f84196839b03360f14573816117090076006802f0166024401b80150e861d1439b827f033200640118029003900be01b8015001a1d0c3a2873704fe008c014808302b601740778019005e007625292cb158603dc004801d07e900be00a87a7001a09fc0ad805d005e281a019c17521b600040358337001100be38a80ef01324ab496688808033) (q (ReplayFast.packedGroup 3 0x34015805100a600fc00e88e500922c640758543022a156401d800300f6008c002801f007a015400a80590032012c0268871012e1f6c42f8c270e0a011c06e84ab0146112402b80db011e01d403b80130f9e202c3fb92410016086c33780071dad002e0258e2b0b56001e17581d2800b014400e88e50092000c01c802d012e005c0054003801a003c002801d000600940148006801f001400e8003001a045447281490022025c58c804303661c141b98063036e0102003c8e5012e510c1254005800e0014004c02b00610016015800700420074002841d0006009401b8051003602ac02288e500b60fa404b824b0bc2) (ReplayFast.packedGroup 1 0x18001005600b2001c00d000a00742a1800314b6077401482b6800b00140044001809606840138000800b000c00e85430066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35070 : (runProg 6 (evenMask 217) (s35070,get4 s35070 0) p35070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h92 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7845,(R u1 Z3 1)⟩,⟨Z1108,(R (R Z5012 u76 76) u96 96),Z1108,Z1108⟩,⟨(R u45 Z1899 45),Z6232,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7281,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3759,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1195,(R Z5301 u126 126),Z1195,Z1195⟩,⟨(R u8 Z2068 8),Z6598,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2823,Z7474,Z2823,Z2823⟩⟩,⟨⟨(R u43 Z531 43),(R Z4106 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1496,(R (R Z5598 u90 90) u96 96),Z1496,Z1496⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6823,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u113 Z2924 113),Z7610,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u84 Z925 84),Z4696,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u16 Z1628 16),(R Z5767 u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2507 113),Z7141,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3234,Z7708,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R Z5032 u76 76),Z1136,Z1136⟩,⟨Z1975,Z6348,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7410,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3817,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1223 u20 20),(R Z5454 u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2101 u72 72),Z6700,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,Z7492,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z660 109),Z4240,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,(R (R Z5636 u90 90) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2321 109),Z6853,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7630,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4929 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1756,Z5789,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z7188,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3261,Z7776,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3614,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1157,(R Z5209 u90 90),Z1157,Z1157⟩,⟨Z2020,Z6442,Z2020,Z2020⟩,⟨Z2763,Z7428,Z2763,Z2763⟩⟩,⟨⟨(R Z350 u72 72),Z3866,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5501 u126 126),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2204,Z6752,Z2204,Z2204⟩,⟨Z2860,Z7535,Z2860,Z2860⟩⟩,⟨⟨Z767,(R Z4450 u90 90),Z767,Z767⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5696 u91 91) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2357 109),Z6877,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7658,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4965 u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z1815 107),Z5843,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7219,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3307 124),Z7792,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1179,(R Z5258 u96 96),Z1179,Z1179⟩,⟨Z2049,Z6492,Z2049,Z2049⟩,⟨Z2797,Z7457,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),Z3955,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5543 u96 96),Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z6791,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2880,Z7576,Z2880,Z2880⟩⟩,⟨⟨Z830,(R Z4562 u96 96),Z830,Z830⟩,⟨Z1587,Z5746,Z1587,Z1587⟩,⟨Z2475,Z7098,Z2475,Z2475⟩,⟨Z3160,Z7679,Z3160,Z3160⟩⟩,⟨⟨Z1082,(R (R Z4990 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1870,Z5996,Z1870,Z1870⟩,⟨Z2628,Z7242,Z2628,Z2628⟩,⟨Z3432,Z7821,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z7851,(R u1 Z8 1)⟩,⟨Z1122,(R (R Z5016 u76 76) u96 96),Z1122,Z1122⟩,⟨(R u109 Z1931 109),Z6304,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z7288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3767,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1199,(R Z5308 u126 126),Z1199,Z1199⟩,⟨Z2078,Z6632,Z2078,Z2078⟩,⟨Z2831,Z7478,Z2831,Z2831⟩⟩,⟨⟨Z567,(R (R Z4114 u76 76) u126 126),Z567,Z567⟩,⟨Z1500,(R (R Z5608 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z6828,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2942,Z7614,Z2942,Z2942⟩⟩,⟨⟨(R Z957 u20 20),Z4706,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1639 16),(R (R Z5772 u96 96) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2511 113),Z7152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3238,Z7715,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1140 70),(R (R Z5040 u76 76) u126 126),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1981,Z6402,Z1981,Z1981⟩,⟨Z2742,Z7415,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z309 8),Z3823,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1240 84),(R Z5465 u96 96),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6733,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,Z7501,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z703 78),(R Z4332 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1523,(R (R Z5653 u91 91) u96 96),Z1523,Z1523⟩,⟨(R u109 Z2325 109),Z6857,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7635,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4935 u76 76) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1771,Z5807,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z7193,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3266,Z7780,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1161,(R Z5222 u90 90),Z1161,Z1161⟩,⟨Z2026,Z6459,Z2026,Z2026⟩,⟨Z2773,Z7432,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z359 8),Z3875,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1312,(R Z5510 u90 90),Z1312,Z1312⟩,⟨(R u43 Z2223 43),Z6762,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2867,Z7546,Z2867,Z2867⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4474 u91 91) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1575,(R Z5708 u96 96),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6883,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3099 124),Z7664,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1044,(R Z4972 u76 76),Z1044,Z1044⟩,⟨(R u107 Z1828 107),Z5856,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7223,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3320,Z7797,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,(R Z5268 u96 96),Z1183,Z1183⟩,⟨(R u8 Z2053 8),Z6528,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2810,Z7461,Z2810,Z2810⟩⟩,⟨⟨Z455,(R Z4064 u76 76),Z455,Z455⟩,⟨(R Z1385 u28 28),(R Z5547 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2241 107),Z6805,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2884,Z7584,Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4571 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R Z5753 u96 96),Z1591,Z1591⟩,⟨(R Z2484 u80 80),Z7107,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3173,Z7683,Z3173,Z3173⟩⟩,⟨⟨Z1090,(R (R Z4994 u76 76) u91 91),Z1090,Z1090⟩,⟨Z1877,Z6016,Z1877,Z1877⟩,⟨(R (R Z2652 u20 20) u60 60),Z7247,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3439,Z7829,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u70 Z1127 70),(R Z5021 u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1960,Z6316,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z7398,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1204 8),(R Z5432 u90 90),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2086,Z6656,Z2086,Z2086⟩,⟨Z2835,Z7482,Z2835,Z2835⟩⟩,⟨⟨Z618,(R Z4120 u76 76),Z618,Z618⟩,⟨Z1507,(R (R Z5612 u90 90) u96 96),Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z6835,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2956,Z7620,Z2956,Z2956⟩⟩,⟨⟨Z962,Z4720,Z962,Z962⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5777 u96 96) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z7162,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3244,Z7732,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1149,(R (R Z5045 u76 76) u126 126),Z1149,Z1149⟩,⟨Z1986,Z6416,Z1986,Z1986⟩,⟨Z2748,Z7419,Z2748,Z2748⟩⟩,⟨⟨Z342,Z3829,Z342,Z342⟩,⟨Z1258,(R Z5469 u96 96),Z1258,Z1258⟩,⟨Z2176,Z6742,Z2176,Z2176⟩,⟨Z2852,Z7511,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z716 78),(R Z4364 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R (R Z5664 u91 91) u96 96),Z1530,Z1530⟩,⟨Z2329,Z6865,Z2329,Z2329⟩,⟨(R u107 Z3042 107),Z7641,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R Z4954 u76 76) u91 91),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1776,(R Z5816 u126 126),Z1776,Z1776⟩,⟨(R u113 Z2549 113),Z7198,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3273,Z7784,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1165,(R Z5233 u126 126),Z1165,Z1165⟩,⟨Z2035,Z6472,Z2035,Z2035⟩,⟨(R Z2782 u126 126),Z7438,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z363 8),Z3879,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1316,(R (R Z5522 u91 91) u96 96),Z1316,Z1316⟩,⟨(R u107 Z2227 107),Z6782,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2872,Z7567,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z784 16),(R Z4514 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1579,(R Z5712 u96 96),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7069,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3117 45),Z7669,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1065,(R (R Z4977 u76 76) u126 126),Z1065,Z1065⟩,⟨Z1849,Z5865,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z7229,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3328,Z7807,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R Z5272 u96 96),Z1187,Z1187⟩,⟨(R u8 Z2059 8),Z6578,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,Z7465,Z2815,Z2815⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4076 u76 76) u91 91),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1471,(R Z5570 u126 126),Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z6812,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2888,Z7599,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4582 u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,(R Z5757 u96 96),Z1614,Z1614⟩,⟨(R u49 Z2491 49),Z7116,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3180,Z7697,Z3180,Z3180⟩⟩,⟨⟨Z1095,(R (R (R Z5000 u76 76) u91 91) u126 126),Z1095,Z1095⟩,⟨Z1884,Z6146,Z1884,Z1884⟩,⟨(R u84 Z2661 84),Z7260,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3489,Z7834,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1131 70),(R (R Z5027 u76 76) u126 126),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1967 u6 6),Z6336,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),Z7404,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3810,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1215 8),(R (R Z5441 u90 90) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2097 u72 72),Z6688,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2839,Z7486,Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4216 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1514,(R Z5620 u90 90),Z1514,Z1514⟩,⟨(R u109 Z2316 109),Z6849,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2971,Z7626,Z2971,Z2971⟩⟩,⟨⟨Z981,(R (R Z4924 u76 76) u90 90),Z981,Z981⟩,⟨Z1731,(R Z5782 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z7167,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3252,Z7772,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3599,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,(R Z5050 u76 76),Z1153,Z1153⟩,⟨Z1990,Z6430,Z1990,Z1990⟩,⟨Z2755,Z7423,Z2755,Z2755⟩⟩,⟨⟨Z346,Z3845,Z346,Z346⟩,⟨Z1278,Z5483,Z1278,Z1278⟩,⟨Z2196,Z6746,Z2196,Z2196⟩,⟨Z2856,Z7531,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z732 16),Z4408,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1540 u14 14),(R (R Z5668 u91 91) u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2334 45),Z6871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7654,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z4959 u76 76),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1781,(R Z5830 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z7204,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3280,Z7788,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1175,(R Z5242 u90 90),Z1175,Z1175⟩,⟨Z2044,Z6480,Z2044,Z2044⟩,⟨(R Z2786 u126 126),Z7453,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3883,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1326,Z5537,Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z6787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2876,Z7572,Z2876,Z2876⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4550,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1583,(R Z5723 u126 126),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7078,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3147 109),Z7675,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1071,(R (R Z4982 u76 76) u90 90),Z1071,Z1071⟩,⟨Z1859,Z5978,Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z7236,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,Z7812,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3718,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1191,Z5287,Z1191,Z1191⟩,⟨Z2063,Z6588,Z2063,Z2063⟩,⟨Z2819,Z7469,Z2819,Z2819⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4096 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1489,Z5580,Z1489,Z1489⟩,⟨(R u107 Z2269 107),Z6817,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2892,Z7603,Z2892,Z2892⟩⟩,⟨⟨(R Z907 u20 20),Z4670,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5762 u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u49 Z2499 49),Z7137,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3184,Z7703,Z3184,Z3184⟩⟩,⟨⟨Z1100,(R Z5007 u76 76),Z1100,Z1100⟩,⟨Z1888,Z6186,Z1888,Z1888⟩,⟨(R u84 Z2667 84),Z7270,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3496,Z7839,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7847,(R u1 Z4 1)⟩,⟨Z1110,(R (R Z5013 u76 76) u96 96),Z1110,Z1110⟩,⟨(R u109 Z1918 109),Z6298,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2673 84),Z7282,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1196,Z5302,Z1196,Z1196⟩,⟨(R u8 Z2069 8),Z6599,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2827,Z7475,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z551 107),(R Z4107 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1497,(R Z5603 u90 90),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6824,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u113 Z2928 113),Z7611,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4702 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1629,(R Z5768 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2508 113),Z7142,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3235,Z7710,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3557,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1137 70),(R (R Z5034 u76 76) u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1976 70),Z6350,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,Z7411,Z2731,Z2731⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R u84 Z1228 84),Z5459,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6708,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,Z7497,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z663 109),(R Z4248 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1519,(R Z5638 u90 90),Z1519,Z1519⟩,⟨(R u109 Z2322 109),Z6854,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3011 43),Z7631,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4930 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1768,Z5791,Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z7189,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3262,Z7777,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R Z5212 u96 96),Z1158,Z1158⟩,⟨Z2021,Z6446,Z2021,Z2021⟩,⟨Z2764,Z7429,Z2764,Z2764⟩⟩,⟨⟨(R Z351 u72 72),Z3868,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5502,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2206,Z6753,Z2206,Z2206⟩,⟨Z2864,Z7536,Z2864,Z2864⟩⟩,⟨⟨(R Z772 u80 80),(R Z4451 u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1572,(R (R Z5700 u91 91) u126 126),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6879,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7659,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z4966 u76 76) u90 90),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u107 Z1818 107),(R Z5852 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7220,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7793,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z5263,Z1180,Z1180⟩,⟨Z2050,Z6500,Z2050,Z2050⟩,⟨Z2807,Z7458,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),(R Z4054 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z5544 u96 96),Z1377,Z1377⟩,⟨(R u107 Z2238 107),Z6792,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2881,Z7577,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4564 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,(R Z5748 u126 126),Z1588,Z1588⟩,⟨Z2478,Z7101,Z2478,Z2478⟩,⟨Z3162,Z7680,Z3162,Z3162⟩⟩,⟨⟨Z1083,(R (R Z4991 u76 76) u91 91),Z1083,Z1083⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R Z2649 u60 60),Z7243,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3433,Z7822,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u70 Z1124 70),(R (R Z5017 u76 76) u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1939,Z6306,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z7289,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3769,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1200,Z5309,Z1200,Z1200⟩,⟨Z2080,Z6638,Z2080,Z2080⟩,⟨Z2832,Z7479,Z2832,Z2832⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4115 u76 76) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1501,(R (R Z5609 u90 90) u96 96),Z1501,Z1501⟩,⟨(R u45 Z2301 45),Z6830,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2946,Z7617,Z2946,Z2946⟩⟩,⟨⟨(R Z958 u20 20),Z4708,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1641 16),(R Z5773 u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2512 113),Z7158,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3239,Z7721,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1141 70),(R Z5041 u76 76),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1982 70),Z6404,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2743,Z7416,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z310 8),Z3825,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5466 u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6734,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2849,Z7503,Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4350,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1524,(R Z5658 u91 91),Z1524,Z1524⟩,⟨(R u109 Z2326 109),Z6858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7637,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z4936 u76 76),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1772,(R Z5809 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z7194,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3267,Z7781,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3633,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1162,(R Z5223 u91 91),Z1162,Z1162⟩,⟨Z2028,Z6460,Z2028,Z2028⟩,⟨Z2776,Z7433,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z360 8),Z3876,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1313,(R (R Z5511 u90 90) u96 96),Z1313,Z1313⟩,⟨(R u43 Z2224 43),Z6763,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2868,Z7551,Z2868,Z2868⟩⟩,⟨⟨Z776,(R (R Z4476 u91 91) u96 96),Z776,Z776⟩,⟨Z1576,(R Z5709 u96 96),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7042,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3105,Z7666,Z3105,Z3105⟩⟩,⟨⟨Z1050,(R Z4973 u76 76),Z1050,Z1050⟩,⟨(R u107 Z1830 107),(R Z5858 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z7224,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3321,Z7798,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,(R Z5269 u96 96),Z1184,Z1184⟩,⟨Z2055,Z6530,Z2055,Z2055⟩,⟨Z2811,Z7462,Z2811,Z2811⟩⟩,⟨⟨Z459,(R Z4068 u76 76),Z459,Z459⟩,⟨Z1466,(R (R Z5549 u96 96) u126 126),Z1466,Z1466⟩,⟨Z2242,Z6806,Z2242,Z2242⟩,⟨Z2885,Z7587,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4572 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1592,(R Z5754 u96 96),Z1592,Z1592⟩,⟨(R Z2485 u80 80),Z7109,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3174,Z7684,Z3174,Z3174⟩⟩,⟨⟨Z1091,(R (R Z4995 u76 76) u91 91),Z1091,Z1091⟩,⟨Z1879,Z6024,Z1879,Z1879⟩,⟨(R (R Z2653 u20 20) u60 60),Z7257,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3460,Z7831,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5022 u76 76),Z1128,Z1128⟩,⟨Z1964,Z6322,Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z7400,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u8 Z1209 8),(R (R Z5433 u90 90) u96 96),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2087,Z6674,Z2087,Z2087⟩,⟨Z2836,Z7483,Z2836,Z2836⟩⟩,⟨⟨(R u45 Z634 45),Z4196,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1509,(R (R Z5613 u90 90) u96 96),Z1509,Z1509⟩,⟨(R u109 Z2313 109),Z6837,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2964,Z7622,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z968 84),(R Z4732 u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5778 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z7163,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3246,Z7769,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z1150,(R Z5046 u76 76),Z1150,Z1150⟩,⟨(R u70 Z1987 70),Z6418,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,Z7420,Z2749,Z2749⟩⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,⟨Z1261,(R (R Z5471 u96 96) u126 126),Z1261,Z1261⟩,⟨Z2177,Z6743,Z2177,Z2177⟩,⟨Z2853,Z7513,Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4382 u96 96),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1532,(R (R Z5665 u91 91) u96 96),Z1532,Z1532⟩,⟨(R u45 Z2330 45),Z6868,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3079 124),Z7642,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4956 u76 76) u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1778,Z5818,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3274,Z7785,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1166,Z5234,Z1166,Z1166⟩,⟨Z2038,Z6474,Z2038,Z2038⟩,⟨Z2783,Z7440,Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3880,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1317,(R Z5527 u91 91),Z1317,Z1317⟩,⟨(R u107 Z2228 107),Z6784,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2873,Z7569,Z2873,Z2873⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4516 u96 96),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1580,(R Z5713 u96 96),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7070,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3121 45),Z7672,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1067,(R Z4978 u76 76),Z1067,Z1067⟩,⟨Z1850,(R Z5868 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7230,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3337,Z7808,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z1188,(R Z5273 u96 96),Z1188,Z1188⟩,⟨Z2060,Z6582,Z2060,Z2060⟩,⟨Z2816,Z7466,Z2816,Z2816⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4082 u76 76) u96 96),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1477,Z5572,Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z6813,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2889,Z7600,Z2889,Z2889⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4584 u96 96) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1618,(R (R Z5759 u96 96) u126 126),Z1618,Z1618⟩,⟨(R u49 Z2492 49),Z7117,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3181,Z7699,Z3181,Z3181⟩⟩,⟨⟨Z1096,(R (R Z5001 u76 76) u91 91),Z1096,Z1096⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R u124 Z2662 124),Z7261,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3491,Z7836,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1133 70),(R Z5028 u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1969 u6 6),Z6342,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z7405,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3811,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1216,(R (R Z5444 u91 91) u96 96),Z1216,Z1216⟩,⟨(R Z2098 u72 72),Z6690,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2840,Z7487,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4224,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1515,(R (R Z5623 u90 90) u126 126),Z1515,Z1515⟩,⟨(R u109 Z2317 109),Z6850,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2972 u60 60),Z7627,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z988 u91 91),(R (R Z4925 u76 76) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1742,(R (R Z5784 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z7168,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z7773,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R (R Z5052 u76 76) u126 126),Z1154,Z1154⟩,⟨Z1996,Z6434,Z1996,Z1996⟩,⟨Z2756,Z7425,Z2756,Z2756⟩⟩,⟨⟨(R Z347 u72 72),Z3847,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1279,Z5494,Z1279,Z1279⟩,⟨Z2201,Z6747,Z2201,Z2201⟩,⟨Z2857,Z7532,Z2857,Z2857⟩⟩,⟨⟨Z750,(R Z4414 u126 126),Z750,Z750⟩,⟨Z1541,(R (R (R Z5670 u91 91) u96 96) u126 126),Z1541,Z1541⟩,⟨(R u45 Z2335 45),Z6872,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7655,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4961 u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,Z5831,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7206,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3284,Z7789,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1176,(R Z5247 u91 91),Z1176,Z1176⟩,⟨Z2046,Z6482,Z2046,Z2046⟩,⟨Z2787,Z7454,Z2787,Z2787⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3884,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1327,(R Z5540 u126 126),Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z6788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2877,Z7573,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4554 u96 96),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1584,(R Z5736 u126 126),Z1584,Z1584⟩,⟨Z2435,Z7079,Z2435,Z2435⟩,⟨(R u109 Z3150 109),Z7676,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1072,(R (R Z4986 u76 76) u90 90),Z1072,Z1072⟩,⟨Z1864,Z5982,Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z7237,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3395,Z7815,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3722,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1192,Z5291,Z1192,Z1192⟩,⟨(R u8 Z2064 8),Z6590,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2820,Z7470,Z2820,Z2820⟩⟩,⟨⟨Z512,(R Z4102 u76 76),Z512,Z512⟩,⟨Z1493,(R Z5582 u126 126),Z1493,Z1493⟩,⟨(R u107 Z2270 107),Z6820,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2893,Z7604,Z2893,Z2893⟩⟩,⟨⟨Z908,Z4674,Z908,Z908⟩,⟨(R Z1622 u96 96),(R Z5763 u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2500 49),Z7138,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3211,Z7704,Z3211,Z3211⟩⟩,⟨⟨Z1102,(R Z5008 u76 76),Z1102,Z1102⟩,⟨Z1889,Z6206,Z1889,Z1889⟩,⟨(R u124 Z2668 124),Z7271,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3498,Z7841,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7848,(R u1 Z5 1)⟩,⟨Z1113,(R (R Z5014 u76 76) u96 96),Z1113,Z1113⟩,⟨(R u109 Z1924 109),Z6300,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7285,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3763,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1197,Z5303,Z1197,Z1197⟩,⟨Z2076,Z6600,Z2076,Z2076⟩,⟨Z2828,Z7476,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z556 107),(R Z4108 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1498,(R Z5604 u90 90),Z1498,Z1498⟩,⟨(R u45 Z2298 45),Z6825,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2934 113),Z7612,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z936,(R Z4703 u126 126),Z936,Z936⟩,⟨(R u16 Z1633 16),(R Z5769 u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2509 113),Z7144,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3236,Z7711,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1138 70),(R Z5035 u76 76),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1979 70),Z6356,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,Z7412,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z305 8),Z3820,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1231,(R Z5462 u126 126),Z1231,Z1231⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6710,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2845,Z7499,Z2845,Z2845⟩⟩,⟨⟨(R u109 Z664 109),Z4252,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1520,(R (R Z5645 u90 90) u126 126),Z1520,Z1520⟩,⟨(R u109 Z2323 109),Z6855,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3018 43),Z7632,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z4932 u76 76),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1769,Z5792,Z1769,Z1769⟩,⟨(R u49 Z2526 49),Z7190,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,Z7778,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,Z5217,Z1159,Z1159⟩,⟨Z2023,Z6457,Z2023,Z2023⟩,⟨Z2770,Z7430,Z2770,Z2770⟩⟩,⟨⟨Z352,Z3873,Z352,Z352⟩,⟨(R Z1305 u90 90),(R Z5504 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2213 43),Z6755,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2865,Z7537,Z2865,Z2865⟩⟩,⟨⟨(R Z773 u80 80),(R Z4466 u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1573,(R Z5701 u91 91),Z1573,Z1573⟩,⟨(R u109 Z2360 109),Z6880,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7662,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4967 u76 76) u91 91),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1819 107),Z5853,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z7221,Z2574,Z2574⟩,⟨Z3317,Z7795,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z5264,Z1181,Z1181⟩,⟨Z2051,Z6506,Z2051,Z2051⟩,⟨Z2808,Z7459,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1378,(R Z5545 u96 96),Z1378,Z1378⟩,⟨(R u107 Z2239 107),Z6797,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2882,Z7579,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4569 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1589,Z5749,Z1589,Z1589⟩,⟨Z2482,Z7103,Z2482,Z2482⟩,⟨Z3169,Z7681,Z3169,Z3169⟩⟩,⟨⟨Z1088,(R (R (R Z4992 u76 76) u91 91) u96 96),Z1088,Z1088⟩,⟨Z1875,Z6008,Z1875,Z1875⟩,⟨(R (R Z2650 u20 20) u60 60),Z7244,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3434,Z7823,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1125,(R (R (R Z5019 u76 76) u96 96) u126 126),Z1125,Z1125⟩,⟨Z1943,Z6308,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z7291,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,(R Z5312 u126 126),Z1201,Z1201⟩,⟨Z2081,Z6646,Z2081,Z2081⟩,⟨Z2833,Z7480,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4116 u76 76) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1503,(R (R Z5610 u90 90) u96 96),Z1503,Z1503⟩,⟨(R u45 Z2306 45),Z6832,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2952,Z7618,Z2952,Z2952⟩⟩,⟨⟨(R Z959 u20 20),(R Z4714 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1645 16),(R Z5774 u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2513 113),Z7159,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3241,Z7728,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,(R Z5042 u76 76),Z1143,Z1143⟩,⟨(R u70 Z1984 70),Z6406,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2744,Z7417,Z2744,Z2744⟩⟩,⟨⟨Z340,Z3826,Z340,Z340⟩,⟨Z1254,(R Z5467 u96 96),Z1254,Z1254⟩,⟨Z2155,Z6739,Z2155,Z2155⟩,⟨Z2850,Z7506,Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4352,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1526,(R Z5662 u91 91),Z1526,Z1526⟩,⟨(R u109 Z2327 109),Z6859,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7638,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z4952 u76 76),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1773,Z5810,Z1773,Z1773⟩,⟨(R u49 Z2531 49),Z7196,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3268,Z7782,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z5224,Z1163,Z1163⟩,⟨Z2029,Z6466,Z2029,Z2029⟩,⟨Z2779,Z7435,Z2779,Z2779⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3877,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1314,(R Z5517 u90 90),Z1314,Z1314⟩,⟨(R u43 Z2225 43),Z6780,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2869,Z7560,Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4494 u91 91),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1577,(R Z5710 u96 96),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7052,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3108 45),Z7667,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1063,(R Z4974 u76 76),Z1063,Z1063⟩,⟨Z1833,(R Z5862 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z7226,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3322,Z7803,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1185,(R Z5270 u96 96),Z1185,Z1185⟩,⟨(R u8 Z2056 8),Z6532,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2812,Z7463,Z2812,Z2812⟩⟩,⟨⟨Z475,(R (R Z4070 u76 76) u90 90),Z475,Z475⟩,⟨Z1467,(R Z5550 u96 96),Z1467,Z1467⟩,⟨(R u43 Z2243 43),Z6809,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2886,Z7597,Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4574 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1612,(R Z5755 u96 96),Z1612,Z1612⟩,⟨(R Z2486 u80 80),Z7112,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3176,Z7686,Z3176,Z3176⟩⟩,⟨⟨Z1093,(R (R Z4997 u76 76) u91 91),Z1093,Z1093⟩,⟨Z1880,Z6118,Z1880,Z1880⟩,⟨(R (R Z2654 u20 20) u60 60),Z7258,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3464,Z7832,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1129 70),(R Z5024 u76 76),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z1965 u6 6),Z6330,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),Z7402,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1210,(R Z5438 u90 90),Z1210,Z1210⟩,⟨Z2089,Z6678,Z2089,Z2089⟩,⟨Z2837,Z7484,Z2837,Z2837⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4212,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1510,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1510,Z1510⟩,⟨(R u109 Z2314 109),Z6838,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2965,Z7623,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z969 84),(R Z4922 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5779 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z7164,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3248,Z7770,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1151,(R Z5047 u76 76),Z1151,Z1151⟩,⟨(R u70 Z1988 70),Z6422,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,Z7421,Z2750,Z2750⟩⟩,⟨⟨Z344,Z3831,Z344,Z344⟩,⟨Z1275,(R Z5472 u96 96),Z1275,Z1275⟩,⟨Z2178,Z6744,Z2178,Z2178⟩,⟨Z2854,Z7520,Z2854,Z2854⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4384 u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1534,(R (R Z5666 u91 91) u96 96),Z1534,Z1534⟩,⟨(R u45 Z2331 45),Z6869,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7652,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4957 u76 76),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1779,Z5819,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z7201,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3278,Z7786,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z88,Z88⟩,⟨Z1167,(R (R Z5235 u90 90) u91 91),Z1167,Z1167⟩,⟨Z2041,Z6476,Z2041,Z2041⟩,⟨(R Z2784 u126 126),Z7442,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3881,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1324,(R Z5531 u91 91),Z1324,Z1324⟩,⟨(R u107 Z2230 107),Z6785,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2874,Z7570,Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4534,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1581,(R (R Z5715 u96 96) u126 126),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7073,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),Z7673,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1068,(R (R Z4980 u76 76) u90 90),Z1068,Z1068⟩,⟨Z1853,(R Z5871 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7232,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3339,Z7809,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3715,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1189,(R (R Z5275 u96 96) u126 126),Z1189,Z1189⟩,⟨Z2061,Z6584,Z2061,Z2061⟩,⟨Z2817,Z7467,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4084 u76 76) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1487,Z5577,Z1487,Z1487⟩,⟨(R u43 Z2249 43),Z6814,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2890,Z7601,Z2890,Z2890⟩⟩,⟨⟨(R Z905 u20 20),(R Z4586 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1619 u91 91) u96 96),(R Z5760 u96 96),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u49 Z2495 49),Z7125,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3182,Z7701,Z3182,Z3182⟩⟩,⟨⟨Z1097,(R (R Z5002 u76 76) u96 96),Z1097,Z1097⟩,⟨Z1886,Z6174,Z1886,Z1886⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7263,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3493,Z7837,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R Z5030 u76 76),Z1134,Z1134⟩,⟨Z1970,Z6344,Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z7406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3813,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1217 8),(R Z5449 u91 91),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2099 u72 72),Z6694,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2841,Z7488,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),Z4232,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1516,(R Z5627 u90 90),Z1516,Z1516⟩,⟨(R u109 Z2319 109),Z6851,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2975 124),Z7628,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4926 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1754,(R Z5785 u96 96),Z1754,Z1754⟩,⟨Z2522,Z7169,Z2522,Z2522⟩,⟨Z3258,Z7774,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R Z5053 u76 76),Z1155,Z1155⟩,⟨Z2006,Z6436,Z2006,Z2006⟩,⟨Z2757,Z7426,Z2757,Z2757⟩⟩,⟨⟨(R Z348 u72 72),Z3854,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1299,Z5495,Z1299,Z1299⟩,⟨Z2202,Z6749,Z2202,Z2202⟩,⟨Z2858,Z7533,Z2858,Z2858⟩⟩,⟨⟨Z761,(R Z4416 u126 126),Z761,Z761⟩,⟨(R Z1544 u14 14),(R (R Z5671 u91 91) u96 96),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 Z2337 45),Z6873,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3092 124),Z7656,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z4962 u76 76),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1784,(R Z5833 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z7213,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3295 124),Z7790,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1177,(R (R Z5248 u91 91) u96 96),Z1177,Z1177⟩,⟨Z2047,Z6486,Z2047,Z2047⟩,⟨Z2795,Z7455,Z2795,Z2795⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R Z1328 u28 28),Z5541,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2235 107),Z6789,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2878,Z7574,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z796 16),(R Z4558 u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1585,Z5743,Z1585,Z1585⟩,⟨(R u16 Z2455 16),Z7081,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 Z3151 109),Z7677,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1076,(R (R Z4987 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1866,Z5984,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z7239,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3412,Z7816,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3756,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1193,(R Z5296 u126 126),Z1193,Z1193⟩,⟨(R u8 Z2065 8),Z6596,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2821,Z7471,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z519 43),(R Z4104 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1494,(R Z5586 u126 126),Z1494,Z1494⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6821,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u49 Z2902 49),Z7606,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z921 84),Z4675,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1623 u91 91) u96 96),(R Z5764 u96 96),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u49 Z2505 49),Z7139,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3220,Z7706,Z3220,Z3220⟩⟩,⟨⟨Z1104,(R (R Z5010 u76 76) u126 126),Z1104,Z1104⟩,⟨Z1890,Z6218,Z1890,Z1890⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7277,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3500,Z7842,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7850,(R u1 Z7 1)⟩,⟨(R Z1119 u6 6),(R (R Z5015 u76 76) u96 96),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u109 Z1930 109),Z6302,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z7286,Z2681,Z2681⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3765,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1198,(R Z5305 u126 126),Z1198,Z1198⟩,⟨Z2077,Z6630,Z2077,Z2077⟩,⟨Z2830,Z7477,Z2830,Z2830⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4113 u76 76) u126 126),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1499,(R (R Z5606 u90 90) u126 126),Z1499,Z1499⟩,⟨(R u45 Z2299 45),Z6827,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2937 113),Z7613,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z954,(R Z4704 u126 126),Z954,Z954⟩,⟨Z1634,(R Z5770 u96 96),Z1634,Z1634⟩,⟨(R u113 Z2510 113),Z7149,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,Z7712,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R Z5037 u76 76),Z1139,Z1139⟩,⟨Z1980,Z6368,Z1980,Z1980⟩,⟨Z2736,Z7414,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z308 8),Z3821,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1234 84),(R Z5464 u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6712,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,Z7500,Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4330 u96 96),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1521,(R (R Z5652 u90 90) u126 126),Z1521,Z1521⟩,⟨(R u109 Z2324 109),Z6856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3019 43),Z7634,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4933 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1770,Z5798,Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z7191,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3264,Z7779,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R Z5220 u126 126),Z1160,Z1160⟩,⟨Z2025,Z6458,Z2025,Z2025⟩,⟨Z2772,Z7431,Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3874,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1306 u91 91),(R Z5508 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2222 43),Z6758,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2866,Z7538,Z2866,Z2866⟩⟩,⟨⟨(R Z774 u80 80),(R Z4470 u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1574,(R (R Z5707 u91 91) u126 126),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6882,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7663,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z1042,(R (R Z4969 u76 76) u96 96),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z5855 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z7222,Z2575,Z2575⟩,⟨Z3318,Z7796,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨Z2052,Z6518,Z2052,Z2052⟩,⟨Z2809,Z7460,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z449 65),(R Z4062 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1383 u28 28),(R Z5546 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2883,Z7581,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4570 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1590,(R Z5752 u126 126),Z1590,Z1590⟩,⟨(R Z2483 u80 80),Z7106,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3171,Z7682,Z3171,Z3171⟩⟩,⟨⟨Z1089,(R (R Z4993 u76 76) u91 91),Z1089,Z1089⟩,⟨Z1876,Z6014,Z1876,Z1876⟩,⟨(R Z2651 u20 20),Z7246,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3437,Z7825,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1126,(R (R Z5020 u76 76) u96 96),Z1126,Z1126⟩,⟨Z1955,Z6314,Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z7292,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,(R Z5418 u90 90),Z1203,Z1203⟩,⟨Z2083,Z6654,Z2083,Z2083⟩,⟨Z2834,Z7481,Z2834,Z2834⟩⟩,⟨⟨(R Z589 u28 28),(R Z4118 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1506,(R (R Z5611 u90 90) u96 96),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z6833,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2953,Z7619,Z2953,Z2953⟩⟩,⟨⟨(R Z960 u20 20),(R Z4716 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1647 u28 28),(R Z5775 u96 96),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u113 Z2514 113),Z7160,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3242,Z7729,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R Z5043 u76 76),Z1148,Z1148⟩,⟨(R u70 Z1985 70),Z6414,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2746,Z7418,Z2746,Z2746⟩⟩,⟨⟨Z341,Z3827,Z341,Z341⟩,⟨Z1255,(R Z5468 u96 96),Z1255,Z1255⟩,⟨Z2175,Z6741,Z2175,Z2175⟩,⟨Z2851,Z7508,Z2851,Z2851⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4362 u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1528,(R (R Z5663 u91 91) u96 96),Z1528,Z1528⟩,⟨(R u109 Z2328 109),Z6863,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3037 107),Z7639,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4953 u76 76) u90 90),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1774,(R Z5812 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z7197,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3272,Z7783,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1164,(R Z5225 u96 96),Z1164,Z1164⟩,⟨Z2032,Z6470,Z2032,Z2032⟩,⟨(R Z2781 u126 126),Z7436,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3878,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1315,(R Z5521 u91 91),Z1315,Z1315⟩,⟨(R u107 Z2226 107),Z6781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2870,Z7563,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z783 16),(R Z4510 u91 91),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1578,(R Z5711 u96 96),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7068,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3115 45),Z7668,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1064,(R Z4975 u76 76),Z1064,Z1064⟩,⟨Z1837,(R Z5864 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z7227,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3325,Z7804,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R Z5271 u96 96),Z1186,Z1186⟩,⟨(R u8 Z2058 8),Z6574,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2813,Z7464,Z2813,Z2813⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4074 u76 76) u91 91),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1468,Z5562,Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z6811,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2887,Z7598,Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4576 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1613,(R Z5756 u96 96),Z1613,Z1613⟩,⟨(R u49 Z2490 49),Z7114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3179,Z7687,Z3179,Z3179⟩⟩,⟨⟨Z1094,(R (R Z4998 u76 76) u91 91),Z1094,Z1094⟩,⟨Z1882,Z6136,Z1882,Z1882⟩,⟨(R u124 Z2659 124),Z7259,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3488,Z7833,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,(R Z5025 u76 76),Z1130,Z1130⟩,⟨(R Z1966 u6 6),Z6334,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),Z7403,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3800,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1211 8),(R Z5439 u90 90),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2092,Z6686,Z2092,Z2092⟩,⟨Z2838,Z7485,Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4214 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1513,(R (R Z5616 u90 90) u96 96),Z1513,Z1513⟩,⟨(R u109 Z2315 109),Z6848,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2968 u60 60),Z7625,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4923 u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5781 u96 96) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z7166,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3250,Z7771,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1152,(R (R Z5049 u76 76) u126 126),Z1152,Z1152⟩,⟨(R u70 Z1989 70),Z6426,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2754,Z7422,Z2754,Z2754⟩⟩,⟨⟨Z345,Z3835,Z345,Z345⟩,⟨Z1276,Z5476,Z1276,Z1276⟩,⟨Z2180,Z6745,Z2180,Z2180⟩,⟨Z2855,Z7521,Z2855,Z2855⟩⟩,⟨⟨Z724,Z4402,Z724,Z724⟩,⟨Z1537,(R (R Z5667 u91 91) u96 96),Z1537,Z1537⟩,⟨(R u45 Z2332 45),Z6870,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7653,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z4958 u76 76),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1780,Z5828,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z7202,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3279,Z7787,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1173,(R (R Z5237 u90 90) u96 96),Z1173,Z1173⟩,⟨Z2043,Z6478,Z2043,Z2043⟩,⟨(R Z2785 u126 126),Z7443,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z372 8),Z3882,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1325,(R Z5532 u96 96),Z1325,Z1325⟩,⟨(R u107 Z2232 107),Z6786,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2875,Z7571,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z787 16),(R Z4546 u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1582,(R Z5716 u96 96),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7076,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),Z7674,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1070,(R (R (R Z4981 u76 76) u90 90) u96 96),Z1070,Z1070⟩,⟨Z1856,Z5970,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7234,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3357,Z7811,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3716,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1190,(R Z5276 u96 96),Z1190,Z1190⟩,⟨(R u8 Z2062 8),Z6586,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,Z7468,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z503 78),(R Z4092 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1488,(R Z5579 u126 126),Z1488,Z1488⟩,⟨(R u43 Z2251 43),Z6816,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2891,Z7602,Z2891,Z2891⟩⟩,⟨⟨(R Z906 u20 20),(R Z4588 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1620 u91 91) u96 96),(R Z5761 u96 96),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u49 Z2496 49),Z7127,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3183,Z7702,Z3183,Z3183⟩⟩,⟨⟨Z1099,(R Z5004 u76 76),Z1099,Z1099⟩,⟨Z1887,Z6182,Z1887,Z1887⟩,⟨(R u124 Z2665 124),Z7264,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3495,Z7838,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1135 70),(R Z5031 u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u70 Z1973 70),Z6346,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2725 113),Z7409,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3816,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1221 8),(R (R Z5452 u91 91) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2100 u72 72),Z6698,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2842,Z7489,Z2842,Z2842⟩⟩,⟨⟨(R u109 Z659 109),Z4234,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1517,(R Z5631 u90 90),Z1517,Z1517⟩,⟨(R u109 Z2320 109),Z6852,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2986 124),Z7629,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R Z4927 u76 76) u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1755,(R (R Z5788 u96 96) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z7170,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3260,Z7775,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1156,(R (R Z5056 u76 76) u126 126),Z1156,Z1156⟩,⟨Z2017,Z6438,Z2017,Z2017⟩,⟨Z2759,Z7427,Z2759,Z2759⟩⟩,⟨⟨(R Z349 u72 72),Z3861,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1301 u90 90) u91 91),Z5499,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2203,Z6751,Z2203,Z2203⟩,⟨Z2859,Z7534,Z2859,Z2859⟩⟩,⟨⟨Z764,(R (R Z4430 u90 90) u96 96),Z764,Z764⟩,⟨(R u78 Z1553 78),(R (R Z5691 u91 91) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2356 109),Z6874,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7657,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R (R Z4964 u76 76) u126 126),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u43 Z1789 43),(R Z5837 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z7215,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3296 124),Z7791,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1178,(R Z5257 u91 91),Z1178,Z1178⟩,⟨Z2048,Z6490,Z2048,Z2048⟩,⟨Z2796,Z7456,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u28 28),(R Z5542 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2236 107),Z6790,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2879,Z7575,Z2879,Z2879⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4560 u96 96),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1586,(R Z5745 u126 126),Z1586,Z1586⟩,⟨Z2456,Z7086,Z2456,Z2456⟩,⟨(R Z3153 u126 126),Z7678,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1077,(R (R (R Z4989 u76 76) u90 90) u126 126),Z1077,Z1077⟩,⟨Z1867,Z5994,Z1867,Z1867⟩,⟨Z2626,Z7240,Z2626,Z2626⟩,⟨Z3417,Z7819,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3758,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1194,Z5298,Z1194,Z1194⟩,⟨(R u8 Z2067 8),Z6597,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2822,Z7473,Z2822,Z2822⟩⟩,⟨⟨(R u43 Z522 43),(R Z4105 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1495,(R (R (R Z5588 u90 90) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u107 Z2273 107),Z6822,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2916,Z7608,Z2916,Z2916⟩⟩,⟨⟨(R u84 Z922 84),Z4694,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1627,(R (R Z5766 u96 96) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2506 113),Z7140,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3232,Z7707,Z3232,Z3232⟩⟩,⟨⟨Z1106,(R Z5011 u76 76),Z1106,Z1106⟩,⟨(R u45 Z1892 45),Z6230,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2671 124),Z7279,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3501,Z7843,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35070 ok35070)
