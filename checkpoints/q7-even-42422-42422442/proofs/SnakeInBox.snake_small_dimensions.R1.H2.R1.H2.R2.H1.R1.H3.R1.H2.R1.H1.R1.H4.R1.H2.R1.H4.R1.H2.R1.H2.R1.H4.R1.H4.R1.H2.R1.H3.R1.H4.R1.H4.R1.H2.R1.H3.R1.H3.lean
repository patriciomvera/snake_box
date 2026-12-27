import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s41554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615731) (lf 7674692301558441803812) (lf 57349)) (node (lf 33538393350181) (lf 123158389325859) (lf 33538393350181) (lf 33538393350181)) (node (lf 12819292335) (lf 1134990677303558168) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 9298167929425630068808) (lf 1843297) (lf 1843297))) (node (node (lf 10268778629) (lf 141304224555201) (lf 9445588743135569625130) (lf 10268778629)) (node (lf 131403384938639) (lf 1135002774548742190) (lf 131403384938639) (lf 131403384938639)) (node (lf 4899528711) (lf 8265096202707324796972) (lf 4899528711) (lf 4899528711)) (node (lf 15638257863) (lf 1153037512211431432) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 3457327) (lf 8707800052675719594040) (lf 1237015)) (node (lf 846777896962130068) (lf 123156241842252) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 100949364644900102929432590) (lf 9298113871936450363438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 9445471630853560107016) (lf 1957999) (lf 1957999))) (node (node (lf 1368103) (lf 3375457) (lf 1368103) (lf 1368103)) (node (lf 105016045559987) (lf 783709906502271000) (lf 105016045559987) (lf 105016045559987)) (node (lf 729159) (lf 900822188511789114) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 8707655914397899292686) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1204359) (lf 114852675792889672658419772) (lf 8781713118765142343716) (lf 1204359)) (node (lf 130304812916909) (lf 107212584878104) (lf 130304812916909) (lf 130304812916909)) (node (lf 8657575997) (lf 7084369473998944649260) (lf 8657575997) (lf 8657575997)) (node (lf 876611) (lf 1080987063388209228) (lf 876611) (lf 876611))) (node (node (lf 11543855236) (lf 3350935) (lf 8707664940288851722288) (lf 11543855236)) (node (lf 62126769446957) (lf 1135014320695902262) (lf 62126769446957) (lf 62126769446957)) (node (lf 57729259970569) (lf 7084369475098456277038) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 950360687853895722) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3825410069) (lf 3391803) (lf 8707746011679214305340) (lf 3825410069)) (node (lf 135802102669491) (lf 1080980469741125716) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436465229) (lf 9297996782744185028662) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 8707655911099364409352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15637733541) (lf 3260777) (lf 15637733541) (lf 15637733541)) (node (lf 68723570860077) (lf 7822257240352062128152) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 7822320312737077985344) (lf 1777753) (lf 1777753)) (node (lf 7986896947) (lf 9445669792535699652622) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 10000343173) (lf 9445872513899808129212) (lf 8707709970787567370278) (lf 10000343173)) (node (lf 61026184060943) (lf 878297596391964716) (lf 61026184060943) (lf 61026184060943)) (node (lf 869299194305118384) (lf 837764096744439852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1597603) (lf 9298167932724164952142) (lf 1597603) (lf 1597603))) (node (node (lf 663567) (lf 3293461) (lf 9445588746434104508464) (lf 663567)) (node (lf 11289668611578869858322) (lf 900827140743299136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119310502109321) (lf 837765196256067630) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 950373883201585212) (lf 16846266603) (lf 16846266603))) (node (node (lf 1810581) (lf 3293511) (lf 9003083068043453907004) (lf 1810581)) (node (lf 35737953558553) (lf 1135039060579942512) (lf 35737953558553) (lf 35737953558553)) (node (lf 7584096337) (lf 100063611813942) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202601) (lf 9445579717244617195528) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 15637880969) (lf 3482023) (lf 15637880969) (lf 15637880969)) (node (lf 12953559213) (lf 7600959361861928157208) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 927847084408291392) (lf 14564270233) (lf 14564270233)) (node (lf 16980549875) (lf 8707691946493453205524) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 9597689991) (lf 70927023808577) (lf 8707664936990316838954) (lf 9597689991)) (node (lf 97318524510351) (lf 107213927415852) (lf 97318524510351) (lf 97318524510351)) (node (lf 55531042086981) (lf 8855337969871575646252) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 1080987063925211232) (lf 15638241445) (lf 15638241445))) (node (node (lf 10182981044251920580612) (lf 3211559) (lf 8707691962986127622194) (lf 10182981044251920580612)) (node (lf 12685041829) (lf 105561572507683) (lf 12685041829) (lf 12685041829)) (node (lf 13893197963) (lf 900815591039369262) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 6272532570977943535624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 352291) (lf 3490127) (lf 9003074071839315427408) (lf 352291)) (node (lf 12953526425) (lf 8264916047727113371672) (lf 12953526425) (lf 12953526425)) (node (lf 1728659) (lf 1080963974181027894) (lf 1728659) (lf 1728659)) (node (lf 111225898279995991999184976) (lf 9003074032256896827400) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 129204361732267) (lf 3219847) (lf 129204361732267) (lf 129204361732267)) (node (lf 69823350956079) (lf 8855364980474223640600) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 105561572966464) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 8707628904894762926116) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 90119) (lf 16980599019) (lf 9002857874867945439268) (lf 90119)) (node (lf 11068532865974057410602) (lf 878296495538143256) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 35738356260913) (lf 6862972516317008347180) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345441489) (lf 109959619477576) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900803497552822404) (lf 141304157438144) (lf 8560226092389193351210) (lf 900803497552822404)) (node (lf 8781442908838841073806) (lf 107214061682734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893181639) (lf 954857687458938924) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 950352989795991572) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253527) (lf 3326257) (lf 8781713129760258621496) (lf 1253527)) (node (lf 1098981675118133396) (lf 13087211596) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 131405666967751) (lf 9298167915131978907694) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 6494019600652427411464) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10847144907794593103878) (lf 3490145) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 105015911276715) (lf 819738700165857304) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038938879508502) (lf 8265096210403906191418) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314385) (lf 8707691943194918322190) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 141304224768245) (lf 6494019617145101828134) (lf 1335435)) (node (lf 15906349229) (lf 954870333587488792) (lf 15906349229) (lf 15906349229)) (node (lf 8657575985) (lf 7822239236948668891180) (lf 8657575985) (lf 8657575985)) (node (lf 1990885) (lf 131949449314380) (lf 1990885) (lf 1990885))) (node (node (lf 9961593105863866925062) (lf 3178761) (lf 8707691961886615994416) (lf 9961593105863866925062)) (node (lf 11879702701) (lf 900827140340645946) (lf 11879702701) (lf 11879702701)) (node (lf 99135164195684672269221896) (lf 8264961095818015064110) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 950373881993625642) (lf 15638257865) (lf 15638257865))) (node (node (lf 84628054252196339615170568) (lf 3277119) (lf 8560226102284798001212) (lf 84628054252196339615170568)) (node (lf 105015642841255) (lf 116559172321364) (lf 105015642841255) (lf 105015642841255)) (node (lf 62128917192783) (lf 8855301946572114755638) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407143362735) (lf 8707664918298619166728) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12416508041) (lf 3178861) (lf 12416508041) (lf 12416508041)) (node (lf 1423205656064114732) (lf 9297996766251510611992) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 5973385241) (lf 9298059838636526469184) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 6936714443421567451156) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1351813) (lf 115457138711704186634747998) (lf 9445615762534310641702) (lf 1351813)) (node (lf 34637770743823) (lf 878304193461829676) (lf 34637770743823) (lf 34637770743823)) (node (lf 1153027620231119024) (lf 864785691555921964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 1135020364117508174) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436219401) (lf 3424537) (lf 8560226095687728234544) (lf 5436219401)) (node (lf 92487031319406406267060242) (lf 927847087293972544) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 128107132035209) (lf 864786791067549742) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1062952873400983612) (lf 16040943819) (lf 16040943819))) (node (node (lf 1228942) (lf 3424585) (lf 9445777905315035807806) (lf 1228942)) (node (lf 1405158271937331224) (lf 10939777144) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 132506252353737) (lf 8265069186607118663734) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 7674728314962298044424) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1044936279761125512) (lf 3195253) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 139101174472877) (lf 900803496411463704) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007709) (lf 8855392024062220468288) (lf 1007709) (lf 1007709)) (node (lf 16980549845) (lf 8560136008302017871892) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10134610055) (lf 70926889590897) (lf 8707691958588081111082) (lf 10134610055)) (node (lf 131403519221927) (lf 878307492130979886) (lf 131403519221927) (lf 131403519221927)) (node (lf 97926681115943859833552900) (lf 927836086473424940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 123153759010912) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268876947) (lf 3326247) (lf 9445588747533616136242) (lf 10268876947)) (node (lf 16443138213) (lf 927851487487967304) (lf 16443138213) (lf 16443138213)) (node (lf 59929625468997) (lf 1008901980485681198) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 9445372551661757775880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1400995) (lf 3424597) (lf 8781713156148537688168) (lf 1400995)) (node (lf 33539064487979) (lf 774702707247513624) (lf 33539064487979) (lf 33539064487979)) (node (lf 64327135043605) (lf 100064014827574) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 6936642382528994508814) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6862972516324592599178) (lf 3441021) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216672815) (lf 8265096191712208519192) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 1008916274136842312) (lf 6241820749) (lf 6241820749)) (node (lf 70926621122617) (lf 7010555471708161441828) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 548883) (lf 1135045111048913082) (lf 7674728330355460833316) (lf 548883)) (node (lf 130304007577771) (lf 878301993096364056) (lf 130304007577771) (lf 130304007577771)) (node (lf 70922862583865) (lf 7600842279266732589100) (lf 70922862583865) (lf 70922862583865)) (node (lf 140752589652176) (lf 1080977167783411788) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1171595) (lf 3187075) (lf 9003056036550084984874) (lf 1171595)) (node (lf 1450033) (lf 927848737836482614) (lf 1450033) (lf 1450033)) (node (lf 13893165191) (lf 1008900882987483180) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 950362886474530852) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12282159251) (lf 3277107) (lf 9445831945212029468728) (lf 12282159251)) (node (lf 31339772796967) (lf 13087260748) (lf 31339772796967) (lf 31339772796967)) (node (lf 936862535504150670) (lf 1080959576537169966) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826438291535) (lf 7674611221371986198536) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11745419399) (lf 3195235) (lf 11745419399) (lf 11745419399)) (node (lf 855787295844221098) (lf 8855256894083166552088) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1777815) (lf 1008908579568877626) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014928) (lf 7674692289463813898254) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1089541) (lf 141304224719085) (lf 7674638259462424887334) (lf 1089541)) (node (lf 34637904994347) (lf 1080971123154092056) (lf 34637904994347) (lf 34637904994347)) (node (lf 141300197744829) (lf 9297978762848117375020) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990887) (lf 8456699980) (lf 1990887) (lf 1990887))) (node (node (lf 11745222791) (lf 3293455) (lf 7231970450385677025328) (lf 11745222791)) (node (lf 16174686383) (lf 1008913531397734458) (lf 16174686383) (lf 16174686383)) (node (lf 128106595147973) (lf 819750798149206062) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 1098994318964588586) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 972861642219094152) (lf 3440961) (lf 9445669817824467091516) (lf 972861642219094152)) (node (lf 135801968418983) (lf 123156242038880) (lf 135801968418983) (lf 135801968418983)) (node (lf 62127843418185) (lf 7822320307239519846454) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913600174) (lf 8707691939896383438856) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11879620745) (lf 3342701) (lf 11879620745) (lf 11879620745)) (node (lf 12953559227) (lf 7600923333064909127704) (lf 12953559227) (lf 12953559227)) (node (lf 8120901705) (lf 1008911876090331200) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 6789167512429386874900) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 115457101795695841518534718) (lf 6789194546121779052586) (lf 13221798021)) (node (lf 61027123585063) (lf 927836092177694764) (lf 61027123585063) (lf 61027123585063)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1008922872817385556) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3293473) (lf 8707908134668730171440) (lf 1543675923)) (node (lf 16308986035) (lf 1008911880586788928) (lf 16308986035) (lf 16308986035)) (node (lf 8560262138234951729288) (lf 8855301942174068244526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1153037515701092412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12751913102) (lf 3375437) (lf 9445669822222513602628) (lf 12751913102)) (node (lf 12953526455) (lf 6420241640352802766872) (lf 12953526455) (lf 12953526455)) (node (lf 1080987069898670280) (lf 8265096208204882935862) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 9445615746041636225032) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 32438747504683) (lf 3375481) (lf 32438747504683) (lf 32438747504683)) (node (lf 2072765) (lf 954846689524023320) (lf 2072765) (lf 2072765)) (node (lf 104576584825608356753915930) (lf 8855446067257749012544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147507) (lf 9445615752638705991700) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 7305658333200028598407) (lf 70926889525313) (lf 7231970447087142141994) (lf 7305658333200028598407)) (node (lf 105015105904807) (lf 954870335063883822) (lf 105015105904807) (lf 105015105904807)) (node (lf 1026937276696404162) (lf 94566053675052) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1135039055949430896) (lf 1892455) (lf 1892455))) (node (node (lf 1253525) (lf 3260715) (lf 8560136028093227171896) (lf 1253525)) (node (lf 16443220153) (lf 1080973874818842696) (lf 16443220153) (lf 16443220153)) (node (lf 12249124504285802504266) (lf 95665967956014) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091565) (lf 8707529810309797806088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1315106069726666786) (lf 3359063) (lf 9445831971600308535400) (lf 1315106069726666786)) (node (lf 34638576115755) (lf 7379481339386699038744) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974708232082422267924) (lf 7600923351756606799930) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363561) (lf 9445471634152094990350) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8633913991695749628042) (lf 3359103) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115691405487) (lf 954846692342661144) (lf 106115691405487) (lf 106115691405487)) (node (lf 16980386013) (lf 7822347338732888768584) (lf 16980386013) (lf 16980386013)) (node (lf 113643749955258445950943320) (lf 9445525689442251440164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 1204357) (lf 70926889558077) (lf 9445669804630327558180) (lf 1204357)) (node (lf 15906218155) (lf 878307490654584856) (lf 15906218155) (lf 15906218155)) (node (lf 4362575929) (lf 783720901215895596) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 1080980466318344268) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3252619) (lf 9445795908718429044778) (lf 13624270987)) (node (lf 4362477615) (lf 1080963977066709046) (lf 4362477615) (lf 4362477615)) (node (lf 57729796874311) (lf 1135001672419835948) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 950352991003951142) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1253401) (lf 3178809) (lf 8781505966376422457404) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 113262784872526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 7084387493895012302902) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 6936768480020026228744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8486322024707295297670) (lf 3342691) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126004372998078634) (lf 7084387477402337886232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 102263038083130) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 9445579720543152078862) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2483200005) (lf 139104664527037) (lf 7010609516003201613862) (lf 2483200005)) (node (lf 26941189316623) (lf 1135014318682636312) (lf 26941189316623) (lf 26941189316623)) (node (lf 106115557171377) (lf 7600896322462261133356) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 954876378753957966) (lf 1925315) (lf 1925315))) (node (node (lf 122889) (lf 3178773) (lf 8781496952580097933360) (lf 122889)) (node (lf 132504104607917) (lf 107214866989114) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311039013061) (lf 7600896323561772761134) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 1062965522348212272) (lf 7449960491) (lf 7449960491))) (node (node (lf 972878684850651272) (lf 3195205) (lf 9445777904215524180028) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 123156242088032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7583965261) (lf 900819989488533558) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 8560136001704948105224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15637717129) (lf 3342703) (lf 15637717129) (lf 15637717129)) (node (lf 16980091067) (lf 864774699392434200) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 105561572606016) (lf 14564368585) (lf 14564368585)) (node (lf 66528306045013) (lf 6936768486617095995412) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2617368583) (lf 70927023841377) (lf 8707655929791062081578) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 1008913530458210348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663171) (lf 900814488574951468) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 9298239993616737894484) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013723795) (lf 3260709) (lf 9003074054247129382960) (lf 12013723795)) (node (lf 12685090995) (lf 105564055994432) (lf 12685090995) (lf 12685090995)) (node (lf 5167996939) (lf 900815588086579246) (lf 5167996939) (lf 5167996939)) (node (lf 62129722662989) (lf 1153037517043269712) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 794689) (lf 3359055) (lf 8707908152260916215888) (lf 794689)) (node (lf 12416639129) (lf 7379472332187444281368) (lf 12416639129) (lf 12416639129)) (node (lf 942163) (lf 8855446061760190873654) (lf 942163) (lf 942163)) (node (lf 70926084153425) (lf 9002947931467330224136) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 90068884532266470469812234) (lf 3473785) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356244527) (lf 1134990677303197720) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728715) (lf 1080969471739166784) (lf 1728715) (lf 1728715)) (node (lf 8523800631) (lf 6936741473815424745508) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4899151881) (lf 70926620958785) (lf 8781496949281563050026) (lf 4899151881)) (node (lf 131404458746027) (lf 1080971124630487086) (lf 131404458746027) (lf 131404458746027)) (node (lf 1026937276495052932) (lf 8855364991469339918380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 950362884595482632) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220741) (lf 3391789) (lf 9445579743632896262200) (lf 1220741)) (node (lf 12684927125) (lf 109964250038344) (lf 12684927125) (lf 12684927125)) (node (lf 61028197523471) (lf 9298086850338686091310) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152620) (lf 7231862342004387381256) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1417381) (lf 3359067) (lf 1417381) (lf 1417381)) (node (lf 94902964506261946789871642) (lf 8264925054926368129048) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8117540287063797563540) (lf 864793391090106426) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363505) (lf 6936741461720796839950) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 59926672416811) (lf 3473791) (lf 59926672416811) (lf 59926672416811)) (node (lf 12953575599) (lf 1008889887871205400) (lf 12953575599) (lf 12953575599)) (node (lf 2072797) (lf 8265096218100487585864) (lf 2072797) (lf 2072797)) (node (lf 113643749955258445145505848) (lf 9002839860469435924516) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))))) (node (node (node (node (node (lf 90117) (lf 8389615675) (lf 8560136017098110894116) (lf 90117)) (node (lf 59926672416805) (lf 774702701744513048) (lf 59926672416805) (lf 59926672416805)) (node (lf 864796144299327662) (lf 83571340410904) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8657838161) (lf 1008916276150272072) (lf 8657838161) (lf 8657838161))) (node (node (lf 110511187370117) (lf 141303419248833) (lf 7674728333653995716650) (lf 110511187370117)) (node (lf 131404458745999) (lf 1135002771931029550) (lf 131404458745999) (lf 131404458745999)) (node (lf 6912860231) (lf 8855392013067104190508) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 950352989393338382) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691192343) (lf 3178801) (lf 9445669815625443835960) (lf 3691192343)) (node (lf 1098981675520901284) (lf 123158389325900) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 100949364644899552838074382) (lf 954858786970566702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856929871) (lf 6936723444023752441864) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 56628540203047) (lf 3408225) (lf 56628540203047) (lf 56628540203047)) (node (lf 105016045559979) (lf 6863008534118911098904) (lf 105016045559979) (lf 105016045559979)) (node (lf 974937) (lf 954865381221695546) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 9445525677347623534606) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1335431) (lf 114852675792889672658288700) (lf 9003074047650059616292) (lf 1335431)) (node (lf 15906250925) (lf 927831143637172248) (lf 15906250925) (lf 15906250925)) (node (lf 4362543153) (lf 7379517379178834346028) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 123153356161100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3482023) (lf 6936804530807277813808) (lf 1171471)) (node (lf 7583703085) (lf 107214598553654) (lf 7583703085) (lf 7583703085)) (node (lf 57729796874249) (lf 7379517380278345973806) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860028488) (lf 950362886877184042) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 31337759285257) (lf 3244349) (lf 8781532987974186729532) (lf 31337759285257)) (node (lf 105015777091751) (lf 1080980471888609364) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750412361) (lf 864791189114060854) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 9445525674049088651272) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416589991) (lf 3309929) (lf 12416589991) (lf 12416589991)) (node (lf 68723839311917) (lf 8264979098121896673304) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510288981) (lf 8265042170506912530496) (lf 6510288981) (lf 6510288981)) (node (lf 111830139851395719213236274) (lf 9445831922122285285390) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074084997) (lf 9335178535360133824700) (lf 8781496947082539794470) (lf 11074084997)) (node (lf 34637770743847) (lf 819749701120606252) (lf 34637770743847) (lf 34637770743847)) (node (lf 9445602264933595545776) (lf 9297996777246626889772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8929278100447367282850) (lf 1008919574685155406) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5436219407) (lf 3277079) (lf 7674728336952530599984) (lf 5436219407)) (node (lf 11289920815357227327522) (lf 105558217064483) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 128106595131529) (lf 9297996778346138517550) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1044951124644003900) (lf 15906726091) (lf 15906726091))) (node (node (lf 1810621) (lf 3342663) (lf 9445804925813288452156) (lf 1810621)) (node (lf 66524816023607) (lf 131954482593904) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085573321) (lf 1135007169977614390) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 7674701293364533772296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 828759099600830600) (lf 3506545) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1581245) (lf 7822320290746845429784) (lf 1581245) (lf 1581245)) (node (lf 1008925627771322520) (lf 9298086860234290741312) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16443662549) (lf 7010609506107596963860) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134560903) (lf 70927023743073) (lf 9445534699940041080874) (lf 10134560903)) (node (lf 131403519221931) (lf 1135001675037114412) (lf 131403519221931) (lf 131403519221931)) (node (lf 46734412128261) (lf 900814491527741484) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 9298240000213807661152) (lf 16443613413) (lf 16443613413))) (node (node (lf 1243039678052057092) (lf 3227943) (lf 8707709977384637136946) (lf 1243039678052057092)) (node (lf 12685041813) (lf 105564056043584) (lf 12685041813) (lf 12685041813)) (node (lf 1053955576127045770) (lf 9298059828740921819182) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016824881924623630630956) (lf 6936615357632695353352) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 417827) (lf 3539279) (lf 9445795929609149972560) (lf 417827)) (node (lf 1531963) (lf 8855211858086892765208) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 9298239977124063477814) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 9445795890026731372552) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 129205167038635) (lf 3375485) (lf 129205167038635) (lf 129205167038635)) (node (lf 34638576148527) (lf 927825094175735832) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 1135012667670364224) (lf 6510321749) (lf 6510321749)) (node (lf 70926621139049) (lf 9002776810074652622884) (lf 70926621139049) (lf 70926621139049))))) (node (node (node (node (lf 155655) (lf 16980598971) (lf 9445579732637779984420) (lf 155655)) (node (lf 11068532865973856059428) (lf 783715955561054232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4362592317) (lf 7084333445201925619756) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214430691536) (lf 1135017065716875336) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1138699) (lf 1157563658807279808) (lf 8707800044979138199594) (lf 1138699)) (node (lf 8781505959783715651726) (lf 878304194132918326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15503794375) (lf 8855446056262632734764) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1153037513016737812) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893319) (lf 3162419) (lf 9003074058645175894072) (lf 10268893319)) (node (lf 1098981675520786580) (lf 138549404860492) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 114912858267791) (lf 1008901982499110958) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 6789167505832317108232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10847144912192639614982) (lf 3514795) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 138001528610995) (lf 7600878297068635340824) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777875) (lf 8855446063959214129210) (lf 1777875) (lf 1777875)) (node (lf 141303419314353) (lf 8781478919489890746382) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597579) (lf 141304224768237) (lf 6936741474914936373286) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1008895936929988632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 96718788228421268288241712) (lf 8264961094718503436332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 1135039055815114828) (lf 1876163) (lf 1876163))) (node (node (lf 11745222795) (lf 3293449) (lf 8781478938181588418608) (lf 11745222795)) (node (lf 106114751783085) (lf 107214866579514) (lf 106114751783085) (lf 106114751783085)) (node (lf 99135754527527676485877768) (lf 8855256906177794457646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145189) (lf 1044951123436044330) (lf 16175145189) (lf 16175145189))) (node (node (lf 101715094446217) (lf 3350935) (lf 8707800054874742849596) (lf 101715094446217)) (node (lf 105015642841239) (lf 116561319805012) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510223439) (lf 864791192066850870) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796814) (lf 6936804508817045258248) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 15637880999) (lf 3195245) (lf 15637880999) (lf 15637880999)) (node (lf 1423205656265465900) (lf 837753102030815256) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6510288969) (lf 900825487046672448) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 8781388850795878055956) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1613957) (lf 115457138711704186634616894) (lf 9445669805729839185958) (lf 1613957)) (node (lf 61027123585067) (lf 900814494413422636) (lf 61027123585067) (lf 61027123585067)) (node (lf 1153027620096901296) (lf 7600923344060025405484) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 113258154360910) (lf 7047258181) (lf 7047258181))) (node (node (lf 663601) (lf 3490073) (lf 8707800048277673082928) (lf 663601)) (node (lf 12550856883) (lf 927848738507571264) (lf 12550856883) (lf 12550856883)) (node (lf 8560262142083443769540) (lf 7600923345159537033262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 1071972722408276028) (lf 16040943787) (lf 16040943787))) (node (node (lf 1556630) (lf 3457353) (lf 9445795919713545322558) (lf 1556630)) (node (lf 1405189058732695606) (lf 13087260792) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 123159329751240) (lf 8855364996966898057270) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856716849) (lf 8560172030501967134728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1044936280432230536) (lf 3277173) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16980123837) (lf 9298059816646293913624) (lf 16980123837) (lf 16980123837)) (node (lf 1007691) (lf 954868682172563520) (lf 1007691) (lf 1007691)) (node (lf 16443547861) (lf 8707709960891962720276) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 70926889590881) (lf 9002839863767970807850) (lf 11208351879)) (node (lf 105015240155279) (lf 900827139535339566) (lf 105015240155279) (lf 105015240155279)) (node (lf 125908377215173) (lf 954857684640301100) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1135030259856408672) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220755) (lf 3162411) (lf 7010609525898806263864) (lf 1220755)) (node (lf 16443138197) (lf 954873083104755784) (lf 16443138197) (lf 16443138197)) (node (lf 100344827939109294114947140) (lf 1080959575597350958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 6272559592575707807752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1466531) (lf 3473749) (lf 9003074085033454960744) (lf 1466531)) (node (lf 33539064487963) (lf 6715398552731947221016) (lf 33539064487963) (lf 33539064487963)) (node (lf 102762974726248130400632900) (lf 1135007170112225334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 6272631653468280750094) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8633913991695816810658) (lf 3473789) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 11732417495893935570990) (lf 8855392002071987912728) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 8389369941) (lf 1080973869248512072) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 7674638258362913259556) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 837759151089598488) (lf 11611234469) (lf 11611234469)) (node (lf 4362592305) (lf 7822203208151649861676) (lf 4362592305) (lf 4362592305)) (node (lf 140752589619408) (lf 113257751363660) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1400971) (lf 3195139) (lf 9445777894319919530026) (lf 1400971)) (node (lf 35737416622125) (lf 954870335600754742) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646665) (lf 1080958476622889004) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 950373881590972452) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1237127) (lf 3359031) (lf 7231979464182001549372) (lf 1237127)) (node (lf 34638441930791) (lf 954876383787122766) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071971074416656526) (lf 1135002771931463726) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69826438094895) (lf 8560054936911655288840) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15503581351) (lf 3228003) (lf 15503581351) (lf 15503581351)) (node (lf 1126004373065261234) (lf 819738703118647320) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1728711) (lf 1080966173204283450) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014896) (lf 8560136005003482988558) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1409359877) (lf 141304224653533) (lf 8707655927592038826022) (lf 1409359877)) (node (lf 26941189349391) (lf 89620399194136) (lf 26941189349391) (lf 26941189349391)) (node (lf 106115691389105) (lf 819749698637578284) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 138546921832524) (lf 1892547) (lf 1892547))) (node (node (lf 13892706439) (lf 3375377) (lf 7674692308155511570480) (lf 13892706439)) (node (lf 132504104607919) (lf 1080966176089964602) (lf 132504104607919) (lf 132504104607919)) (node (lf 110514274869385) (lf 7084387489496965791790) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1153037514493132842) (lf 1925227) (lf 1925227))) (node (node (lf 972878684850667668) (lf 3522881) (lf 8707908141265799938108) (lf 972878684850667668)) (node (lf 135802505322663) (lf 123158389522528) (lf 135802505322663) (lf 135802505322663)) (node (lf 5436448841) (lf 8265042165009354391606) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317645164718) (lf 7010609499510527197192) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 15637815461) (lf 3162479) (lf 15637815461) (lf 15637815461)) (node (lf 139101174472891) (lf 7822284261949826400280) (lf 139101174472891) (lf 139101174472891)) (node (lf 5973286937) (lf 1080969471202000960) (lf 5973286937) (lf 5973286937)) (node (lf 66528306159701) (lf 6936741465019331723284) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1105927) (lf 2105473) (lf 6936768498711723900970) (lf 1105927)) (node (lf 61026049777679) (lf 927848737165393964) (lf 61026049777679) (lf 61026049777679)) (node (lf 614467) (lf 864785694508711980) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 9298167936022699835476) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422724115) (lf 3178789) (lf 8781695110963702595632) (lf 3422724115)) (node (lf 16308920467) (lf 1008913531800387648) (lf 16308920467) (lf 16308920467)) (node (lf 8560262142083443769480) (lf 864786794020339758) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1153024867290570812) (lf 1941613) (lf 1941613))) (node (node (lf 532505) (lf 3391821) (lf 9003056050843736145988) (lf 532505)) (node (lf 1515703) (lf 6715389545532692463640) (lf 1515703) (lf 1515703)) (node (lf 131956429430984) (lf 8855392018564662329398) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084186193) (lf 8560226073697495678984) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 90067113590792198824411146) (lf 3408249) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16980091053) (lf 1008889885857775640) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 1008911877701107776) (lf 1810643) (lf 1810643)) (node (lf 8523817079) (lf 6936723459416915230756) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1122313) (lf 70926889394241) (lf 7674692304856976687146) (lf 1122313)) (node (lf 96218744414351) (lf 1008901984982138926) (lf 96218744414351) (lf 96218744414351)) (node (lf 954873085387358340) (lf 1135001672419475500) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 138546921832568) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295441557) (lf 3309867) (lf 8707709980683172020280) (lf 14295441557)) (node (lf 12416491669) (lf 109964249989192) (lf 12416491669) (lf 12416491669)) (node (lf 12249124504285802504260) (lf 7822347324439237607470) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104127590573) (lf 6272631650169745866760) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10773348923200854310916) (lf 3408215) (lf 9445804952201567518828) (lf 10773348923200854310916)) (node (lf 34638576050203) (lf 783709903146827800) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771141) (lf 7822284280641524072506) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 6936723447322287325198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (node (lf 12953575611) (lf 8855446045267516456984) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 8265069196502723313736) (lf 1843421) (lf 1843421)) (node (lf 113643749955258445950943288) (lf 6936804524210208047140) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 1335429) (lf 70926889492541) (lf 8707908128071660404772) (lf 1335429)) (node (lf 11879686309) (lf 900809545872900120) (lf 11879686309) (lf 11879686309)) (node (lf 70922862567481) (lf 9297942734051098345516) (lf 70922862567481) (lf 70922862567481)) (node (lf 876647) (lf 116556286296140) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3285391) (lf 9445804915917683802154) (lf 13624500363)) (node (lf 62126769446959) (lf 1080971125167358006) (lf 62126769446959) (lf 62126769446959)) (node (lf 57729259986953) (lf 94566456688684) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 950362886608748582) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 31337759301653) (lf 3211577) (lf 9445588753031174275132) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 1135020368882270286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535523156041) (lf 8264979114614571089974) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567638062) (lf 7231916385199915925512) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879637157) (lf 3178857) (lf 11879637157) (lf 11879637157)) (node (lf 1548349) (lf 7379535382582227583000) (lf 1548349) (lf 1548349)) (node (lf 1630359) (lf 1135009369135480890) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 7674728318260832927758) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630683653) (lf 9445872513900345131228) (lf 7231970444888118886438) (lf 4630683653)) (node (lf 61026184060967) (lf 89620399243288) (lf 61026184060967) (lf 61026184060967)) (node (lf 141300197728441) (lf 7822257251347178405932) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 954876379156611150) (lf 1925283) (lf 1925283))) (node (node (lf 3288457225) (lf 3195157) (lf 9002857881465015205936) (lf 3288457225)) (node (lf 16174817457) (lf 900825483422728227) (lf 16174817457) (lf 16174817457)) (node (lf 128107132035269) (lf 7822257252446690033710) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 1153037514895786032) (lf 7181262891) (lf 7181262891))) (node (node (lf 3959644179) (lf 3260741) (lf 8781713131959281877052) (lf 3959644179)) (node (lf 9076626847213796245654) (lf 123158389571680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192777) (lf 954863182198439990) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202605) (lf 8707709954294892953608) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12416589961) (lf 3375473) (lf 12416589961) (lf 12416589961)) (node (lf 12685107373) (lf 9298023787849274884120) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 7822347334334842257472) (lf 14564368537) (lf 14564368537)) (node (lf 13724936103172250681444) (lf 7674638249566820237332) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 4764852231) (lf 70927023841345) (lf 8781442906086034505770) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 1080958479508570156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1613893) (lf 7600959372857044434988) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1080980467258097748) (lf 15906709733) (lf 15906709733))) (node (node (lf 945853788350218387) (lf 3309861) (lf 9445795912016963928112) (lf 945853788350218387)) (node (lf 12416606373) (lf 107215269593152) (lf 12416606373) (lf 12416606373)) (node (lf 7181295691) (lf 7822320302841473335342) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930637) (lf 1153035862406848592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 158336117375000) (lf 3408207) (lf 8781695128555888640080) (lf 158336117375000)) (node (lf 1581241) (lf 774702703892070424) (lf 1581241) (lf 1581241)) (node (lf 1745107) (lf 1008906380142968886) (lf 1745107) (lf 1745107)) (node (lf 70926084153393) (lf 9445669789237164769288) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 90068884532267569981440010) (lf 3506553) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69823350956091) (lf 83571340050456) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 9298239982621621616704) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 7010528450110397169700) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9740205143286557491204) (lf 70926084087873) (lf 9002857878166480322602) (lf 9740205143286557491204)) (node (lf 131403384971407) (lf 95668451344430) (lf 131403384971407) (lf 131403384971407)) (node (lf 1630279) (lf 927836089292013612) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 936823494854443016) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295408773) (lf 3457325) (lf 8707718987882426777656) (lf 14295408773)) (node (lf 16443220133) (lf 113262784528460) (lf 16443220133) (lf 16443220133)) (node (lf 100949364644900102929465414) (lf 8265096203806836424750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399415980) (lf 7674584199774221926408) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1876133) (lf 3391835) (lf 1876133) (lf 1876133)) (node (lf 94905178124558541550665770) (lf 8855220865286147522584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834406036) (lf 9298023806540972556346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 8707628892800135020558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33538124898341) (lf 3506559) (lf 33538124898341) (lf 33538124898341)) (node (lf 105015911309487) (lf 1080947481506611224) (lf 105015911309487) (lf 105015911309487)) (node (lf 794719) (lf 954873080621727816) (lf 794719) (lf 794719)) (node (lf 113643749955257345633878072) (lf 9445561718239270469668) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))))) (node (node (node (node (node (lf 155653) (lf 8523833403) (lf 8707709969688055742500) (lf 155653)) (node (lf 59927477755949) (lf 774708756306296856) (lf 59927477755949) (lf 59927477755949)) (node (lf 1581121) (lf 1134990677437808664) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537232) (lf 1080973869785677896) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13490004101) (lf 141304157569248) (lf 8707746001783609655338) (lf 13490004101)) (node (lf 7010555477762724118670) (lf 1135014320159031342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302181895) (lf 954857687056285740) (lf 5302181895) (lf 5302181895)) (node (lf 16040911047) (lf 950362884998135822) (lf 16040911047) (lf 16040911047))) (node (node (lf 10256632912558071889926) (lf 3211569) (lf 8707908139066776682552) (lf 10256632912558071889926)) (node (lf 1098981675520901268) (lf 131954482479180) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 131405666967755) (lf 8855446057362144362542) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856929839) (lf 7674593206973476683784) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10846928735012479320070) (lf 3440993) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 103916399648939) (lf 7084369463003828371480) (lf 103916399648939) (lf 103916399648939)) (node (lf 974919) (lf 102263037722682) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 8781451897892126474254) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1597575) (lf 114852675792889672121417788) (lf 9445795905419894161444) (lf 1597575)) (node (lf 12684992677) (lf 927848735823216664) (lf 12684992677) (lf 12684992677)) (node (lf 70922862534705) (lf 819749695282135084) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 1135030259721961548) (lf 1892581) (lf 1892581))) (node (node (lf 5301723143) (lf 3514795) (lf 7010591507102250238000) (lf 5301723143)) (node (lf 7583834161) (lf 864793393975787578) (lf 7583834161) (lf 7583834161)) (node (lf 57730333745161) (lf 819750794793762862) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 950363986388828202) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3825410057) (lf 3277117) (lf 9002893916859104002108) (lf 3825410057)) (node (lf 105015777091735) (lf 116559172272212) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434569) (lf 7600923349557583544374) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058031) (lf 6936777487219280986120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879637129) (lf 3342697) (lf 11879637129) (lf 11879637129)) (node (lf 1423172670715281452) (lf 8855274908481676066840) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 5973385289) (lf 8855337980866691924032) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 6272631656766815633428) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 9445872510601273245884) (lf 9002857875967457067046) (lf 13221568645)) (node (lf 25841409253391) (lf 878301994438541356) (lf 25841409253391) (lf 25841409253391)) (node (lf 1153027620231151800) (lf 837764097147093036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 1080977168320561230) (lf 1876069) (lf 1876069))) (node (node (lf 401417) (lf 3375385) (lf 8560172052492199690288) (lf 401417)) (node (lf 11289920813158002606098) (lf 105564055633984) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 128107668971721) (lf 837765196658720814) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1062952873400885308) (lf 15906726059) (lf 15906726059))) (node (node (lf 14765490324) (lf 3375433) (lf 9445831947411052724284) (lf 14765490324)) (node (lf 66524279136281) (lf 138549404860536) (lf 66524279136281) (lf 66524279136281)) (node (lf 132505178595529) (lf 100064014467126) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 8560145008904202862600) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1044936280432230564) (lf 3359091) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16980123837) (lf 8265042148516679974936) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 927847084810944576) (lf 778333) (lf 778333)) (node (lf 139104664461525) (lf 7231970434992514236436) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208302727) (lf 70927023743041) (lf 6936804527508742930474) (lf 11208302727)) (node (lf 105015240155303) (lf 1135014320024813612) (lf 105015240155303) (lf 105015240155303)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1080987064327864416) (lf 15906676933) (lf 15906676933))) (node (node (lf 1243039678253408260) (lf 3260711) (lf 9445579740334361378866) (lf 1243039678253408260)) (node (lf 16443220147) (lf 105561572532288) (lf 16443220147) (lf 16443220147)) (node (lf 59928551710789) (lf 900815591442022446) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 7231763262812585050120) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1351843) (lf 3375445) (lf 9445804936808404729936) (lf 1351843)) (node (lf 34638710399027) (lf 774702706844860440) (lf 34638710399027) (lf 34638710399027)) (node (lf 48933972254741) (lf 1080963974583681078) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225898279995991730552880) (lf 9445804897225986129928) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102816082649227) (lf 3391869) (lf 102816082649227) (lf 102816082649227)) (node (lf 69823216705591) (lf 9298086838244058185752) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 927851479636213832) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295481) (lf 9445498667844487168036) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 155659) (lf 16846315707) (lf 8707718976887310499876) (lf 155659)) (node (lf 103915728511147) (lf 878297595049787416) (lf 103915728511147) (lf 103915728511147)) (node (lf 35738356228145) (lf 7379481350381815316524) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709823844560) (lf 954876376337989708) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 2885804043) (lf 141303352131776) (lf 9445669807928862441514) (lf 2885804043)) (node (lf 8781505959783715618958) (lf 864791194952532022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13490512007) (lf 1008900882584829996) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 950352990869733412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282175639) (lf 3195187) (lf 9445795916415010439224) (lf 12282175639)) (node (lf 1499191) (lf 138551552344140) (lf 1499191) (lf 1499191)) (node (lf 131405666967695) (lf 1080959576134516782) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 6936741458422261956616) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 88859811120685952352403462) (lf 3539297) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138001528610987) (lf 7822239225953552613400) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 1008908579166224442) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 7010609502809062080526) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597587) (lf 141304224768189) (lf 8707628905994274553894) (lf 1597587)) (node (lf 1433647) (lf 1008913529116033048) (lf 1433647) (lf 1433647)) (node (lf 106115691421881) (lf 8855256905078282829868) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876131) (lf 131949851967564) (lf 1876131) (lf 1876131))) (node (node (lf 13892706443) (lf 3326217) (lf 9445561724836340236336) (lf 13892706443)) (node (lf 132503030849709) (lf 927848738104918074) (lf 132503030849709) (lf 132503030849709)) (node (lf 99135754527527676485861384) (lf 819750797746552878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241481) (lf 1062965521945559082) (lf 15638241481) (lf 15638241481))) (node (node (lf 119309428007049) (lf 3375425) (lf 8781587031169715273788) (lf 119309428007049)) (node (lf 135802505322675) (lf 1080987066810892384) (lf 135802505322675) (lf 135802505322675)) (node (lf 7583965263) (lf 9298023804341949300790) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796782) (lf 7231952413996934955016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15637733513) (lf 3244397) (lf 15637733513) (lf 15637733513)) (node (lf 12953559227) (lf 7379562404179991855128) (lf 12953559227) (lf 12953559227)) (node (lf 8120967257) (lf 927847081589702720) (lf 8120967257) (lf 8120967257)) (node (lf 16846315699) (lf 6936723450620822208532) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074183301) (lf 115457138711704186097745982) (lf 9445777892120896274470) (lf 11074183301)) (node (lf 61026049810447) (lf 900827139401121836) (lf 61026049810447) (lf 61026049810447)) (node (lf 1597507) (lf 7822284272944942678060) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1135020364251758670) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023082331226120) (lf 3522841) (lf 8781587024572645507120) (lf 1225023082331226120)) (node (lf 12282388627) (lf 954868685058244672) (lf 12282388627) (lf 12282388627)) (node (lf 7969930299079227113608) (lf 7822284274044454305838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 1098994320172548156) (lf 16846250155) (lf 16846250155))) (node (node (lf 1556622) (lf 3490121) (lf 9445804926912800079934) (lf 1556622)) (node (lf 1405189058262908952) (lf 138549404876924) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 131955422773448) (lf 9298086854736732602422) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926084186217) (lf 8781532959386884407304) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1044936280432214152) (lf 3309941) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1548461) (lf 900803496814116888) (lf 1548461) (lf 1548461)) (node (lf 614427) (lf 9298113881832055013440) (lf 614427) (lf 614427)) (node (lf 1135041812513980628) (lf 8781496937186935144468) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355835527) (lf 70926889590849) (lf 9445561721537805353002) (lf 13355835527)) (node (lf 131404458762415) (lf 107214061273134) (lf 131404458762415) (lf 131404458762415)) (node (lf 117111478853765) (lf 1008900880974053420) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1135039055815180400) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295408787) (lf 3195179) (lf 7231970454783723536440) (lf 14295408787)) (node (lf 12685090981) (lf 954873085252239432) (lf 12685090981) (lf 12685090981)) (node (lf 12249052440094493458500) (lf 95665565302830) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104396091621) (lf 6936642379230459625480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1351717) (lf 3490133) (lf 9445795942803289505896) (lf 1351717)) (node (lf 33539064422427) (lf 6862972505321892069400) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762089264516544363790356) (lf 7379562422871689527354) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 6936714440123032567822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8633859947400709554314) (lf 3506557) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11732696719620923899950) (lf 954846691940007960) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 8389369933) (lf 109959216463944) (lf 8389369933) (lf 8389369933)) (node (lf 70926621024313) (lf 8560081973902582349860) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 1106053) (lf 68727732084845) (lf 8560226089090658467876) (lf 1106053)) (node (lf 130303739125925) (lf 878304192119652376) (lf 130303739125925) (lf 130303739125925)) (node (lf 70922862583857) (lf 8264925065921484406828) (lf 70922862583857) (lf 70922862583857)) (node (lf 843877) (lf 113258154016844) (lf 843877) (lf 843877))) (node (node (lf 1663115) (lf 3219847) (lf 8781713122063677227050) (lf 1663115)) (node (lf 3288719405) (lf 1008906383028650038) (lf 3288719405) (lf 3288719405)) (node (lf 57729259987013) (lf 9298239971626505338924) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 1062965521542905892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1499287) (lf 3408183) (lf 8560145037491505184828) (lf 1499287)) (node (lf 31339772698647) (lf 1008919579315667022) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071971074416623758) (lf 95665968316462) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 110621361578709332567834702) (lf 8707628889501600137224) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15503646887) (lf 3260771) (lf 15503646887) (lf 15503646887)) (node (lf 1126004373065261226) (lf 9297978751853001097240) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2023635) (lf 1080966173606936634) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 8707709957593427836942) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483101701) (lf 141304224653501) (lf 6936777503711955402790) (lf 2483101701)) (node (lf 61026184060971) (lf 107212585238552) (lf 61026184060971) (lf 61026184060971)) (node (lf 141300197744825) (lf 7084387488397454164012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 8265096221399022469198) (lf 1892515) (lf 1892515))) (node (node (lf 13892968591) (lf 3457297) (lf 8560136023695180660784) (lf 13892968591)) (node (lf 12953460909) (lf 1080971125435793466) (lf 12953460909) (lf 12953460909)) (node (lf 128107132035271) (lf 7379535394676855488558) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 950362887279837232) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 8781695117560772362300) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 1135030262339436640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192781) (lf 8855337975369133785142) (lf 62128917192781) (lf 62128917192781)) (node (lf 1076488969238724782) (lf 7231970428395444469768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416491657) (lf 3244399) (lf 12416491657) (lf 12416491657)) (node (lf 12685107373) (lf 8265006119719660945432) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 105561169952832) (lf 8120901657) (lf 8120901657)) (node (lf 68727329415253) (lf 8781415872393642328084) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1006706695) (lf 70927023841401) (lf 7674638261661448142890) (lf 1006706695)) (node (lf 61027123585039) (lf 954857689941966892) (lf 61027123585039) (lf 61027123585039)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1008922873220038740) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3195173) (lf 9445777897618454413360) (lf 10134659219)) (node (lf 133603213631667) (lf 1080969474624847936) (lf 133603213631667) (lf 133603213631667)) (node (lf 8560262142083443753096) (lf 9298023799943902789678) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930667) (lf 1153037516237963332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 794649) (lf 3457357) (lf 9445795923012080205892) (lf 794649)) (node (lf 12416639129) (lf 6862963498122637312024) (lf 12416639129) (lf 12416639129)) (node (lf 1728595) (lf 9298113876334496874550) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 8707800026287440527368) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 90068884532267570048622626) (lf 3424633) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1564735) (lf 1080947480969445400) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 9298167925027583557696) (lf 1810635) (lf 1810635)) (node (lf 8121147495) (lf 6494019616045590200356) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4899020807) (lf 70926621089889) (lf 8560136020396645777450) (lf 4899020807)) (node (lf 131403384971431) (lf 1008913530592428078) (lf 131403384971431) (lf 131403384971431)) (node (lf 1026930679425286276) (lf 94566456328236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 116009886015530) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268876933) (lf 3326251) (lf 8781496956978144444472) (lf 10268876933)) (node (lf 16443187365) (lf 1135017068199903304) (lf 16443187365) (lf 16443187365)) (node (lf 1695823) (lf 8265069182209072152622) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 6493992579054663139336) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1315106069256880132) (lf 3424599) (lf 9445831973799331790956) (lf 1315106069256880132)) (node (lf 67624193450027) (lf 7600842268271616311320) (lf 67624193450027) (lf 67624193450027)) (node (lf 134704470204565) (lf 8265006138411358617658) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 8781397854696597929998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26941055131685) (lf 3408255) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691372719) (lf 1008889887468552216) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980353237) (lf 8855365006862502707272) (lf 16980353237) (lf 16980353237)) (node (lf 113643749955258445950812216) (lf 8560118002699601379364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 1597573) (lf 68727329366077) (lf 9003056033251550101540) (lf 1597573)) (node (lf 130304007577765) (lf 900827138058944536) (lf 130304007577765) (lf 130304007577765)) (node (lf 4362575921) (lf 783720901618548780) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 1135023662652096588) (lf 942183) (lf 942183))) (node (node (lf 1417355) (lf 3293443) (lf 9445831937515448074282) (lf 1417355)) (node (lf 7583703087) (lf 100066497855542) (lf 7583703087) (lf 7583703087)) (node (lf 57729796874309) (lf 1135001672554086444) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 950356289807319082) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3825410071) (lf 3277113) (lf 7674728343549600366652) (lf 3825410071)) (node (lf 105015777091763) (lf 113262784921678) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750412365) (lf 8855274924974350483510) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332299202606) (lf 7674638242969750470664) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416508069) (lf 3211625) (lf 12416508069) (lf 12416508069)) (node (lf 35738222026797) (lf 837753098675372056) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023575) (lf 900825483691229248) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 8560226076996030562318) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630814725) (lf 9445872513900345131196) (lf 7674692302657953431590) (lf 4630814725)) (node (lf 34637904994319) (lf 107212585287704) (lf 34637904994319) (lf 34637904994319)) (node (lf 141300197728433) (lf 8264979109117012951084) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 8855446074954330406990) (lf 1990851) (lf 1990851))) (node (node (lf 5435940873) (lf 3227925) (lf 9445579739234849751088) (lf 5435940873)) (node (lf 1080969475564880044) (lf 900825489529700416) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 114912455598217) (lf 8264979110216524578862) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261412394) (lf 1153037515432656952) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3959644171) (lf 3293509) (lf 9003074060844199149628) (lf 3959644171)) (node (lf 9076653869361651826838) (lf 131952335061104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223433) (lf 1008906378532192310) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 8781496930589865377800) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15637881009) (lf 3408241) (lf 15637881009) (lf 15637881009)) (node (lf 139100906021037) (lf 864774699795087384) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272265) (lf 8265069192104676802624) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798484) (lf 9445525680646158417940) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2617434119) (lf 70927023808625) (lf 9002803834970951778346) (lf 2617434119)) (node (lf 97318524510375) (lf 1080971124496269356) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734412161093) (lf 7822320301741961707564) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1135023662652391508) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3326245) (lf 9445804919216218685488) (lf 1220629)) (node (lf 12416606357) (lf 1135012670153392192) (lf 12416606357) (lf 12416606357)) (node (lf 99740291179273090748661770) (lf 8265042160611307880494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930605) (lf 1153049062116687976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 303139) (lf 3440975) (lf 9445777915210640457808) (lf 303139)) (node (lf 12953526425) (lf 7600833261072361553944) (lf 12953526425) (lf 12953526425)) (node (lf 1728707) (lf 9298167919530025418806) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 8707908112678497615880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356211759) (lf 7822347312344609701912) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056395) (lf 1080969472141819968) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 7674611236765148987428) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110511187370119) (lf 141304224686305) (lf 9445579735936314867754) (lf 110511187370119)) (node (lf 105015105872015) (lf 107214061633582) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302198343) (lf 9298086849239174463532) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 950373879711924232) (lf 16040927463) (lf 16040927463))) (node (node (lf 1745045) (lf 3506477) (lf 8707746009480191049784) (lf 1745045)) (node (lf 16443220117) (lf 116559171977292) (lf 16443220117) (lf 16443220117)) (node (lf 100948774286038799349235726) (lf 8855392014166615818286) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 8560027915313891016712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11611185285) (lf 3490139) (lf 11611185285) (lf 11611185285)) (node (lf 94905178124558541550600218) (lf 783709906099617816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002017000365523092) (lf 864793391492759610) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 6936768483318561112078) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 59926403964965) (lf 3539327) (lf 59926403964965) (lf 59926403964965)) (node (lf 12819325111) (lf 9298239960631389061144) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 8855446071655795523656) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 7010609514903689986084) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 548869) (lf 16980599027) (lf 8781496945983028166692) (lf 548869)) (node (lf 59927477723173) (lf 774702703288090648) (lf 59927477723173) (lf 59927477723173)) (node (lf 35738356260921) (lf 6715398563727063498796) (lf 35738356260921) (lf 35738356260921)) (node (lf 141302345474257) (lf 1135017065582624840) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490135177) (lf 141304157569216) (lf 9445615764733333897258) (lf 13490135177)) (node (lf 8781505959783715651750) (lf 95668451393582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 98531217785703672605851654) (lf 9298113870836938735660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1153037512614084622) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893331) (lf 3244337) (lf 9445777902016500924472) (lf 10268893331)) (node (lf 1098979476094877844) (lf 10939727948) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 114912858300559) (lf 1008901982096457774) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856897071) (lf 9445480638052814864392) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10847144912193109418018) (lf 3473761) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 138001394393267) (lf 7379517368183718068248) (lf 138001394393267) (lf 138001394393267)) (node (lf 581655) (lf 927843785873408058) (lf 581655) (lf 581655)) (node (lf 132507057660081) (lf 6936804512115580141582) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1204363) (lf 114852675792886373586534460) (lf 9445831934216913190948) (lf 1204363)) (node (lf 15906218149) (lf 954852741401444376) (lf 15906218149) (lf 15906218149)) (node (lf 8657575993) (lf 7600878308063751618604) (lf 8657575993) (lf 8657575993)) (node (lf 1925349) (lf 123153758814284) (lf 1925349) (lf 1925349))) (node (node (lf 5301985295) (lf 3547567) (lf 7674674293757002055728) (lf 5301985295)) (node (lf 11216124835161333678124) (lf 878307492936286266) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 99135754527527676485877828) (lf 7822239238048180518958) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145191) (lf 950367284923760682) (lf 16175145191) (lf 16175145191))) (node (node (lf 5973155865) (lf 3162431) (lf 9445615774628938547260) (lf 5973155865)) (node (lf 135802505339063) (lf 1135023667417153620) (lf 135802505339063) (lf 135802505339063)) (node (lf 5436465225) (lf 8265006136212335362102) (lf 5436465225) (lf 5436465225)) (node (lf 132507191861423) (lf 7674647250169005228040) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 15637815463) (lf 3457387) (lf 15637815463) (lf 15637815463)) (node (lf 11658900736126696767532) (lf 837753101628162072) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8120901717) (lf 900825486644019264) (lf 8120901717) (lf 8120901717)) (node (lf 16846332147) (lf 6493992585651732906004) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1220741) (lf 70927023726655) (lf 9445579733737291612198) (lf 1220741)) (node (lf 61026049810471) (lf 837764099630121004) (lf 61026049810471) (lf 61026049810471)) (node (lf 1153027620231151792) (lf 7379562415175108132908) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315726437) (lf 9298239990318203011150) (lf 7315726437) (lf 7315726437))) (node (node (lf 663561) (lf 3408153) (lf 9445615768031868780592) (lf 663561)) (node (lf 11289920815357025861650) (lf 107215269232704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311039013001) (lf 7379562416274619760686) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846282987) (lf 1062965523153518652) (lf 16846282987) (lf 16846282987))) (node (node (lf 12819030159) (lf 3408201) (lf 9445669818923978719294) (lf 12819030159)) (node (lf 66524816023577) (lf 138551552344184) (lf 66524816023577) (lf 66524816023577)) (node (lf 132506252353743) (lf 7822347328837284118582) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084202577) (lf 8781505937789120135176) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1044931881714614408) (lf 3178869) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12953559213) (lf 8855337958876459368472) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 7674692292762348781588) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355786375) (lf 70927023611969) (lf 8560118005998136262698) (lf 13355786375)) (node (lf 97318524477583) (lf 864786796906020910) (lf 97318524477583) (lf 97318524477583)) (node (lf 97926681115941660810297348) (lf 900814491930394668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1135030259722158176) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268876947) (lf 3309863) (lf 8707718984583891894322) (lf 10268876947)) (node (lf 12013838485) (lf 107215269642304) (lf 12013838485) (lf 12013838485)) (node (lf 59928820162629) (lf 954858784151928878) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 7674485120582419595272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1368227) (lf 3391829) (lf 9445831958406169002064) (lf 1368227)) (node (lf 34638710399019) (lf 9297933715856727310360) (lf 34638710399019) (lf 34638710399019)) (node (lf 64327672045589) (lf 1135007169977974838) (lf 64327672045589) (lf 64327672045589)) (node (lf 111225898279994892218925104) (lf 9445831918823750402056) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 129205167055019) (lf 3416479) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216705583) (lf 927825094578389016) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402717) (lf 954873077803089992) (lf 8389402717) (lf 8389402717)) (node (lf 70926621122665) (lf 6936768495413189017636) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 548875) (lf 16846250171) (lf 9445588739837034741796) (lf 548875)) (node (lf 11879686315) (lf 819744752580083736) (lf 11879686315) (lf 11879686315)) (node (lf 4362592313) (lf 783720898263105580) (lf 4362592313) (lf 4362592313)) (node (lf 140752589652184) (lf 1008919572671742028) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 5033517067) (lf 1157563658807279808) (lf 8707908131370195288106) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 878307492667850806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15503843527) (lf 9298167914032467279916) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 950356289404665892) (lf 1908841) (lf 1908841))) (node (node (lf 1237139) (lf 3227955) (lf 9445804923614265196600) (lf 1237139)) (node (lf 34638441930803) (lf 10939777100) (lf 34638441930803) (lf 34638441930803)) (node (lf 1071971074416656582) (lf 9298239972726016966702) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 69826438324303) (lf 7231889363602151653384) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282355879) (lf 3162467) (lf 12282355879) (lf 12282355879)) (node (lf 138001260109995) (lf 8264961083723387158552) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 9298167921729048674362) (lf 2023641) (lf 2023641)) (node (lf 141303419117745) (lf 7231970431693979353102) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 7158066364012550996100) (lf 139105067245805) (lf 6936768496512700645414) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 1080953530968047640) (lf 26941189349415) (lf 26941189349415)) (node (lf 106115691421873) (lf 819749698234925100) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925351) (lf 138546787582028) (lf 1925351) (lf 1925351))) (node (node (lf 113811198697611) (lf 3162383) (lf 7010609521500759752752) (lf 113811198697611)) (node (lf 12953460911) (lf 1008908582051905594) (lf 12953460911) (lf 12953460911)) (node (lf 114912455614661) (lf 9297978763947629002798) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 1071972721200316458) (lf 16175145161) (lf 16175145161))) (node (node (lf 828746454143238280) (lf 3408193) (lf 9002947960054632546364) (lf 828746454143238280)) (node (lf 100617327796375) (lf 1080987068958376032) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750395977) (lf 864791192469504054) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855513644349823500462) (lf 7674674271766769500168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416589989) (lf 3309933) (lf 12416589989) (lf 12416589989)) (node (lf 106115557187757) (lf 864774696439644184) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288921) (lf 954868679756578880) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 6494019607249497178132) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 115457138711701987074490430) (lf 6567833617236861780010) (lf 13221666949)) (node (lf 34637770711055) (lf 107213927055404) (lf 34637770711055) (lf 34637770711055)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8855446078252865290324) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3244321) (lf 9445669811227397324848) (lf 1204243)) (node (lf 12550824083) (lf 954870336271843392) (lf 12550824083) (lf 12550824083)) (node (lf 8560226109437932765320) (lf 8265006131814288850990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1153024867290472508) (lf 15772246187) (lf 15772246187))) (node (node (lf 12751913102) (lf 3293515) (lf 8707800059272789360708) (lf 12751913102)) (node (lf 1405189058732695576) (lf 138551552360572) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 131956429430990) (lf 927841587252805686) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695761) (lf 9002893888271801679880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400875) (lf 3252619) (lf 1400875) (lf 1400875)) (node (lf 16980091053) (lf 927825091357147160) (lf 16980091053) (lf 16980091053)) (node (lf 1007643) (lf 954868682575216704) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 9445579723841686962196) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 70926889525345) (lf 7010609518202224869418) (lf 11208417415)) (node (lf 131403519221903) (lf 954858789453594670) (lf 131403519221903) (lf 131403519221903)) (node (lf 125907571875973) (lf 1080958476085723180) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 131949852033136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268876933) (lf 3244331) (lf 7674692312553558081592) (lf 10268876933)) (node (lf 12685090965) (lf 1008916280780783688) (lf 12685090965) (lf 12685090965)) (node (lf 12249124497688531386436) (lf 1135002771931103278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057823917) (lf 7674512142180183867400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1315075282931302404) (lf 3539285) (lf 9445804950002544263272) (lf 1315075282931302404)) (node (lf 67624059232299) (lf 7084333434206809341976) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762974726248130400632852) (lf 864793388137316410) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 8707601871202370748430) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8633913990596238000266) (lf 3539325) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691405495) (lf 9298113859841822457880) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 1135017065582264392) (lf 15101305045) (lf 15101305045)) (node (lf 66527500640313) (lf 8707655926492527198244) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1138821) (lf 70926889558125) (lf 8707800041680603316260) (lf 1138821)) (node (lf 12684992683) (lf 864780748853870616) (lf 12684992683) (lf 12684992683)) (node (lf 35738222010417) (lf 8855220876281263800364) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 1008922871206674508) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3227907) (lf 9003074050948594499626) (lf 11476787339)) (node (lf 62125695688749) (lf 1008913531129298998) (lf 62125695688749) (lf 62125695688749)) (node (lf 40136939708425) (lf 1080958477025542188) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1153037514090479652) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12282159239) (lf 3424567) (lf 8707718990081450033212) (lf 12282159239)) (node (lf 34638307680295) (lf 1080977173353726030) (lf 34638307680295) (lf 34638307680295)) (node (lf 1071970524325265550) (lf 1135002772065714222) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 110621361578709332567834670) (lf 9445498652451324379144) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 127005875364007) (lf 3309923) (lf 127005875364007) (lf 127005875364007)) (node (lf 1126003273486450858) (lf 819738703521300504) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1728663) (lf 1135009369001230394) (lf 1728663) (lf 1728663)) (node (lf 9445818464107209818288) (lf 8781496933888400261134) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4630585349) (lf 139104664527069) (lf 6936804525309719674918) (lf 4630585349)) (node (lf 34637904994343) (lf 1134996726496591896) (lf 34637904994343) (lf 34637904994343)) (node (lf 141300197744817) (lf 7379535393577343860780) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 8855392031758801862734) (lf 1990891) (lf 1990891))) (node (node (lf 927837190347636870) (lf 3522833) (lf 8707709976285125509168) (lf 927837190347636870)) (node (lf 16174686381) (lf 107214866939962) (lf 16174686381) (lf 16174686381)) (node (lf 114912455614601) (lf 837765193303277614) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 950373882396278832) (lf 7315742763) (lf 7315742763))) (node (node (lf 972878684850667656) (lf 3178821) (lf 9003056046445689634876) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 1135030264486920288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510223437) (lf 9298059833138968330294) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 7674692286165279014920) (lf 1974385) (lf 1974385))) (node (node (lf 15637880997) (lf 3285391) (lf 15637880997) (lf 15637880997)) (node (lf 1548475) (lf 8855301930079440338968) (lf 1548475) (lf 1548475)) (node (lf 15101272277) (lf 1135012667535753280) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867093) (lf 9445498659048394145812) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2617319431) (lf 70927023841393) (lf 8560081977201117233194) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 954870334929666092) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1630403) (lf 864785694911365164) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1080980466855444564) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3227941) (lf 8781713125362212110384) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 1080971125838446656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5302231115) (lf 864786794422992942) (lf 5302231115) (lf 5302231115)) (node (lf 62129722712141) (lf 1153035862406750288) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 6510092313) (lf 3490125) (lf 9445831951809099235396) (lf 6510092313)) (node (lf 106115288719513) (lf 7084324427007554584600) (lf 106115288719513) (lf 106115288719513)) (node (lf 696403) (lf 954863185017077814) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 8781587002582412951560) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 90068884478223274941366282) (lf 3449251) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356244535) (lf 83570937397272) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 1008911878103760960) (lf 2056413) (lf 2056413)) (node (lf 8121147447) (lf 6789167521225479897124) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4899020805) (lf 70926621089857) (lf 8707709972986590625834) (lf 4899020805)) (node (lf 105015105904783) (lf 1080959579020197934) (lf 105015105904783) (lf 105015105904783)) (node (lf 8412670170696942895236) (lf 7822347323339725979692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 950352988990685192) (lf 7047274567) (lf 7047274567))) (node (node (lf 14295441557) (lf 3375405) (lf 9002857885863061717048) (lf 14295441557)) (node (lf 16443187349) (lf 1135017070347386952) (lf 16443187349) (lf 16443187349)) (node (lf 61028331806735) (lf 927837188803641390) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 6936714436824497684488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10773348923200854310916) (lf 3473751) (lf 9445831974898843418734) (lf 10773348923200854310916)) (node (lf 32439015923739) (lf 7822203197156533583896) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003002018649834406084) (lf 8855301948771138011194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 6494019603950962294798) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 33538393350187) (lf 3441023) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953575607) (lf 9298167903037351002136) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 9298086864632337252424) (lf 1810645) (lf 1810645)) (node (lf 113643491687329514818043960) (lf 8707691955289546227748) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1138823) (lf 114852675792889672658419804) (lf 9445777891021384646692) (lf 1138823)) (node (lf 12685025453) (lf 89620398833688) (lf 12685025453) (lf 12685025453)) (node (lf 70922862567473) (lf 6863008545114027376684) (lf 70922862567473) (lf 70922862567473)) (node (lf 942187) (lf 116556688949324) (lf 942187) (lf 942187))) (node (node (lf 1417349) (lf 3318163) (lf 6936777509209513541680) (lf 1417349)) (node (lf 4362477613) (lf 107214598504502) (lf 4362477613) (lf 4362477613)) (node (lf 44535120437257) (lf 6863008546213539004462) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 950357389318963242) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1677893641) (lf 3359035) (lf 8560172059089269456956) (lf 1677893641)) (node (lf 101717107957927) (lf 1008922877850550356) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843434573) (lf 837769594302578742) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 8560081958509419560968) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11208532105) (lf 3228009) (lf 11208532105) (lf 11208532105)) (node (lf 68723839311931) (lf 7600896311467144855576) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108004269683425430) (lf 7600959383852160712768) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7852679219) (lf 8781587005880947834894) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1122437) (lf 9445872513900345000124) (lf 8560136018197622521894) (lf 1122437)) (node (lf 61027123601455) (lf 783720904101576748) (lf 61027123601455) (lf 61027123601455)) (node (lf 141300197695665) (lf 8855274919476792344620) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 1008919574282502222) (lf 1990819) (lf 1990819))) (node (node (lf 401423) (lf 3277077) (lf 8707718983484380266544) (lf 401423)) (node (lf 1466419) (lf 900825483422752832) (lf 1466419) (lf 1466419)) (node (lf 128107668906181) (lf 8855274920576303972398) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 950367286131720252) (lf 16040960235) (lf 16040960235))) (node (node (lf 1548437) (lf 3342661) (lf 9445795918614033694780) (lf 1548437)) (node (lf 1515577) (lf 131954482544752) (lf 1515577) (lf 1515577)) (node (lf 7583965257) (lf 1080963973643862070) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 9002857859474782650376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15637815433) (lf 3457393) (lf 15637815433) (lf 15637815433)) (node (lf 16980091067) (lf 900803493458673688) (lf 16980091067) (lf 16980091067)) (node (lf 15101272217) (lf 8855365002464456196160) (lf 15101272217) (lf 15101272217)) (node (lf 13724936103172250566740) (lf 6936804515414115024916) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 4765048839) (lf 70927023808609) (lf 9445525692740786323498) (lf 4765048839)) (node (lf 105015240155307) (lf 94568939716652) (lf 105015240155307) (lf 105015240155307)) (node (lf 46734143692805) (lf 8265042159511796252716) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 116556689244244) (lf 15638241477) (lf 15638241477))) (node (node (lf 1243006692703223812) (lf 3162407) (lf 9445831940813982957616) (lf 1243006692703223812)) (node (lf 16443187379) (lf 1135014321366990912) (lf 16443187379) (lf 16443187379)) (node (lf 15772278987) (lf 8855337970971087274030) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 1153051261139943532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 319523) (lf 3457359) (lf 8781713142954398154832) (lf 319523)) (node (lf 1515673) (lf 7822194189957278826520) (lf 1515673) (lf 1515673)) (node (lf 1990867) (lf 1008906380545622070) (lf 1990867) (lf 1990867)) (node (lf 70926083956785) (lf 9445777875628221857800) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 96218878664843) (lf 3187075) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823350956087) (lf 8265069170114444247064) (lf 69823350956087) (lf 69823350956087)) (node (lf 137453719142602) (lf 1135012667536113728) (lf 137453719142602) (lf 137453719142602)) (node (lf 135805928259766) (lf 8560054952304818077732) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13490004103) (lf 141304224686273) (lf 8707718980185845383210) (lf 13490004103)) (node (lf 131404458746023) (lf 1135002771930857507) (lf 131404458746023) (lf 131404458746023)) (node (lf 6912811079) (lf 927836089694666796) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 936823495659749384) (lf 16577798375) (lf 16577798375))) (node (node (lf 14295408773) (lf 3408175) (lf 9445615772429915291704) (lf 14295408773)) (node (lf 16443023509) (lf 116561319460940) (lf 16443023509) (lf 16443023509)) (node (lf 100949364644900102929465358) (lf 954858786567913518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399366828) (lf 8707601867903835865096) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 15369347237) (lf 3318163) (lf 15369347237) (lf 15369347237)) (node (lf 94905178124557991190806554) (lf 9297942723055982067736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778329) (lf 8265042167208377647162) (lf 778329) (lf 778329)) (node (lf 132507057856721) (lf 7674638246268285353998) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 59927477723179) (lf 107215269134371) (lf 59927477723179) (lf 59927477723179)) (node (lf 12819325103) (lf 1080947481909264408) (lf 12819325103) (lf 12819325103)) (node (lf 1040479) (lf 1008916275747618888) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 7231970443788607258660) (lf 8523849851) (lf 8523849851)))))))
set_option maxRecDepth 524288 in
private def p41554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e4438f5aa3bb1afc39651d59e223c748da823106523d0a8e4c8df13be240a460c3851181107e20f8f5aa38f2384787c9e111d90d360cd834c8f7f09740f5434d869a3d643df8f0ea377034c160489590721bda41bc243238e3c423dfc8371e860d347ac889506ca1efa44ad1bb112a3c4244dc89b1221471e1168251049e471a44acf05043606bc79788371e860c4c1a68f5902be47747778165012606cc1748f531e4e19e406982c1121a22544708187045a09440f686cb1ead46ee0d78f2f106e3d0c7828313069a3d640af91dd1dde090c1b381b305d23d4c793867901a6061c8f182c0906f0d347ac883705f63cdc7aa91bb1e2207fc35b8f0502be477477781af1e5e0ba479380d306220da4160890f113223bc8ea81d8a3770d347ac8f0523ba086c0d78f2f02ca097c02481b305d23d4c793831101263bbc79380d30cf2057c73e81ed03d218e436583631eae0b04486889511c2061c26a825300a63b9c017814701b520de1a68f59106e3c3e17d8f36938f461406f4837869a3d643358f0502be4774777821b035e3cbc0b28e7d106e271c78881b305d23d4c793867901a60c441b482c1121a22544708df51e1e3b9c202893a9e1f0d347ac821b05d23c9c1b48f0502be06bc797831123ba3bbc06982c1121a225447081b31ea619e478787ed1eb610dc49d91c8906f0e6c1a68f590cd6086c0d78f2f02ca39f43c087851ea63d6c8e287ed1e1e3c44362825f03d607b41c6809b0bbe20dc37e4f0f869a3d64782815f23ba3bbc0d78f2f05d23c9c069831106d20b041a5890b13be24624e3c6c504be1bdc0f68837105e46ea3dfc2e91e4d0d36782834d0f7e06cc7a947bf8436477c79381af1e5e0c4c7a182e11e6e057c33c87bf1026207440c8f551eb6199c21b87850dee1acc35f86c51eae3c44123893b1dce02346fa88e1112a23b40ed83a103ad24ee13582bc912310645ab47bf835e3cbc33c87eb0c92477477791e90d3e124c8f687bf138e224446f81af1e5e1fac32491dd1dde19e48f4869f092647b43df89cb113624ec34d831300a23c3c7a4405188aa014433684749e1f4774777849323da06bc79787eb0c923d0c3d88e7d089e116c01d846923ce1cdc10d8679190a05ec36f8f550df21afc3628f111e1e37d467f826b1dcd47b62b185691e9247ae22a80510cda11da8f4c1af1e5e1fac32491dd1dde267444a89c90f7e158c2b48f49126f1154028866d08f1230636281ee869b3c148ee8eef035e3cbc0d98f530c921fac33c88c10ac615a47a4845500a219b423b84930d3e268444d891d0699230678281b31ea619e40d78f2f0fd619248ee8eef11823d2422a80510cda24dc34f849308e924de0af899b133a224444a88df117613540008936918306cc7a98679035e3cbc3f5864902be4774777803b11821cdc34d899b133a224444a88df1176135449bc00b01c523068ee8eef0076116c22781b31ea619e410d81af1e5e1fac324815f1182224446f8187069a246c44a89391392119c49b87be869b0d3479749378436477c7938813126e3d5440e82e11e6d24de33386f70d7e1b1478748c1889e192449b899b138e11a434d87bf0db6204c37d8f54913f227c46051e78bee15f28f2c9df11d5477e0d78f2f0622057c3cf91dd1dde034c162890b112224640d98f530fd60d368c2834ca3bb086c0d78f2f23be3d54333819b03660be417382ff1e0a3d4c79b8f271eb2057c33c83110c921e7c8ee881310323d6c3c286f70d7e1b147ab8f11048e0da40c382c323c723848f0c9e11219477e17c82e705fe3cdc7938f59103a193c8eec79f02c606bc797819b03663c147a983110fd61eec4e3889111be242c26a800b0589476e2dc91d98bee15ea8ebc25f03d1475610d808b23a7012405051d1935a473e4e788d6a39b1b3c04d81eea3970e1479b51c99bea3b9a4c9c8991326188a8e3cee71eae025c8e0c6cb03d91bfe2f785b70c1908a611486fb8df6189c37f4df582c2016412281889bcb47046f28deb0a4237d26f2c5390a5a37928e2cf371eb6106c79751c390d221544368ddca38314fc29985271c2146f63f391bca37f015c33c8188a37b1d3440b8e6c82fb0f340be80f9061546ee04d85dea3731ea432e87cc92970f0c498c35b089502662c580990bbd232e04b86c503e122964ea89d71261228e4ec89db114622944a588cb0956161c09451b79382252a8dacf051e3a08bc7884f0f9e1e091c7ab849d1e993c3e788849d1e1d12fe152829916f512c625f84b10b3d46ce1c482d70c6e07c28d8c6cd03d946be364872aa35b0e5c8d5c80f101a190a26ac6790315133e26a858d099d46a622a85750cd211e28d3c4550cda03f423c46c98d921b1c2ef51a58b8204da8d1c9830d47279c4b346a18d46185435051a193ce260a8cfc4d709d94676270851692c322944b0519b901607741de8394a333122428a51978912150c28851959016210a399c6cb03e11cc6399862f0e6104e60f686cd0d9e177a097c1390b2204ba8c9c6b70dc5464633986b90e31463e1408198a31b1974358518b8dd61bcc3215189810e13428c3c5b5068a1fd22e2c7430e7a44ca2bfc5570afe17142b751859dde048479751838bca14dc27651819eae3d5439f8f1ca2ff17942fd85370b5e18128bec0950bbd45ee0b0824b06ce07528bcc15d02e5) (q (ReplayFast.packedGroup 6 0xeac9218367080a3d5c7a1826d080547ee2b48f490ac600b400c84788f7b0d3477d815d05be3d6432b82dd1dde00e40bb88d7139e26b416c8f3700ba18a431b863d0f3a48e40de8f530fce3d6c90d87bd1eaa47ec40982230ded47ee16e8eef05be3d64314879d069a3bec0ae8657007205dc46c89b7139647ea3dec34d1df6057432b803902ee23644db89cb103a1ef42b185691e92012c23c5245841e07ba921c7392485486e1a68efb0cae1cdc3bc8785243548f6246802ea3f71ef42b491faa4731e7431b8629069a3bec0ae8657007205dc46c89b713961eec4098819103a3d6c7aa87850de9486e7ab8f55103a490a20fc44f0ad2119a02ecf1d00ba107c1b1923d045a4914788921b249a0d3477d86870d063d5c7a9864d2471491678e805d083e48f4116834d1df609d413883851eae3d0c79b820124921d140d58f52a47b0d8c18f816b069a3bec90d819903561a1c7a98f570c9a1d1491c8f11070a0e2479b8f43040208fc9245239869a3bec0ae81f5046a48d635c9229908a075290dc363069a3bec0358ee705b23cdc90d88d311ae277c4e788eb124648a47888233011a48d2914c34d1df6080491e484591de273c46b8170883f017418f8f1d02d60d3477d815d24664914422924b247207c4788924f0c621e743d481991eb2014c03581ab0cae3b9c7a982d9011a05c479b88d311aa277c4f088eb115e263c48281d724521adc7ab8f55083e494639784f50151493e922816b063e492c91c923305ae0b640108f37033206ac1ad86871ea63d5c3a2924908063d0a925c16b0c5e18dc0cc802105ad211602e88450322493a422cf1d00ba491418f923302d60d3477d815d0c5e1a1c34192391eae3d4c92582d90e8a193478881711e6e49244698f4313be09f44758ee7011a2112927cf1d00ba0c7c91981ab24963c44926d24d247548a635c8673245149361a68efb03ea0c7c0b5921b11a6277c4758845011a3b9c8c7827d1eae3d0c8bdc6b922f5492e7a98f1d00ba0c7c919834d1df609d41388f571e861d1416c8f370402492690d8409248f23548fa82a6a48b0c7c919816b003e009c04582d705b218c479b81992436234c4ef88eb108a024c7884845869a3bec100815d03ae48d435c8367108a3d5a919c16b045a48cc920c01f004e066431882d6a46708b40b592410332008403582d71dce18dc1199232a48308b4317868703e23d5c11a8f1080bb3c740b58f0500ba08b411c91b5047608dc7738f571e86025c365838903e1017678e805d13be234c90d923b85b23cda460c16b069a3bec0f981f504063c447aa8093118148be01c9226a4370d3477d82010ace0b7c7ac49158cc60d3477d8031007a00e47a48eef08aa15d423c456782ba195c0b8405d9e0a3c7419f82bf02d60d3477d815d11be23ac91782dd05b20b7c7778f371eb200e4100816f11aa235c4f089cf120a26b4920921b1e2248fc1b7836706da3d0c91d805d102620647ad85671eae19ec35c92248acf10d41a68efb0402107c443405d869a3bec0ae803902de23644db89cb0cae39fc73d924503ae186c30f86bb030e06243dd87bd00ba1f5c2b383190ba224544f3897aa48b0d3477d865702ba00240c4861d0cf21ef47a985690cb647ee7a4804b23f548ee1a68efb0cae3c74100815d1eaa207435b9193248a075c3aa808d1eb63b9c21a923aa4370d3477d815d1e3a3cdc100803902de235c4e789ad0cae491c36586c524364912923cf37069a3bec0ae8f1d040200e40b788d7139e248c4d68657012607bc0f882191eaa207492282791e8610241d552459eaa3d5c8c092438d6a1b8a920c34d1df6057478e82011dde00e40b788d7139e248c7828363247e48f4788522f91d6237c0b5834d1df60574186922f063a061433886150c3619ec7a18001001201647ab8ee7248205cc0eb88d51e222784365827b012e24140f883851e6e10248f682a6a48305ac1a68efb03e608040fa8f371e22024c1c2827b03d148fe47588df03aa074c30d8009031148f61b183891e8610241d2523b8506100a91cc34d1df607cc0fa81ef1e2148de46b89cf12460e9291ac15d03ea074a919c1f11e2148c639b86f4a45f0d3477d815d061a0c7c0c38f04a45b16e42cf522b82ba19340bb51a9809e46a2914c1d7001e188a4cfc907139e267a913c13f1ddd474e0bc86f8869b05e41a691d2a44b058446f88eb031200240eb52239eae0a0c773522191de22646fa521f8d723d5a90ec6370e59486e40e8f54869b0244773834d243302fc78e5217812607a290acc17031e30b2909c27300d607b43178198a42308fc153520f8cfa1dc4396520d82be0c44161520b939e248a904c5f91085481e0af822d030e062418b80591e8609dc7735205845a057c1898187030a19ec02c8f5704f63b9a901c7450d35050e04983b7028647340f792018d9a177a8ffc3d10286479c37e51fd817e3b9a8fdc5630ad247e47a44469889e19542b48468939b277c48548cd86ce0e92453c8a71199227e3de80e3113e2732422c27f1e8520f641e85d7108947e622a8478a3ef26dc4e551f593c224128f9cf571dce025c39949b18c4623844f08990914322844d851f193be237a20fc7370ed6107c15348999132238a4ccc623114226628e5d1cb1e2147be35b81d4a3db1cdc39651e98dea479e36086c30bbd) (ReplayFast.packedGroup 6 0x223444385f10d911cbe1a68efb03e605740b788d313be23ac3978687138e49467ab8ee723f71ae412688af811a075a397c72f02323cdc0f9834d1df605bc46a89e1123647ec46989df115e23ac15b82a9056a05ac0ae819900a601ac773808d24d63d0c928824d1eae100c1b181d90d661cb2928c08d069a3bec0ae81d70d661ae49288f56a4d702341ea824924e547ee02e8f2f061a0ca41a484071e85477e4e381988e5f05ac8fd8f050e5e01ac133820f1e2207cc02e8f2f043e3cdc0b788d7139e248c4e3819906523d0c20388cc938f01ac02e816f11b226dc45f88d313be23ac3188633032a1a1c7ab86b924d601740b5834d1df6057416b836303b2022c006802f008e271a397d1fb1e0a477c1078f111dce1cbc116824d1eae1a1c15b872ca4eb1d346ed472f841e3c4404691fb1e0a477c0f9816b069a3bec0ae821f1e6e49cc132832902de234c4ef88eb115e075c35b86b91eaa3d5c3b786870e5e066427a8053015105be1a68efb02ba05ba939c1f3069a3bec0ae8f4306ce074c47789cf11ae05c432982231ea947ee1078f1103e60174797834d1df6159c8fd92559dce48e602c824502ba49540c486150c3605c491c926ea4ab057446f88e113be278446988ed02e2185c9374567869a3bec0f9815d1e860c4c10f8f372396277c469816f82e2159c0b786531eb224547aa51fb80ba0d348fd820f1e2249547ab91df0302499c10f8f5b03e601741a68efb02ba47141118f550ca605c446a89e1123649c2933c26b24e549561a68efb03e6057435c82470cf648940c389df11c2234c4f088ed03ae000c93351fb84d60ad40c091df00ba0d348fd92551eae49ce90781c8a4ab0174797834d1df6083c78881f302ba1ae4123922513be234c92a8b6f08323cdc0b882210ca63d5292ac05d069a3bec0ae918502e20bac92a406980d2167a8fdcf5b056a0c3402e8f2f069a3bec8ef820f1e2207cc2139273068a461493a836307023cdc8fd8567103223641d38925936e249293ac0d702d60d3477d82d70f3a1ea41718f591e6e195c2b3881911b247dc3dd52739e5e109c135834d03022dbc12382b703923d5c33e872ca4e30174797834b06921fa48c291fb85d63d628efc1f30446087c7aa8f3723be0c348fd526f811a09140eb51fb869a3bec0ae865300ba3cbc0b888d7139e248c46a89e1123610641a4918505d63d6440e83aaa3bf07cc1078f1123be3c1402e8f2f069a3bec0ae82231eaa194c10f8f3702e2234c4ef88df11d647ec7a188d7139e248c15a82a924da0d8c201526d80ba3cbc20c83a4a44b091c912526b819e035c4e352258cf648924e3c34d1df63bbc01c89c6a3f70c4c8fd51df869a3bec1118f550ca6083c78881f302ba05c410f8f370d6607cc1a68efb02ba234c4ef88eb23be07641b19268a3bf235c4e7892300ba3cbc10f8f3704463d5431781f302d60234773806b04ce066415a82b706523d0c2038367074e204c40d91dea4d31acc1a68efb02ba07640eb8367045a3d0c194924aa4cf07cc1a68efb24cb05740b752638bde15ea930c15d04a2061a92dc25d04be3c149028f42a4b3025c92d524f8bf220fa924c9df11a605d28e5c8df11d647ea1c3c34d1df607ec0ae917b03a63d5c046826f1dcd0c7e30d818c80bb0c7c1a68efb070e3d5402e820703fa472a02ec3871eaa0d3477d82df1eb2195c18f836300ba0574924821f1e6e2074927834d24b23bea924c34d1df649641c38f55069a3bec16f8f590cae0c7c1b1815d02ee235c4e7892324923c441c283891e6e3d0c40e840b074d492646b89cf135a234c4ef88eb070e3d541a68efb05be3d6432b831f06c601740ae91ef045a49247a1843307023cdc15e881d0e6e464a91cd1e511a50e1e91c831f00ba0d3477d815d070e0e3c405838b1e6e3c447a182dd05be07ec7778f590072195c0bb88d313be23ac8bd8f570ede497e11186faa4bb25fc49e525b84c207b291cc05d044648e292bc8130dea189439652558cae3d6291cc16b24721b1492a809303d94956362805d069a3bec0ae822d04ba098c1308f051eae3b9c33d805905621be432286651e9200f40ba8189247747c44695239869a3bec788923903f648ea91cd25500623c4418f836300ba0b641ca84332472495c46989df11d60af41a68efb02ba08b4136921f03a9495e02e9257037a3d4a91cc34d1df605743c0876f1ea63d5c92b86b911a6277c47581d5048e48e292ac2d90142022c788831f06c601741a68efb02ba3cdc0fd92550df61e043b78f531eae1ae40ec88ef139e235c92b925980720b747775257869a48ac77d5255814239f42fc917ca4a717e42ef524f82ee235c4e789230751493624584d2a493090c91cc1a31e091ef62fc8144863f01740b5834d1df60b6479b831f08f307ec1038f111eaa024c3629244863f0d3477d82df1eb2195c16e8eef00720b6479b805d02d605740bb88d313be237c47587bd08f20b5c186831d063e3d0c78291fb1e22083c049924503d220dc36582611eae3b9c33d921b80b206328fdc24306ce07540e9861b0012063223cc34d1df6057432b803902ee23644db88bf02d6033c16680e3005a006401385630ad23d2423c91fb1e2111e6922862708f147ee2b48f49069a3bec0ae8657007205dc46b89cf124626b48fd865f0cca3d4c7aa881d0752))) (q (ReplayFast.packedGroup 6 0x1f4c39688490c4e27d435889e7092612c44bd8f490ba213a423244178d0e01bc78e823d1e2208c402e8f2f081a0d3477d81f502de23544f08905054e1cdc8ee423d80ba3cbc0378f1d081a08f404981d900de3c740b581e90e6607c40f986c52302491c0b74385a3ea235211ec1d900de3c740b5823f047a47ca0ecc05d1e5e0d3477d806f1e3a0d8c0ec8f43081a105c78883851e6e08043df4c0b862619ec93045678d0649aa20bc05d1e5e01bc78e81d91e8610341b1834d1df605740fa8231082e05bc46988d513be2784475923f120a074c0ea8f05054e023435986870e6e3b9c140872c88f320e433186fc882f07647a1806f1e3a08c41a68efb03ea0d8c0ae8f570d720754208c8ef139e235c0b741d986c60d3477d806f1e3a05741c483811e2207d40b788d313be23ac0ec8f57046a1ae40ea41d9869a3bec0378f1d1e2207d40b788d313be05740ec822d04fe48fc78241d980ba3cbc1a68efb1e6e01bc78e8f1103ea105c0b788d7139e248c1d388d513c2267446989df11d6076435986170c361adc7aa925705cb017479787370ed61da47ad8f530fda1a6a0ecc06f1e3a0d3477d8f1103ea05ac0ae81d903aa02348da91d524e50b8e3f687410d3501be037856700ba3cbc0b5834d1df610448e28f11181611e40fe8f371eaa0b9493c82e31eb223544f0891b24e23d6c3f48f2f230a109c1a74c0b82d6159c0378411238a3c441a68efb1816099413592551e09302e60591cb1ead302e037816b0ace10448e28f1118163cdc217805d069a475c15e87750391475e037816b0ace10448e28f1118163cdc21791d6a39701bc0b58567082247147888c0b1e6e10bc15e86b9069a3bec0ae91cb1eaa194c0b888d313be489478291d78652100a8e5c06f085e159c02e8f2f0f0a1e047ad8f53084e1fb462951c58126475a605c16f11a6277c475806f181609b490f91c49817302c7aa816f11a6277c037816b2396482c7ab86b9244a3c14194806b23bd482e02e834d0d7e1dbc39686870cfa07228e5cc0b1eaa10440b788d313be23ac037856702d60d3477d815d1dce023491c8f05065249a48fd8f570d0e1dbc0cc802105ae18a437c4c3582d64902605c16f11a6277c475806f02d60d3477d815d0d6e471461a801f0116024460581d6a38b0d3477d815d045a09ac0eb808d1dcd30d602e856702de235c4e789231e5e02840239185025e10645ad8b5707561b6c15d8b6291230054050441180de0e24788834d1df60e0479b81fb06c601740b788d313be23ac2b3815d1122074c0458410912301bc1c48f110702159c02e816b045a224400f809118173b9c12682451eae3c143438329033122461a68efb1e6e07ec208cf2f0142011c1f99185025e2242037c41100de0d3477d83b71e6e07ec788841100de159c02e8f2f02d60d3477d815d070a024c79b80a1040e00c40258f551e921b1432c81ed24b6233692488de906f08b412e83871e2101be037840508220d8c41b48afa416235a41bc3ad1e6e1efe91b816e80df10441b18f430ace05ac1a68efb02ba1efc788806f1e0a20dc93b923e80df1efc788841106c60d3477d815d034e3d4c326806f045a09a491a8f5680df0d3477d8f530c9a1efc788841105960d8c7a1816b069a3bec0ae806f03321a1c7ab86b9049648a2037c06b00de05423dfc4111e86159c02e8f2f070a3cdc203816f11a60b2c4ef8c2111be496c60583e918ad10467a1856700ba3cbc0b5834d239607242088f37080e11e40b788d313be237c4578c3506ce3c4492d87bf03d2492c04b832f02a122be0b5847902de235c4e7892300ba3cbc203834d239607242b388af1eaa499c4668f10915f05ac23c816f11ae273c49188af1e220d9c93648af85760abc02e834d239607247a9856702d61efc0f486cb2496025c7ab830d1dce1ce412a921488230d347a191cb00ba072490b91c51eaa0d3477d8f530c9a48bc46a89e11236017479782e505c63d643f58411080a46141a7441180ba3cbc7a982e51eb21fac1a68efb0c9a48bc46989df11d622bc46a89e1133a159c93e927b1eb61044629527d8ace0af2457c34d1df60574116825d04ce3c4477386b7115d49ee1a68efb0c9a1cdc3bc869b0ce63d5a8e2c5672389485e1a68f43239601740e4856702d6485c7aa91c5a38a49c63c288350df5499e36287bea38b3d0c02e8f5b23963d4c1a68efb0c9a48bc46a89e1123649f48e2522f869a3bec0ae922f02e9472e2b3805d1e5e05ac1a68efb034e3c14189883724ce472c79b927b1eb61044938527b8ace1e2c21e927b069a3bec0ae8187030a19ec02c8f571dce481613782bca39705ac2b3883700ba3cbc189834d1df6057423c816f11a6277c46f91cb030e3c4433d92051eae1b2c0f5527d85c6461293dc8df13be234c93cc34d1df6057417282e31eb23bbc32b803902e949de4ef88d302dd49ce3438ee724d701ac0cc4479869a11e477d51c580ba3cbc208834f0fd24712933c15d123224744ef89b711be23640c381850c2a00040ba5217869a3bec0fe8f1104ba485a8e2c2e51eb1159e10f8567041e3c42397c7e90f75159e397805d03e63c1479b816f11a6277c4e38f570ace3d6c8e288d7139e248c0f982231eaa206c1d549c78d7248922b3c2b7056a07cc02e8f2f069a3bec3978f050ace48e47738e7d24ce) (q (ReplayFast.packedGroup 6 0x23844ef89e111a62434162800502e901760078f2700de3d643cf834d1df6001c7a1822d02ba0834788805d1e0a099c1728ee7011a076c47789cf121e0b0c18781a31e5d01761068f11001e3c9c0378f590f3e0d3477d80071e8608b40ae8317058624444db88e511e20884773826f1eae1ae433d805c8443023402c831f03b508360078f2700de3d643cf834d1df6001c7a1822d02ba098412e82631dce3c147ab831700b219ec16191e3031901be1a68efb0462083432286530c9a3d547a9878100de084436286f880df08c410680071e86003c793834d1df63c441b8828f1dce099c782806f062e23bc4e7822080df001c7a1800f1e4e0dc41a68efb046208343268f530ca63d54116838700de3cda110c61902ba0882147c00705fa0d3477d8231041a19347a980a3034e0a3a17ec231041a18540038f43045a003c793834d1df60574131826904de3c447828ee706e20c5c02c808d031a471c0ed4231800e3d0c116800f1e4e0d3477d815d0d66186c1728f05062e0bf47ab826304de08c47888ee71eaa0dc402c808d0cc61dbc0c688e113c223b40e9838703e6225479b42fd801e3c9c0038f4305ca3c1418b861b0c421acc116834d1df6057435c86b51e223d540b48261042224547738059031a23844f0889306e60d8c1b281ef1e6e022c00980d305fa3bba1b9c22d069a3bec0ae82e51e0a186c0078f27000e3d0c18b86b91e2209847738059031a23844f0890d0c3e0b0a172c25d04d2487c788420d800e3d0c0078f27041a0b9418b8f0504d23d5c33981a71ea50b960038f43045a003c793834d1df605741728f5704c609a41378f111e0a3b9c1b88059011a076c47789cf11c60612172c61d000e3d0c116800f1e4e0d3477d815d0cf63c1412e82671e223b9c1b8808d03b623bc4e78221921e0b0a106c2211eaa08c41068f568463001c7a1822d001e3c9c1a68efb02ba098c134826f1e223c1477382e5062e01644778899031908361108f55000e3d0c116800f1e4e0d3477d8e7d0462278446a88ed121a0b94788816906e60d9479b820d02850dce0078f27000e3d0c12e8f05062e0d3477d815d06e6081c79b91bb244d0dce0078f27000e3d0c12e8f05062e0d3477d815d058200140bb42e582ba0dc40fe91ee846323840038f43069a3bec1188f53037a3cbc60581a71e0908c647082211eaa0d3477d82e51e5e0bc479b823100720bdc77742e5800e3d0c116800f1e4e0d3477d815d24b63c441b881fd108a47ba110c0071e8608b40078f27069a3bec0ae89150cc60b947a982311e6e088441c83731e220dc41ba8f0504ce3b9c04681db11de273c46b834d1df60e0e0ae817486eb001c7a1800f1e4e2454116834d1df6057418b88cd030d0dce0038f43045a003c793834d1df60574130825d04c61b147738f051eae1bdc02c83170e6e1e1426a8f5b065f238c42389cf136a1c5a118c0071e86003c793834d1df6057411881fb1e22098412e8ee71e0a016418b88cd09a90b9648a80071e8608b40078f27069a3bec0ae806f1e6e08c40fd8f1104c209747738f0500b20c5c466818c8463003c793834d1df6001c7a18365045a05740bb88d313be237c47581d5106e3c447828261062e486c773406f84421e0441c86fa80bb063400481da800f0d3477d815d000e3c14132827104fe09f478e8f111eae3b9c0fa841123f5001e1a68efb00de3c440038f5503fa0172003c231000e3cda118c06f1e220d3477d81fb00b9001e003805d80de0174788400780de3c440078f27069a3bec0ae81f303ea3c74135826d1dce3d5c35c867b1bea237c47089df13c2234c4c882311eb2195c3cf8175000e188a118ce7d0cc647fa114c8391eb101be0078f27069a3bec0b4825f04f23c747ab867b240e237c4ef88d302de08041018f371eaa0e0c11e405d82de234c4ef834d1df6271c91c9222801f003c02e834d00de070a0ecc047005d003e0ec823102de23644db89cb11aa27844ce88d313be23ac0378f1d00ba3cbc0b5834d1df605740078f43065248cc197924b186a08a40f88ee71e2202348fd81d71eae185c30d861f0d6e1a1c7aa819905ca00840e682d7241e196c3d48f5b1eb21bd4409872e865f003c7a1823102de234c4ef88eb069a3bec0ae827104fe09f49288f108453159c0e6400f80ba0d340378f1d001e0c34118816b045207342b391fc846301bc78e834d1df608044608f36845301bc78e81d9001e0c34919805d1e5e10340b788d311aa277c4f088eb120a0a9c1188f11065e3b9c1408228865f01bc90c423183b201bc0b58275047a4602007c05d1e5e01bc78e840d03b20d3477d816b02ba003c11682311e2209d411e8f552302194c10182a7070a05c211ec6c5012608640f74231801e08b402e8f2f00de3c74206834d1df607d40b788d311aa277c4f088eb120a0a9c114828123f908a639b8f1d069a3bec0fa8228801f0174797806f1e3a10341a68efb047a3c440fa823102de234c46a89df13c223ac48282a70e6e003c114cf57230245ec3a48f371eb620d4114400f80ba3cbc1a68efb00de3c7411e8f11046210340fa816f11aa278448282a70e6e246c1a588db12fe24f446989df124e23ac0b5815d1cfe39f473d87010d0e105c7aa86530ea21adc8f787551ea6075c1b983750006003c047808d1dce159c197833107da) (ReplayFast.packedGroup 6 0x25ce4f08972931f27844e4493993c224e245dc9e1117523564f088d492ff27844d546bd93821af24aac9c112a923ee4e088fa916b270445a494193ae25024a9c9d713a9250e4f38942929f279c4a948f993ce23e23d1c9f30f4524ae4f9894e923f27cc48f48979256225a4bec92b137125ee49589a4927f24ac49f44dd92fe1372243c97f090d23464bf88d0916325fc45848ab92fe22aa082c9b7020924a64db8928923b26dc48e48bf936e22fa4bbc9df12ed25e64ef89b28f4727143d146bd934e1af2311c9950c4525de4c7862292eb265c31149739322188a2e8c97d0ba1253e4bc85d0928725ec2e8458992ee16224a0c9750b11230e4b9858889bb253c26e44879282121a44bc943090d041646181048027225c009527b8cf2062e0af818a924f17ec49352598212052a427c5ff109d461e3eb918682eb156c0ba4469807611a22b3c1670acd47ee0b091faa36305a492c416f82d205ba465c16911953bee0b491b08e6705a4399447188aa11c223bc45508ed1ebe2af87ae81b7158406d419982ce06620f4c16903d115f62ad857c8af3156c2bc44e388b2138a239c45508e511d622a847483e305a40f841eb82d207aa0f7c16903dd07b60b481ec869b0d3477d42d782d60b5a93cc3fd23b108f60b4823ca39b05a48e652778be649ce2de860ea4e317cc2de85490c1949b608a840102a149ae1ea814aa4d30ffc0a652679e4e1fd2931c073025149861e8883ea4b72d5c0aa8c4ea3fb47f4629457b8bee156c07e857aa4af167409952558912167a928c3fd022a0ce2924c7010e12312c24485430a1e1754306524193da255e4c58956a47f25b44f6431f88fa467c254831f12a548de1b984a6a46b1f5c3fa5233866e208a4f2c7d310aa1ffc2d387b70fe2274c4f389e5103e1b6c62451d786aa475a452c8a5085548be06e8132a453083421552279012201c321494993ae2522911c6ed244548963808286a3eb17c48fa52238dce190a90fc5f110fa183a90dc7f913a227c64f985ff13e2212a487c9cf121d486640285ff07ca1f6442552178fae1fe2449c5bb112548564ac8944a41702d48cc456d8aae15b2903c5f1126947fe23e84aa913b004c4bf889c91271f2444951fd90be315a8efc7f90e12477c4ec496d931625b249ac5bf0c1d22de49a88b692b327cc4ac483590160ee441a51f38bfe1f4c8f9468982d21a228fac87d1cfd47ce3858765109e478e30b89baa3bf1d944dfc9c1137d47763e388429127156c2fa8892a3b727e4480c9c1120146863fa8337866e279246fd1a10fe9076607581d881ff03fc46f51d9822a0542777c55b0bee03f477749678bd6259a19bc9e713a50cd619a859d066d259e3ff87d30aae169c3db8966921b24343f851d781e604348eac5bb0265472e2eb8392a383155c3db856e8af71f242bd51bb8b7e46d608683551229259e2b7896712da279c4c589d313ea27b43f888490e72207a8d0c6a313a546161e18144a30317cc26a517b8fa606327acc55b23b524864f389209eaf155c22e856a9ea700fc050491393e6244a3dfc5f3021216fc0a581490c1e10c421a87bf02893d0e2fb84b09e5f0f2c2fc84d49e4f185c4e8497193e625c42c44f058ab64762777c5bb0af539fe2a485bd0c1524ce49a89329cfb03c473dc5f907a205124e5c9f912bf27044af49c786ba04ba4dac881131317c430749698b621a5c3fc4479a35611e249ec3ef07621102493c5ab0a76181223cc3fb07260e5416a84789237156c44949178212245607881329223201c41f490d8b0a12aa485c59d11e30fcc0a548ed8ab6498a475c9d7122d23264eb88c891c71b6c8ba48df81da00ba46bc5f910160efc41f48cd93e20a944f988cc841b08344f848cd925a10aa463c24d217123062ad857a8aef156c2bb489593162622449c0f30af5211616583909073200c1cf8822906f17e4420483585960e4a3dfc13701220184208472f87ee0b92345c5f302890b0e16189668d131b140f646219302185e4f989f08c2b17fc3ec83df109513560788144896303cc0a2447983ce190a20bc7d907be0632208c0ef01ce00ba206c5f30c1d102624484d287db279c4f2438792d2208c4eb89e886eb12b41b9c967063f279c4a3431793ae25a217ec3fd05cb04540a5418d8bfe1ffc42d818d10960b1e4f282c393ce27d2147c96713ce231a118c109026508a68d089e48443043409942179312262c4ed420d93e624b20c6c85b02ef1ffc4114173807a05ca0bac5b90bee15e20b7c09304ea470202ec68b0d12167a007c6cb0e59001e32487e70d3500160078f27069a3bec0ae80051e3a017400381f303ea080c1008f111eaa3cdc362813f1dde00e4069816f02ea234c4ef890b058e1e7c23c8f5882df001478e834d1df6001c1018f5503ea3c441008f3703e61b14322865704521bf2003c16f000e3d0c0028f1d02ee3cdc204805d246d05de02e80051e3a001c7a1822d001e3c9c0bb8f2f061e10340b788d313be249c1f5417780ba003c793834d1df605741788f590cae1e7c1778eef0072034c0bb82c7139a234a0a1c6150c2e1c5a037c65b0df101760038f43001e3c9c1b88f1102d20d9479b82171cfa050a002c0071e8608b40078f27069a3bec0ae806f1eb2195c3cf805d06e23c44130825d04c63b9c7828f5700b20c5c33d818d11be)))) (q (q (ReplayFast.packedGroup 6 0x26029aac7b70fe94d4e00b8088a6a31c2c427534f853a1c2c3b2534d812e00ba4d5c09713554d2e32d883ca69302d428b5347812e3bea9a2c6db09e14d0e3c3860aa68320141f3884aa67f024c0f6533d8a6e14f462c533b808a47e299cc4590bbd4cde03984cea66b19ac3e6533386b6072a998c8591935125624a87f6a65f1f4c3f8532d87ce4aca93fd27f07494cae42e8c90a6531f4c3fa5327831e0712992c6a90d5a190a991c6bf0c854c8619a819b060525d64ba925d08c94c7e3ff87d3103e1fc439c8848a63b45e498dc93f11b94c66429840ca62f16fc20653158cca11d2989c0ad029130860518148928f251c0848c210b7e05240788131262300fc969530f8ad64a44279530d8bd2467c948856aa617255c4fd530992a213c2983c94113ed4c161af8132a4ff264c4914c21928e308493f93038b7603cc2fb8579118219a41af812f010211d2980c35f025d4bfe0258578a5fb166426952fb8912143a961c10d026d47f636d92c309d5313e26b892a984330848fe8c4ea5f3012c239528d809631563348476988f11f44f04c219842311a629c5e30b4614bc22e928c989b0544624c0ab016200ba623ce7b188d262e035898a988f49fc6238c4f189a178c2d18c55189214bc22e860513061a8c2b587b718a50ee640583b910854bde28080bb0ec94bd63ec9284938325244a989c0a5e704240a4527f928e021c93f52f18ba60512976c30123720c2a974c95f130d4b460848136a59b197c95ac04b23f149fe4a380f1128e170492dc109026147be2e584f098971afc37c4c2181e2251a5abc0650389279622d87b10aed251e5ab89e50bf249fc610925b23ea21f4623860f0c2201e42db85190a8e31346248c4b0bd2117423e84d725a212a43d88947129e0f448f7527f96ae16d46294c2193ca496c61092498b6e15ea628c95f13f2213a610cc51259a313492d8c21188e2d5c03c8c530d2e4bb41ba8c4898af0f44420437588ba17a41ba856c9843279462992cd0bf216f4624860d0c1e315c2a1885324921f4c62584d725da308405184ff12be27e442792b507aa052c2cb92e898432d5c3e9927f0292053408a83d51842213c1a289f713f223244af8129017213fa977c8df0add4bb64f292eb81ba39ea974c5f91cf64b8e02392aaa5b31ec42b749e596ae31540aa8c4f0be6279428c86ff0c22183462688530b2216842f58c5318ae052c3db92d893cb2d5c0aa8c4f0be627942d085a90b6618346268c470a924b8a4f2cb5702aa313c2f98c5513ca49c462392e9189a16dc07e88c10af21f2c97252e996ae01e40aa8c4f18a617ac3db92d10c221834429859118ae052c96cc7ff0fa60f5442589f513ee1a8c4a9856f02421fd24f2cb5702aa313c2f989e525b23132973c0fd0af14b960258474a5c72d5c0aa8c4f25b717cc96cc5b725b127966288c550bd64b6c6238c530d2e279462b52e18be64b6296fd23f103d4b764a784f2a5b72d5c0aa8c4f0be616f496cc8870c1d4a9e95389f8a59b14642a0853f189e4b3462352d789f6272c42452d581660522969c09101414b462a38c491896117423e83730ad54b3e2a2929ca59b17cc965c5bd0c194b2605192c7822a0522962c4f12587172c40f52c185ee0bc40a252bf832a1f7434652bd808a022295dc07309a14ade1df880b256d4ae60308088a55f21a43ff87d3255d4ade420883f0bbe198c36186f8a56b1ff49578c56a5671c2c42652b18ffe2122957c70910914ab62e58848a55745f405049c58b6e2712954c97f13394a9e4af84fea54b1ffc3e98848a547010404452a1914e27f2166c6310f99044608882cca53f00fc050801f0111485e1a29216a53b12242884f9f814e3e7a94dc47d09f94a6634d897313394a5e022847293831edc486c6971219045e08b89c0a52b1ffc40f51a3a34615aa949c9cb09f54a464aa896aa51f14044e5884ca3e747cc0a4528d8ada1a8c4c18604a46f17a422e92370ad9270e4b089c2a51703f43e65289821e00ba943c7d3250b1ffc42552838db61d8a940c591029149fe0808148859b0b3406d527d8cd211d2937c5f30c1949163eb85a90aae1edc2f5918713a2274c4b886a3092e15aa921c5e310d61edc30291a30add484e08780da86e70dcc25451f3814613f28f7c4eb0da620f28e2c89d12e946ce402884aa34f197c23a44a7894e1fc28c7c6970959279e4a989e713e6116c3d8857c894f161425349f38d2e21d43fd49e79292254c34b8875094e16143fc49e189ae13ea4efc2e703420cea4ebc2cb0669275638583e9109d273e38484fa93930104022857880cf019c2cf49c58bde182a4e0c111005d26e642e91f2914716cc451413982d204e24b3c85d12cd26de02491a6936705ac8d941738cb205ca4d5c1692425269e3239242934b083c8e2499782d249124cac15f24dd26460b091ee830b057c0c2498b82ce463a164c16305910b160b182c48583058c160418982be06220c3c15f030d075e0b081d683a705840e941d582c207520edc16103b51196227846488cf113c23345718aae15c20b8c15d02e113f62fe84fc8adf155c2b7456b8aae15aa302c5fb0c09212e2ff884a909b17fc42648498bfe2122428c5ff10a1140e2fe85028a0317f428044fb8bfa13ea27fc5fd09fd17464c585d0929b262c4a64013939e004a45ec9cf1179) (q (ReplayFast.packedGroup 6 0x4c3aa6dc689088d5366a0e822aa9af202c42054d586b6534a8c4c5c108aa115c3579188a9a70aec22554d18572112aa67c5f9299b11642ae94cb9016177aa0ac5bb28295326a64887910ce2d2aa64cadb10be2b9aa61c3d11079530632194c12986218ca64524f87a2493aa64cb4b0c8515e62fb8578a98f1a241cb54c582f20ad40e654c38c862ccca60c87510ba2ceaa5fcac708ba2b3a57ccb1115f2117459549978126265aa5ec179060513862708510a977168c30252df8bd64b7c2b752838a724a0aa5cc5ef0af115d62ba847686f7216c30a437986f6173c1bc54b78cfa1b1c3214827854652d2410c8210b92209aa5ac6dd0ec5490e2d69242a85f025c365942ea6c716d49b19216a9671104344c0930d120fc411e54b1802a007c05054af809652b633291f88e431c943908642a8ff51fca568d0710ba3412a56c85f10c63432a55ca81150a190aa54cccf19ae217c66954a79cc239b4a52c8591cdd528e0498688a94309fc0e5549f82d605a41cb51bf82be46faa4ed23b0705526e1798144a9334f2c34d549782d207bc31c802ea92352441c15495812607a2a49c69b27960e0aa48c8ab11b5523e31786f8a91b39c44338e629b370f542204d979b36365aa45c3f50881522603280610511521e04e802e860f0ca41918306a90b186416254838d6e075aa40c70919f151fe68a8d1128fb21d4685547b85b60e4aa3cc6b50dc951de42a8d06a8eb216466b5473a476515aa38c6570f3e1eeaa37c057289d51b61898186a8d721ec43288711cd551a602b818aa8cf21e44368e6aa8cb128c34e54638d72075aa30c5270a7a383aa2fc061016d517632687450ce64f340b8545b8e8a5166339869ca8af0164129944ea8ab1ad439d881b0dc5514e1ad81c4a8a30d6c220544f8cf60622a26c7372849512e1a99326a893016433c8188a88f217c73154458926152aa21c7770e61510604b8732a87f0624a1ec69d287725ec474543985fe0512a1bc09704e607b2a1ac03522f150ce3628211236150c625e8050a85f09ec0f6542d8e262132a15c47d0a4613f2a14c7d310ba2122a13c5bf0265509635f86f4a50f215494354238986197c0228476a61f169498754218b56148c302532d900a4cb2974c5290e12507c42485830b0a181497484faa83f27e44fd895f112a13ec2c0860498a31c244e787d918a1507604981f0a837011432f84c308e950663628667042a1be29efc7d327bd505e13181eca82b03cc2bc5413937e261aa08c4930d61503e332866910795036a069075200607d485a540da81a07dc1008fdea81b3fb40fd9056a8171b2c99f54098616501e06b82d6a80b047c03d540382f61f1c181540196661a5c5774fe99fd2500480682051ff950061008203222d3fa67f490bf040e42ba9ffc2630d9607aa4c5c68713154ff62f785b70c1d15c69ba8570a7f714dc2a08bd4a7f3132c0e084cca6bf1abc9af51b38fa646ca9fbc5e50c094fd62f285350c094fce05980ad005d4fc62a593ef8f3614343c953ed82ce05940e353eb8b724d7a9f4c6a70e4a1e62275c5ed09d527962e584fa89d71ffc36d85b70bde183c42986ff0a32135c95789f5129e0fb427589e5103d4c2e26b870909e24c2c4245347a68e0e4a9f3d18b10814f962eb8394a7c7064c34653e190aa1ffc9efc7f51e4e21229eec4e1005d4f6e36184e2a7b316e426953d787d24a4a97fc04725fd4a4e389847d09ae4a4c4284faf9e12047c7d7458992be16229eac72505114f4e32d81c6a7a3024405b53458a724d129e7c383279b1a749e5c97b11b94f261f98446a78f20144f853c58b22166c26853c3821e052a9e0d31b08c94efe1f9814ca77b17e41e58144a77722ac4d153b98a1a153a9dbc4d709fd4ed615d8446a7672fe442e8bf2a7631bc442053af83ba0e42944c1132511273e29884d708fa273a9d6c5a70b622f0a24bc7d7092d4eae71d870d1a054ea601f92b8a74f0c7c4a88959017213f29d2c8030db620929d1c5bd0a92184a9d0c0b502994e7e31b86f8a73b138c2ef539b87620512987c5e908ba4c3a2e8c5d113d94e663708824a72f1f5c3e98d6a9b374e5c6cd885f1b1d4e5e42a886b1b214e4665e885f19894d860fa8203040241da4b7c1fb03fa42da453c69713711fde2d69390892b155c24a896512de1a8c4b888a713a604a424d87f693bb1bc4115457f809e47e22b8c7d91725125e42e9360892b155c2bf8571092e04a446288a712e2277424a4497892e12844b889d10fed4e5642786218c4218129c9c85d1b154e462d385b517d14e3e2f4856e896b131425a859e8d031a0433f859ea71b1cac14452a1a54204a29c5c53106e916be5f685af1ca14e262f484f1252215ba9c3cd5f10ba35629a5c65d26954e160b081f502e54e0e0fd820120bd22be0b883ab915e0eaa99bd33702514e062f1854113e14dfe37880a093e327c43024fa3a1be02fc7d1537d88ba15b29bdd23f02ed499e3ff926710954de644a8604a6ef1fd410b8604a6eb1f4c3eb8b96a6e71f4c3eb8d5ea6e31174986536f8a8e1842344c2190d114db60ee8394a6d7169c3db85eb25dd4da61578446a6cf01e40945365a30e4d8e7939218a6c3499c90c535f89121514269535d810e0d6408691a482eb11b407d8174a6774cec265535b8f8e20f29acc85126af1c043c949f193e2) (ReplayFast.packedGroup 6 0xe1aacac7350f31564e1ea9286ab230f9c4f8558b9006562aac7c6e90c852d5e5ab8088ab1b048496f5551aaa2423aac5c3a12731512e357817928955626898908d03fe458a94ac7b70dc24a52a93c2b3088d521e37084f093b7276cac48dd101e249642f28537290e34a43eb85ad0c0a26144a98e7d1bb6549c3fa833f0462555c2dd8da523463722a43c3fd290d562607893bd110a04240a483c306ba271c225803f01220ad405049db93b63744ac3c155176d521ea438d76aaff1f4c9a05571809254660bc80a0a90f16b41ea94df1bb9276e39789db290e2fcc6ac8dfd0b6a0d14a8c80dd0e5e35645968b2f01fa03e472785e926fa259430b80d507e6399490c8d8aaa331cbc6ac87d7277a398ca8c8e4f0bee4612a43d4872afe55c2ac2c7d31ac9521e1e1957f028a17dca43557fab0a0374629957eab0b16b42f293bd2afe468c3db917eaaff05545e349db8e5e276c5f98d590b6a0d14abf8e4f01fa17dc9de8f59028a398c3d8839b0bda4684732557f8e5e35643eb8103068a16d45968b2f0bd255fc06e80f91cca03541f98d8b243227d44fb86a312a623242b687f90252116c3478073278a5314ac1d2d3029155fe3978d59078617a49de8e630f6e461c4e889d30c2e0fb473188851cca1ffc943881f07aa0fa437084471a0a0aac64549dbaafe55c4abf89db0f623d64a43557faafe03e4ac185ad0bca14dc30289810c2e0554517958507e628c406a5585974a48645ff55838b5a17943978a99153635943e980d507aa0fcc68e88052b0314dc4f840d581aa052aabfc9db0f6e4ef48bfc15517f9276e397917f13b655fa06ac14d01220352abfc3c3028a55c607e948782aa2faa4edc5f717d6276c6a9517f8b5a17948bf93bd01ba15bc35189832ae145fe397948717fa358c4edd18713b622548bf54878b5a55c42d685e50e5e260c4c2957f0d46254c089810f0ad6116c2d695810fae461c3f88a2f14624fec3479575278a2d8c01f9486ab032a6454d85372aea30b404f9486aaff26144a989810c2e1cbc0a583d5250e35948c38bfeaafb1ffc4f855278f6e549c2dd8dc8aa4f1ec43db95271b9155ee2bd94af099d271e07889c6aaf311748a851a38a5e11748d18604aaef144c28b84890aa555d61f6894f0bda1b84962557380a215f2ab8c53727ed55be0b283008af716e42bd556d83a20df2ab5c0f32a9627240985569879a0512ab3c70d2ac6270c3b155658a721c34ab189c32505558e38693b6aac316f42a18408a3df1ec418449bd937626f430b894f109617248f7555f8db21b5c4b9555d87f6275aaadc337103d4b5e26b847d25ad55667f7896f20b14386879906906d24382811d097227a07ec811555781e254a2aaac3bb26d93dbe7ca8f6f03f63dea9c6c63502d218ec9c6555382f2070a873d55320fe439c1b49116aaa7554c83b836520c1554e1b8836721c5554683487eb212d553e22b855d0b3d4e7601385612739553636f8762aa9750542dd927d2a4d5526167810701b5551e2c585970265495e2c79256aa8b05ac0b3833aaa8717e44168144aa8342c485d85691f7154fea9f8419084642f2a9fd0ad083a43e2852d0a50832103c21190aea14b54fc852841d21d554fe209840b214554f632f91f8aa77155c2f48942a3bf4edc4e187648ff71f4c8ef46239136188a3f9c7f30b061feaa9cc5310d2e0dd2a9bc7d32a6b1c24a99c84f2a63272c9db54e38b4e538aa97c30b06021ea416b40af815e4672a96c3b709a954ae0f281dd014154a60439300aa4f03cc782530581e24c120c6c3db073e0632a92c3ff0295276629889d883b3076473d55238bbe138c3618c56aa4317dc1db951f81fa051296bc7d3100a1c2496b49d98bd211742da89690d2e274c4ec86a3236e15b408f84acaa3b0e74150842aaa2f0efc73d80472a2d06363e985e90f6e0632a8dc5bd0a861832a8cc5ed08ba237aa8bc80b23360e540f280a0aa2b17cc2db80fd1181544e08a840102955446384851f0ec5543e3cf89b10311543614f839d0855542e2f4937c81ab044c06a802ea5d3218c97453e18fa64f829d2c5ed27494e2e2d2938a86eb16941ba52378b4a48da4f9c5ab13e553161ad94c493ab1f644ea5505821e052290bc64d02e125be0fa896e8b5f1fdc2d747a38b6a485a2acc5590f45137622984dc912f114444b448788a2121aa5dc8612a09505e2f194ba8aeb19a42ba437b8ffe0dea9d6c6cb282d20d62da93ac82e70ff441a415d82ba05ca4d2c1691349259e2ff8966aa13042447854b98b6e52e2a83c5bf1369541640283db2a01540e38489e5109954063e9884aa7bb1454289849127b953fe493853b130e53f64df8766a45b156c91648df8f6e237c2b544fb8a4611f427d51a18fa646840bb54fb86160c043d487cca9f31154973c5f725cd53dea7b887310d62b6aa7bcadf10f22d1aa7ac80525d153ce1cf93a4a9e3422c86581f72255293e5278a65161a1b7c5a05379a6f227b21c3c5a30bd61edc43583870add293e52786db0dc22972527cb050dba293aa77c9f507da207aa76c6db2617147c98554158bee50521fac3f5051917be2db85ef0aed53ae22a85b70bde4b9aa74c3c10895539e0bc830aa9cb20442ef54e38f6e4b7aa70c0fd1cf5456e8ac90c90e7e456aa6fc7d3278d53760d8830aa8035004597530f8a66))) (q (ReplayFast.packedGroup 6 0x57a6b5c88732d85558e2f3886f2cdd542e28f9562a9e721c4a79524b8b4a542a61ac6cf2bd10ca61948271071230d492581f0a5bb17a496e44958b66125298fc855263d4bde29692f693cf16c44f349c18b4a270295bc5f9256d49160819244a527146c94953d78fb24f5a4efc1b713bd0c7e28d831ea9eb218ca7a54f38bda53cab63c48f0a2d5adeb5b8c04ad8b1ca428b56c39bbe219c73956c1891e02bab5fc7ff1049540e42785852a055af66f088631bb15aeeb5d8de310de3772b5dc86310b2376ab5ccde110b2377ab5bc86310b22ff2b5acc0310c62feaa52d6b510de5292b5ace6d10c639cab17c51d2c5d5abe04396aea3a7199c8e956878d2e5a1ab59c5f901fa1f24af883b8a3bb012c8ee518f88ba463ab58c0492c8d5abe2e093c502695ab63db881ead5755544a356a98a8233f299cc55d26714cd699a8300ad4f14f42a08da4ad4b3b040fd8ea8ad4744f483d81f9217555be0b5956e97070d1c5c1566f90061b74b3756a18d5e132ab4fd0f9221a07fc836569d92722672afdc2a32bf55a6e05d8f86aa9b0a8caa6569981d60442486c07912195a5e36e969585461d9ab49c7b70fe15a461e887c901fa57c441e568f8d4a133aa7fc69729fd5a361af8080ab6f1794adb560381ba15b24ecd60313b156c60b5816506020c0c06e95b0a3bb47e4a5691dcad1700d4b44c65307055a1e03984aaad0b194c0b8568386860d1c5c755ff80e6072a2bac04f0ae947164be88e888bf117c8e2521b8fa6486aaf2d5ff173955264e885c92bc903a60749548ad0323541c1567f81fe3d621c8c16b02d20e42b3ed40f23f159ee23e851b095159e633286630aed270e38689c2acef05e40ee83b5045559d64a987f0ace74a1cb38c2c3238159be1d08824ab4b0f541cd844080d301b403453778fa61ffc46f937709ce56929bec53126f959b6030802eacd72484480837904ae0afc0c0833aa6ab169c9aa44a78f6e129a8fec5ed23f959a612681da81eb00d41c14081810203d409756678baa465a41cc7b7107159960bc94d8ac5758ac4c156639172037a616c6e10db630b2110c355044159862f9952cacbf45f4271565d81ba4daab2dc3b5275d311e28d8c46acb303748e0c5eb2381595e2f58838acab25f446e56538bce4dde2d6937693871d944e18500aca31c9c3c944a78a62129ab25c45d2c95129e2f4845d0d2e129ab27c4d72c6959361dd8144a9cf0d7ca73564b8b4e17a42b54d5188ba3542b24c29f1921582e4b2896b0c2e2554b05884aa6bf021c9af56478426568ab22c1f32555590e1db814488e3199423844a78b62129a106d4bb041a5472b20c39b08554e662f683a3273158fe3e387c10c85476e8ed8258ac7b17ccb1dc87d26dd58e62de85430c15129e2b5896b0d4646dc4e984a6ac6f1b3c27156358a4213f2b19d3fd176558c64f6895709e158be2c289e0ac5b16f42448543099948f622b923cac570fb441053b190fa4ec2962c94f07da4b1244bc189112e23a2ab3c539053a559aab0c45b09dd4df62f4869726fa48dc351858513a625a2aaec353031e557297fc0fd11db17cc2db92ff11d94cee2a184890b7a4cecab0562983ea402ab13c7ff100635f2b12c7d706861fd2ac5c5ed2b15588eb11829b05423052b11cd050526322a3e2c0fd0f895886185866329f5587e3db88228f9706440e347c58f963c12379c7c50de6210ab0ec5d90a2d586e0cc848f0d0e145ab0cc6870395574e31295d2ac2f18cc31e87df2a9d4e360b3938ca9cb18f431c845929c9585631586330d61584e0e1856703995846268877f099915fe312857eac1f18b431a816702ca1ac40e252ef8b4e4bbab06c96512d6185c4aa95012c17172c276560987aa46cab03c2110df5575e1ad95d6ac0b1b140f8560382420494a9c560188e611c402880450cbe0732affc45d174157f61e58881089557ee36f876684b7096c0c081cb00e60332afcc29d1a150dfe0b0816306fd57de161938eabeb024c0f75409a8120c0aaf9c6270c522042af8c5f70afa3d64adf92e4abdf18b431d86f8abdb0f0c22555e18d2e5782476c5b711da49f4a5c49c9897a272423a55eb8cd24b92af4c09b03e14e7e314939eabcf080481244f38d8a07ba277c4ef0b8e13caaf2c6172a013f067788fc0abc707340e186832319578614e89b8abbf3c9c4b454fda9fa27aaaecd5d90cca177c40786f4a34f12ec8d355dd855e11028e0c5a72381576e28385deabb3199436186f4abaf0ad422555d5807a1964233925d11b60e0aae9c62f0de94c8644194d0927b0fbc49e82cb264157463d38810ab831ffcae055cf97e211745e655cd8c4e18dc3e655858fae5612778c121024a3bc2ae5c1211f9557260e88208ab8f083cad155c58cd24ad2ae1d5bd2b410cb640187ff1b290cae196832b0b3d42b6856910f0e8a441aae0d4ef250d56fe33186650af956f631486370de93f067e0811f1e6156ee1d08ba2ab73220ca6ac3c329a956de26b851d0e26507c42755b58e26029c9db55b3891a134aad8c7b1271d56be21990f8ab5b1b140f555ab8b724d7aad4c8952b4f14749fb55a5aab61fd2ad1c09301414b6635192d8aae717dc7ac9572ab43198c3e6559fa0fa417c1008fe4ab3b17dc2ef533788b615a499b559b845602825abcb570399566603c8d36ab2f074483e43878242) (q (ReplayFast.packedGroup 6 0x128480857718cb61bd2bb7d14320fa091c823517b8bd61edc8bd576d86be2452bb5cc4904ee4f0a085c10b25a91fee29687faaed311742775767804600a405b439982d605a41cc57658fae5972bb1c109046206ec09857618bd24bba962c5e90db64d543db92c513a5270e05389c2aebf376414e8cd2aebb0a64686575b81723c82bacc0f126015d5e2f69486ae9352fc560572b88ba369ab2fd65f0bbd5b2e9818472a9bb195c07a54c782ce05a414444e38d9214142714c198f1e0af260ac70b0e2631e251fcc1506e728fc5a88c1902a60dcc4a34a3fad9628fc4a345c5a98e171489487392255531e89691350e9e44ea4b7d4c726c225bc82954c79fce40140fc8fd8a223341c685972b0fa65d245bc85b529ba44443d8842f086e0f543fa89d10c2e4a1ca808d090ffa20142fc8841197a531c1758e7aae9f04a4ba6c0dd27795d2668583f719520fcc65e94dd22221ec42178f4319f6169c24b8d050572304ab95c85d2e555b3604396ccae570aec68249158b822452a6ec2b529ba304c5bc54dd868a5d32888c2b5086e10cc683842f2e56537488882bb2e9e30541f98cbd2e925d4e36086f8ae5710dc2198d072e5610bc33394dd222320f4684975321f2444440e910caea720f468488551a155d461f983f705ad5caea6e972aae9b0fdc654574bae961fb43f49136ae9745143f59138ae575d2c2178433086e43dc14883d52e565d5c87897510f025d346835751aea243daba5c433085e0c0c21b82b50576305468297532e96341ababc7e71a0d5d4e7fd81fb040e41b4ba9910caeab4c742325753871256b2a6ecd07085e10cc1fb8ca9068a2de407894dd138d5d4641e90f3102e3422ba7c291086e10bc1ea972b05765d36682974b90ba342aba4c3a1249e3422a19d433087e20f2b38d67125e94d6e376935aae8f1c7c97d54d390fe534ab4ec0330c9212842b484672d3a1a7aba2c03528d248ec8bc574384761c62ba0c713014e4a9c424573f8e1214b43ff928313765cf64ac861713c21614424421790c61f4c10b57338be65ccaa76c5ed29d95cee0cd8440ae730fcc222573791064e8ab9ac34512d1549e1fc9526ae67051406ac0f901a95cc61fc84408a5f16ac297958b2e5f08a49fb572d82f253ec97686252dc155b640183a12ad94ace3ff92b2ae5743e485e843322355ca628c8610a3370ffc8cd51f388fa135c8f957278536229a931c0dd24c55c962df926e89ff13fc4c051a587fa496203ec10b00fa4692b91d13f201607f483e572190160ef4420571f8ffe215c4244975889e25d2b8ec1ed07e207bab8dc26f2e33143439857178e9a001a910d22113295c561418730ad775aec6e88dd710ae3752b89c65f08ed5c46273849f08c95ba62df8612adcf07cc37c487b90f65b9cb74887510ba375aa7bd4f72e1f2b4c59b886d166551d6b8794751a0e21b4667547590e651d2b87cd131a1221e466a5473a8e60e0a3afc7490ebe1d548af570d83fa5c32b29c86b2ca55c36329917911a6479435b89949fa300f401c8fd0a8f31cfca3c570b8e7a51e2b84d709007200f47e257099f5200ec7ff47a58f4a1eac18457078cae00e41c157058c9a0e0ab6fc3112dbd23d647488f50013062400481d6ae07216cb5f570190ae4a0ab7fc88326dd4e861fc93a0adfb01849e856f989ae11f4b7c9634adf702d493656f992b65b664a796d8adef3bbc1788f42aa6b147ca9a56f581a6037ab79cf410942449ab78c48b09a15bbe015801d0141006e014801b01415bb601e88d51272057436f8464add7008401380b6ad7b1d143a8917290f75af4b75886510f639a2b75ce6110ce39bab74d6e71bba217c6e856e790c221dc43c8e64ad7b5af46e955378a3e54dab72c70909fd5b8e04b81f0adc307340e2806503315b7e8f889cd28d2187416256dd90d621544348e64842f16b434b8927042e1fc20f4c09703d15b6eb6d90d50e86433ab6dc74b0e8a4572b6cc45d09d95ae64e58500ad03191c33c84a30e9e1a7260dc64b237e305e232893911c1246e32c9680912716ec48d4373983a224c1b98c16982704244e39311029130362fb80fd2309224e4498c130b4e2174b5c8967183617c4440898924e61644606869711e23024402872f0296301c1ea834524355ae606e83c30d15224e39b93fd1126306c4438a3f2d722d42449d3fd1102251c0a9889316a15ae69fe885d0e6e16d440987ff110e5ae460686972a421cbc6048c07068a0f9490d56b98dfe150cb5c56d78d9a07baa63c3cb298d13fe4ac861709fd5b561fb8351088910b692c8145085a08c2b17c61712b21c4cb178848ada7016411c8188ada31f6418d41eb8d9a07aab67c5f910160efc42042ad855a1c843c956cd82124692ae7d5cf17b530461f0935089ff140427f85852559140e42789cb0a05303e250846483a702340e9473387121cca1b9c5b5181e17cc1b9921f23ea21f42db8c0d26de304c22e8079182217a418f437386e6304c9fe88832d87054c4a34373983616d43db96c3128e220c9d1936f0c223034608851908ba592c03c847d06e55b0e60d88550f6e169c0c68c0905fa5b0c60356cb880a054c5a892592cc246ec20156c98d9e07b299ad335060959d62f385ad0fa621a494389f12b8227dc3a79674ad875894520cf2706f528fe5208a3f0f7d5ae660784eb1821) (ReplayFast.packedGroup 6 0x5ed46324099a656214c9fe809926324c5c2f9861105921f8c6448c7f0a8e4f5c64b807910d254e49758c9c8fc7026499588530be6183c2c8931910c2251c3f1936f08925ea23f1d31910c2251c42a885d2656214c2f9860f0b223254224c3cb2b050b2698c932b16d22d7442e854716c5026698c932b0c020b2442993170be6112404c97a716d2215443087d310ba2d9c4a397bf16c60f2cafe844505661e1c1ea8a3f10821ff49494449a65617cc429972881334cac42993fd00f211f42fe93190b6230544ae895f129227e425584a90fda1f9c3f1869701325eacbd18557128e2504397810317210266995885327fa4c642d882c901321174644885510c2321c4a382bb2bf9026699588530be6183c2c8814b07aa05242c584f52632112463a885127c21ff463980992a45305623e8853265617cc30785910c02052c0a480a309fa140426b8449182a28fc1fc97a4982b13d460a870d192d112698c932b0c020b244298c7510c21c4c4a38449147d5e96bd28946af5b1f9c98657a796b64cac2df931910a6262463a885518e54f5ebd6931999364cac30088532632481c08496e902963264bd385190ffe215c4a3872f18e2324c1fc8c2f2746151c51f93d718c54c665b2815316ca4cac4298c9b128e4c646498857193217c4bdf92730a32318c03c8c9b10a64cac42b8c99131216444788c41100a1804164872f02960524afe8c2f07aa0fe405182910fb25f0c51f5319a656214c9d18c632656180442982c9128e112451f8c71193614cc98c859111e2310440285f30e5e4dbc61793d7a7ae31eabe1c70b019a214430b88b2809f013c94b812ea6334c6499557c1984e0d145ae57bfa656214c308579f84c207a2998c4c90aa54cae995933088930acc1fc8448a6574cacbcf8946af7b0fa41f28c08a6570b2442983c508960aec99557bb82aa2d4ab6ac3c52da9303e01b8c0eabdb0aecaf657b9a05e3df41229052809f013c23957b7a746325abdad3a319295ece61883e5188550ce16f9432af63151497d5583ab065ebe0238144863f117418f57ad98ea217463757ab9912217464157a998fe215463e428f851e04a2bd2d7a52f455e9ebd3885b10c23262bd3cc9b10da3272bd2c87710ca326abd1cc9310c2325a998d3312f46324442a8c8eaf4721ac42f8c9ca66332349988c98a6574cac64d8c8d10c6324a995d7a310ea4caabd1cc8b10be325abd0c5f30c215e7ebcf8c9b10f23242bcfc86110ce3232164c35b128e0d7c164890f82a62d92164c94710c205860a98b68802305840ed88ef121e264c00882c8af3b1afc3b786f8af37334468288671a215e6632f92e4af2f19e402c824521055e56091803300f55e4e339869d133647c412391bea87719e434e943b1be95e464bc8718af1f0d8c16b543d8cf2128401b8651183646fc36f943c883f00ec20f56df81a65b7aa1fc67900b250fabc6c4bd2d960222a6ec4a1006a194c232925d11b65372bc5c6570942537446c88dd23ee25ec3dd861d0d3d5e2602584751eb247e2037c78100dd5e1e98b85529237246c4ce57858cf2420abc1c04526291a6632487e70d314eee34f93bb00f555ce07e9572af0318dc37e577f89260222bbec6fb0df217e4404917cae4315a401d889f81a61e7c44f4e338de25c826c2d77d1b0a39f47194d85902621b4bbf8e1f2efa05646c28e26aeff5df4bbf8e271026101454d927126055dfe0ab8bdb2def16ec07996f7046136162df80f12cc208c47198d851c62169c3db965707da274cb1283531a895df60a98bdaaef716f493892e0ae671964233931b02b9538e01f8088a98b4a242cf44ef8dc213baa43c47d0a4e1402947c713251d507e402884ca6e3135ca4352ad81224dfa27fc4ff282d172629587132e82213c2e4941e8a47217c2d685230b8e50ac4ac895f130227e430285c92a01171e2d687d30b96171c4f845038e2611f426b8502a5470524012802b2c2e544c05b4d65ae4a16fc90f81090292153408580ad08223592933c7b70fa6499a8c2c9f9116a03326b2c109029202b42df868b02620f4c7a944fba8421c4c4c089590c2e4ab427d4d6390a64ff26b0d241104935661a390f89aa722043084d4b8bea177a69fc5b10f6e4dc268ec45d2cf530b643383e12b6d2e4668e8d630bf20f4461684d5172134a607e8f049a3b2a646948813185a2e4454d81591ab130b654c81531a512a6e443931695335dec5c88a9902aa356254ccd3f15362a646168cab87865cca616cd6515362a6469a8d1d100a3584ac285f307f232ac61692732a36214c6a584d70a425d0269ac3b107e65cca616c5f3230a34d4bbd8b911ac2359406e977d0b22044c20689b52546214c6b187ff185a30346a94c2d80f214cc1ba94e30d1e5314616577d81ba5dec5c880790a6635942ff8d610b6a561454c8a9b11e205240a58d1d07aa0fe44028cab2526352c05680b301fe354c22e924b06ea25944b58617236e540425487e70fda161c24a577b95322a6cbbd87bf1ab15dee3008d3f080a359407893bd1ac621644ed8d60885b03cc2fb85bb08595de6829843720f95dde1f38713100a2142607c64b181d002633d86b9048e00224cad1f123ca37d430d8994aeeb41d481f82451f25420e0c4943b0d353e767738f9c9f3721843e9884e9dcf3b9c2508f9a9e23420c2508f10aee7))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc4fa83ed0bd659bc4fb89490d46248440285a50aae180420288251046193c36a87b5011e04ec09e8149014601d41bc816300ee004c25584ad08a2120423f845e8027101400988cf02b501de29f89f9116a27d435185a50ea2033403984a12c0604c203ac1d711e623440ad4013917a169403a807701be004c227856c811f14fc4fc89bf12be27dc4a489f5124220142ff837f12860df4229808f03ae23bc479899309ba11fc388869318fb4bdc8ff4a6f981a13ac63183f707f233f46538a7114de340c6438c7d0f7e2dda643c85d19fd31f63ec921913ee254cb9a8cfe89d7318c1f983f707f20f5464f8cc5197e1f6463e8853086a22046618cc1250a27dc4a984eb196a1a5c2d887a30fe22db43db810901ee32ea275ccb70db617b4ae087b719761bfc2758543197131f61f983f707f2327c6628c63197e4ff465d840d0fb216fc2de8b6d198232d442e89d9196d0a3e2d2828f249531ee78c8c79817e3b8a631c35b18c531de6788ced19ce59cc6774c6398c6220c2f9840d0b2231cc1e195829123024444893d098e70f1c9904c6f88fa117426b967b242a13f2634c5e92df1318e1f983f918c632f4660939118d205542168b6c98d30fe41f98cc507ee0f546348c6787f20fcc9de80f118cd31a665d85e3198216b464f87d919861ffc0aa967324ce27c45b680dd067e14f411885c11969318e1fb83f918c610b41e180f118260d7473e82b92e5931961fc8d0b07ee32a43ec842d19f644441ea83c301e2304c1ae8e7d028a08c4a748d090bc2170467488530f6e337422e85332c16592a07bc0f723a9318e1e183f707f20f546318c6118b605545c08b7f16fa15c440285e70b5a31a2630c3f707f20f546548d0b1a0e2de46308d0898c721fc1fc8c63222224c2631cc6307ee0fe41ea8c0d18ca20143ec815516fa2ddc2d6885f0bc631a64f8853716e5319e0aa8b6c98cb05545b54c6387f205545c04c618b6a0d1442a9267181a33ea4e7cc0d19b516262ff885d195a33846768cf719fe040c3ec847d139e155c2c44c5d90be21d46884c5b98b6217c4358d1698b7345442c8d1298b32154933499982be19ec4cc4c4398863efc0928eec9887048408f8f2a98630eb49e4452990160fcc1d9814d088a0e4c1ca9433279113fe294870909fd298e1f495b6940b27e44af8c468ff726d4281c59111e10b2634b921a82c329440b082c91cfa22044a3887d02a6298c052809916ca2da45b185b107be0a9434b8c230ff6486c1b98b5d100a02d49348b548593294428182c9128d140e9038a0502a62d940a9850316d1298e1a0834316c9281690385f10c1e16440a98a09140a052405580b103b105860b08a5114c6251c0a98e7d16a5298e52882c98be20f14164416194c630c48dd816094c7544c53149e588fa149438489e528512d6603c831f8bd20c7a531ca5114c62d645b280a514c2297c2498d6496b32d64618c72f128d2d663008a3f0a0621f48dd8b6318460292281d3170c0228fc1f084050be2026414c850316c60af438590dd0e62308cb1c8b58984714fc52d4503a62e1f4c2f8809923ea2d64b1d8b5d16b6029c2814b678d921cd2532c7d3068e577c7cd4a5b87c25c9a528ca5b186229445b38a638e5e5b0a52dca5116ce040c5328a630132296c64780a5193216c41a2815300f2251c2f98d35078632746218145243203749504a5b94a205545b34a5194a2304c4a34a51949a0564647435786ae4b0a526c5bf149704249824a078b7e220c20645878c2e2564384852d2a0516063ff85ed0db614e42c040a58b0e555c0524a0380fa4f424f0d27115351b5e08495248b0f292c52680a50b0e1efc4a3458798c6029463387d32e4a14642f985bf0c0202642c38c61243e151c62c8c6518b61ffc26b9741021228fcab5952518ba063461b4587880a029439b8e7d1535160626b87092e7a4c22052c0a518462d62224c0b524d102962248a5118462d6c2de8947013217cca8d8b5d054a02945b3973f16d1029615285f30c1a14645018a0716b6180404c8b6516d21f4c3848a5b13ee27e44a988eb12be26fc9db89e10eca544405180a7014a161c2c084830d2a1b5c0a4814d022a0f545a983432c4a5b44a87831898471124b614a5d84de09b40a64a5b813221244278c11100a0f541ef8a3f2a2e544c60f4a53a47646fa528c44924e2251c0a98b6288931124b9b85bd136a02642f9872f14a2546c6388c2516b631cc63a8c6f18d216d41a287ff0e124f7c3d887b72a2a31aa528c5bd136a180404c85f324e21cbca8d860d0a32294464e8a6314ca326464a8c7d0fa634d426b8c432f662014a9b9741014628fc1fc814c94a31cbc300809914a2325c63c8c9314b62974ac287ff09ae5d0451f83f9195529462f6872f01321b6c5288c9b185e31ec3ff87d926152946397809914a22da461987d7068a30349628c8894a31cbc04c8c1514a2294c5ae97c1184e34d42da8c3907ca499c6068c76982b1f4c3ff94ec927b17b498547e386a20eb449e444996b2318c2f98a4b149a02643978d3518ce308c61b921913ee254c8c38c0d078631743db8c65059326d42c895828133214c9959319059217c404c8861128e183c2c8844881334cac16485f10132214c9398c668593026498c932b10a60b2464e8c6710d25eda164d31901324cac429885510ba) (q (ReplayFast.packedGroup 6 0x468a1e0c3c129a11c6e26e8639005618cc012807707f2029c3898735016e06647c28f8b06223dd226dc1090056009426d4711a82a2c7a381c5f326711af60158025022a544c281c0b70291137626e8acb0a06054c51245038a062c54327c5bf02124a8a2fdc3ed2cad140e26e8159159513762818b1b0bf2137428194cd1635140e327833f0a062c6458985fb162a2bec58e86938f6e179c43585ad26ed140e26e850329f1193e26e95210bf62c5458c84dd0762179c43585ad15f6193c58e87ff0fa65bbc29b82b91b3627c2327c5fb162a2c6457d8b130f6e204c31e862b0f9a18e458b86f50a6a1b6c2a791608bf7204c26e8b1908aa18f431583b10be64e6c58e80dd25161f4c42a85ef16264dacb398967067e0f5458b88830889137626e8b1b16321cbc54887d7005a18f416b85fb144a0d143498c0d16265974327469389ba2c6c58c88551639193e26e863d0e5e00b416b83c306b64cd22fdc3c308aa18f41ae941501e24cd226ec4dd162a16264408025081a13ae2c8814b02920fe49e844dd96321cbc54887d7155a17ec2d68b1d100a0f9442f884b13ea27dc4fd86a312a6232444a8c0d1626155c2f194170a324ef406e80f10ade15b4512834502061e8c4a0868f09324cdc57444dba4b20524256c3f9016d129e41886f4892f176c2cf44878ba61a02240c6b50ca61b8c8e8943488ff1b14a1b445f831e0af2229cd0b07b23642228cdc50e1a335a1bfc71b0c361c721bec37d2bd239a21bed4671bc621ac6eb43798dde563a147c6490942107a03bc3f707f2056c65683f902b634541ea83f900ee0a3c606815b18c6216497a89fb112a343467f8541282d0a3e1fc80131a0e056e00980771026056c6328c6082b7056c0098c6300ee5b741f983f707f20f542d685e7051e327c66285410fb255f2147c0770bce16b40ad8c631026004c44296dd07f2200c14785410c0a260c1f69563183a0cb61e095d6851f179c2d68c6307f20f543e9967513e21edc60696a882b7004c63180772dba0fcc1fb83f907aa3414688832d2b0a16b42f389f10a6e33aa03bcc0d0026318c1fc80771a0a343c0aa8e7d16f501de00983f900ee342c68b81551cfa2e0203bc07702b60fcc1fb83f90a8232b4431828f24323302147c9fb112a505c67f415b80ee004c1fc8d0680ef004c1f983f707f20f5442e87d300ee0a3c0ad8155195232f4888921902060d1440289f7092e486c46488eb0f621a3c1e296d10632060415f835b0396498c182415b87f2004c1f9815b18ce32f2147c5ad0b4e33ea0adc3f902b639f45bb415b87aa21748d989fb112a004c1fc815b282e3cbc5bc415b8a8214fc5bc955719b901de3e9885d1986342468088050b5a4e02009cc6307ee0fe41ea84eb0026056c14785bd136a01dc68b939719de2a0c53f8d0f195e0de4680835b06ee5b345bf437790ba46cc4fb89530b4e155c47589f913ea20142ff8103068a461c3d196d1063225043dc87b30d22017c0c488e111ce25ccaaf848709b61c0c35e83772a750de61ea815b07f2318c14785bd136a01dc6878d1710ba0fdc6578cef0dfe4ff42a18435086e1cc467c83730e1254dc5bf8345017e42aa03bcc0d00ed0dce08480f680ef056c63183f707f20f541b98b911a2229dc53c8cfd10aa169c933834500ed0dce2758803051e056c1fb83f910d20dcc6588d0319e21f5c2d385eb0f6e1b6c96f881f01ba27b44f4896d12a615ac9aa87f1230e116c19f868f2d5e2e021b9c15b10d213ac401828f07f20f5494389f50d460fb41b991c10bd61edc06e882307361a2a1b9c86919ce17cc60a951b19e50a3e0ad801318c60fe41ea8cdf19ca336442e828f19c61b6c2f695c10f6e273a147c3d509d6004c1fc8ce502b6318c66f885d236627dc475895307ee328c3ec9507110217c45b88103068a461c18c87b1057e0f1441e883f06b6575ca01975282b70fe40ad8c0d19fd056e1fc801302b6338468985bd1369056e1fc8c630bd634341fc8d1519da215c275880500260fdc1fc86db0be63384656951b0fb24c2c67b401387f2004c68a83f918c6004c6888a6f19e2023c68b9507170201e4ba69538811f21a4253401394de318c1fb83f90026023c5c88d0d10aa343ca838b7b02060d1467580792e9a0a3a047c01307f2215c42e8d13002629bc6069507136a17c42c883f910ba2df453d8a7d0b4a124c1fb858907960524ac1809d01660762009ca6f09d6318c1fb83f907aa004c5c8808f195e32b494387d31e4e01d2047c53f0b4a541c6568b6b236601e44fb8949231e3292009ca6f0b4a13ac63183f9243227dc4648013011e343ca838d0d16f6040c03c83452e9d023e1fc8c63002629e453b84eb243227dc4a98a6f1a1a1edc8c380778f7e2dea009c4eb243227dc4a987d900265cd403b83f90c0227d41f684eb14de17acb378a3f0d460f042f9814501ba492c676407793ea1a8c53783f91a2633b4ba6924a802713ac90c89f9137e27dc4a989f50d461f6453785a5181a0fe41ea801300ee1a5c4b487f1067e1ec404781092a0e509c06e924b18ed023e34b8b7f11020f1441e853f2bae1b4cb4a837280ef2df4a838d12802713ac90c89f712a61f64537807507f22df453789f50d460424009924b01ba0d74a13401380260e6c8c040758b4a1a5cb4940138b7e04241ea84eb14de) (ReplayFast.packedGroup 6 0x148c88688870f1e1e2c37f9101099644143e6849d0e22442a291c523028e42a405f8f888a47148c2078423217d148e854841321f514764368861169d140e42a8ae689f70d1c1a18a1089b700ac01295250a050dde2fe8a39164e2a84542939715ee2d3c2ab81030e2611f44a089f71f350dae084836b09b616fc1bb44db86d654240848157063213745698b3b0fa6218417e86d72c2e29d42e086930e262bbc4fc895f188e2c0a1b5c15702b6193c558415786d6055a1f8c33f245d0dae26d815b06d60fc21d6c7d7020625c21b5c3f3029a00ac01280b7055e0eb4a28415782b6055c5538afb02b6055c18c84dd021249640a483d501460dac55485231571055e294831909ba055c0ac8ae70fa6147456f85e729f216442dc8ac109f65494534451d8bea53320abc159063214740ab863d0c5653343e68601111214a45678adf0f6e209453483ff24b21ed228ec15915cd055e28e94cf02ae056456f41578a52137418c85ad1442569c4c0861702ae1644935928694430564563482589ba18e4319822d0e261cd48bb46938e260f84427415782ae14765738b110a52137418c85ad2b4e26144a994cf104a589417e8aa282af17842eb8529063216b426e87d3299e055c5638acf15be1474ad387ff1302260c4f8962f07da0f5453492952d55055ea6783190fa617842eb85290b5a13740ab8b2715fe1ffc28e95a7185a27c44c18a7107aa0fb4aaa939914ad055e18c94cf05fa585c08481571472284451083430d251c463888aec8a53532418c885f02b62ae418c885f10d6214c2948b4e962f11642ae85f129952c563848865109d2c4e0a98a308b03215c2c04afb82ae2852574ca6d08ba29aa55bc0791a391f8e2f284d70ffe4ba22c4c7090fb221221f8c15514290dde17e96168633056c55b831906ee028c9df437782b62adc18c858907e20ddc5a594cf0c7a18aca7587cd0be61f8c54f87d9168e13740a58591081a18344418519167e1c24b8f89f912be4edc58445898632056c55b802b004a02dc9df4319863228d40a98ada86ef0c6451a815516650c660ad8ab70056009497986d7016d056e0ad8377063216240ad8ae906ef2ccc1bb815514692ba62f9836314ef18e431e8a7695971edc58f4a998fa62a0a548c80507ca27c2541c5ad100a217cac84a7f8e5e29fa4a1c855167520b651487b71471209659587b7169d1c6e59187b716811c463db8af689d741cc82a82011fb9056e18c83630aba00940ad85f3095b539427589b482b70ddc18c835b0e5e12b4b0b8363005a18f416b802b004a0f0c0ad81472bba02da0adc72f09ba05341ea815b0e2214ac35e85c990be1722388ca970e362cea35ec155147917263e985c70b9112b618c802b004a16440a484ad029517be2fc92c086ef136c18cc3770e22250c0a98319145a0dae35e8a9886331c442f992731522221c31c86330e5616f4306851910a60ddc0a98a8309ba17f422a86bd14fe4ce49518825142228f4510937514621ff408085ef06860f5ca5d87090b0e135c1528a2913ea27dc49689bb0eca54ec475882d06d60c62556d2bb02512a4635e871106ee250c5488a998b8229fa548c7b912410cde41c833726a92a0e1bb8a8302b22cca541ca830c9e28d2541c15306ed2096206882926711c461bb8711104a58540ac94010c7a190431586390c662cbca6084dd16761cac446870922dd29fe0849616905b21dc416882b105244ec8a087510fd610aa412c71106ee20943278a6f82a628d2412c9cf09ba21dc3278a6f29761c244fb89f91292257c4df8153104a2872537c1531479273e0a9864f14611c461bb8711139e17cc1b186390c7a29bc43e8a7790224ce2537c4dd02a64c5c23e8a21146a28f429384d7297627e44af840d09fa16446104a2587b645ea4ffc2c72e05273e388837702a6193c50e471186ee1c440ac8aee928b41f485e81f9227d1c46388894382b20dda388c711160524860a98a2c8e232ccc26e847d06ee115428d854b12421c442508943014e02ec53a82b12185250e26e84d71666250cb1a471189ba2ccc2a5851b1242115400e802b004a1c44044800514ea02dc0538ee68e23146c23e89450b6211544ae89490952117438849458212146c8f949218a3616c423e89cf0956251430b8920939f01cc03c97591459250e4af89f9124352ec59d48d187aa4962467c7b7159d208ea5c82ff0bdd0dde4118376917b0554569437789ba2b5c2968adb08aa2b9c402885d0e1250a44fd889506ee2b4ca0b88ce86ef2b5c2f984dd15b62b9c42e8709100a50a44fb894913f2257c4df882515824ce4bbd86bd151e0ddc56348258a5a16c434b847d18f90dde1f2885d0fa6201429689ff08aa113426b92d72a6e5d0456080a324e6052441481090bde28641bb8ace90472b6c1b184dd0aba208c3dc85f3158216c429396ef29ca1bc41e9921f10fa2b1c41e85b70f622b3ca5f930c90472b6c57387d306c6115431c802b15a614ac2d694c9117a07bc4128ac11046178c467cacf282a1ed245ec5ad0a561f4c40282b7158e135c2f295a72e8227c44c08a6907aa0f944ac8a8f022a053c051942b28962b02412d1890f69208e40289f1284213ec1ea83e5130229a454786170562063c91288488f73115422b85bd0a925a82140c281016d1ed60aa8a188f671cbc54c471d8b46))) (q (ReplayFast.packedGroup 6 0x16404488c31d06124c3518c8708ca56c423344db8832136a64fc55f0aba0164a39818b1d5e19c49914c9d903a294262ac8dd12f6236c455855b009632747548c551d56508cb898e77092600d402b812500f53276025855b234e3aacae284730cf23ac424987eb0d3d31562ad94af1d5a012c33c874f0d3a1a6c24987eb18aa3ac264ac55b192a156c64cc6590ca63a9ca578eac992b0e0c0b8803d00723a9c74494af18ee04fc7514c938eea0af2647ce77190f00fc2ae8561012259b263ecc771d2a07fc7464c77840e07ec7564c678b16177a632c67b28ae318e8e2871898c35b7c45449cf8ce600d425189ce988f29e46dc4c2d8c4a189c3964c1d8a7a15046f54c1b8ab656721bec37d14fa217c42a8dd4982b16947ab4c1195d239bc4388e7295d3216c4328e6c892f0c941938496951314e42a08de8950b117472e4a7d86fa219c430885b1ccd29e66c28e3094eb19ecba24a7189264c520eac6b9048e0752536c15d0e064482535c6b9048e51bc8e381d6871b0e342ef4a6985320a946824a0d941a434c3a690d6941b1cec3a090d08027004c53a46218bce16b43108aa893b31edcb25401382ae115c22c80130a8e143c3808a890c5658f437f8a7d150a29c43e988551552169c3db85eb13ea27dc35189530ad61fc4347933b15d1212e03c8f4a8027055c53a845708b218e4319872d0a1e150c5358013141a29b45448a7914fa21743e989d929d629c2009ca75109629a400992589097055c53a845708b218e4319872d0a1e150c5358a6d0a322a2453c84550c7a18ac4328153141a17cc98b941510964ce453889f508ba17a42d286a30ada4b7406e86db2a8652aa425c1090b7e553c3e785f324b24ce41ea87fd10952c9e2508f5494eb29d45938155141a2d3e03b9258964f29d40ac8a68963b05e41154b1b96362b5c14e8a6896370a9414c8a7887570eac8bc43a786960e9c186978e85030244286806b05012c663238673134e4aa434e4b178ef64ee2588c03718352c3632c96ec952721545494a8f853a2a3a46fc5eb11bd1fd601e87f4826317b40984afb8caa5c82565c03d2e65171e42f85c695730ec4b9c4ab58ca25c42558c86518212ab63ad96bc8e3b179438e469383f21a4a555c4df2e8d107e32a841e95532154952473384f21cca04dc09b2c6d2a8e04d96c893cf0a6414a8946921b16c4486453b8a76279a550c5a726f92a4e2f69294951f029cab24a8b8a3e477a46fc5a711bd270643489c094cb14e4aa64a4f8a7257ea520c87529fd28a6053956694432154ae04a1590ba54da4e5c5f127610cf64e59486832f065c19e4a11882a4842500c64d0072273e9e692649287048c03d48258bee47e23fac6592ea91ee603b84028f6b012ca5793d926291c0e32991788d2708cc04694828c9f3fec7fa87e71ff115f62ef85598b2e052a294d3fb17e614e45e9452383d2053228ec653286913ee08f8fba826314849b840838b82020c09844dd84f6510226dc121069112b648282a6890721c41f092b2889b0aa4b3b43bb95962cda1dac17925d90dde8ae91630e7245921b5c8532bad0c6652c82bf8de25b3a0adc5f110160ef49d8415786320dac0ad82bf142a0ddc553834702ae2ac42f993390ffa16d426e84550aba115c55c94e510c20ed42c88101022a103490f8a8b2a862ad41ef861501ba1c2490d89f714ca1a3c4648aad15510ed60ad82bf06ee2a9c18c8ab910c215740ab8ab10be6539426e814b02920f5405183b510fa2ad4a9b8aaa876b056c0ab82bf156217cc2ae94e506320dac50a8377154e0d1c55c886126721ff40a583d52a0227dc4a985b50fa61fd43d883d1243600740159273107a2aa49bf8697139d0dde0ad8157057e2ac42f9855d004a12b215fc36b02ae0c641bb8a2d299e2cdc1da872f11e22a5c2c887d7068a53e458f82bf01ba250c9b542bf82ae0ddc18c94cf076a23c42c894f9163e1cbc54b83b107e6101459b836b145a28040ad84dd089a4e6c8e58b03057e2cec42a87b7068a16d49f0870f0ffe17ac2ab87d70bfa4d5446f89d113a611841d683ed090605dc94a855924fd0ed61bb8157299e2cdc18c836b145a16d4569970f068e0bf454b87d7076a136c58f83bb26a9136ea678b3708aa17dc2be87b12c4a0eee5208b3a876b28b454b87d715a60d1cb878b3701ba4dac07e8b1e86ef0bf458b836b0632137426d859106ee17cc206870329f2183442987fd0a32221c9df939b014603741da8aa1169e2d04384858913f2257c9db8b0c876b0ed427d83bb147a259c51444fb9546259c54943bb8fae0d149b58b2b182a2bfa1dad58517221c6c5918a31068a17ac977437786ee137418c836b09b6164458b85fd08aa18f43158025081a1ee4a7c885311062b043e68acf14322b7c54794bf29c61edc9228f4e86ef0dac58b840509b616441bb92e1081a1ee400e8633004a0ed42f9860d0f120224b2182f3038e5bbc0cc87832ced0dde18c836b09f62c5c20284dd09b61644294852306ee103444383b58f1e49ba1bbcb170a3a10141bb8887076a293a1bbd4eb162e007401585f30c1a152405088350a3a59341dd80dd214a0f541ff837702a6284451e9671145114a628e86390c561bd429486fd076a1e0c93743b5876a54fa294c7850f0e184a291c319162e1474202859108aa18f422b862b21fa) (q (ReplayFast.packedGroup 6 0x3aac07a8ead0ca6038c0f980531d42174c2c58eb30c161dec7579455134e3a8c40b82e288e3174c2c5878b0f1a182a21dc0e303e649921a7c67d069d0e9e1118eac8673238416cc8d52e0904de5298382824f156c09340e385b20ce432b80e300a63a842388e77006a06f4755843b070623744bd813700a63a8407181a31d3206f475584711cee0ce432b80350706234c8f891bf045a0e9c15e41378e6e04da238c0e300a606ec750446582b2251a21dc679085f068c74c42d9874e3acc21d82d906fb0df453e95e91ba50b662178ea31d660ce43d880e300a63a842ed855b0ba6204c41d84650e6e1dbc3c387811d5e3aa475586730fce0b6474f947123ee268434c8493093a11c4753446588763acc1d3887a8877174c2c5860e88731284588442f9d6602641d383390f62038c2ed85d30736206463b883f085e03d492f442f8bb6174c1cd883f1d6610841be8dde874f0ce43d880e300a63a842ed85d30b1610cc21f84391d4a0e54759883f0c1e3a8c40c855f0ac20d4416b8e9f06ca365a19cceb100a63a842e992c081eb174c2c587852685038e0298ea11d3a03d407182e385e23ac2071ce9d05c6080c756855b295e3a9c10f865701ea014c750838311b222fc16c82ef1d3e3a24069856901c50b8e74e80f50cae014c750817111b222fc1778e8900720b8c16c8e9e85c73a841778e8901323acc21d894702a65bd207acea30402014c750835b083a251a029c0531d3203d419c82e2869f157c2ae865b26450ce674e816706723a0c0628c8e867302ec0d68e7685c703d474e80531d32059c17183811ced087e2ad803d043d0b8e07a833f02da01cc0e6421fa95e3a9a07ac0531d32059c2af855d01ea3abc34381a51cee00d41718405043e1afc32186450cb6198c1c18eab1d6223643f5891d024a0d3a10fc0531d32069c10f80531d32069473b803505c63a8c63b926511b247dc492891d1d5a10142af85611d560ce4753842f1d621fac40e9471074e3a7a217c55b2b890ce60298e9901ea3abc0d28e77006a087c7518c7724ca236c92e8ead156a10ba171c21f1d4610640298e9901ea3abc0d28e770d0e059c2af855d0b26162c17186bf0c86196c33186651d563ac475384d10fd612846d342e380a63a6407a8eaf034a39dc10f8ea318ee3ab40d38eab05c60ce43a7842f9d520a042aa433980a63a640d28e77006a499446e88a10ca6156430d86e285c7164c10f8ea318ee251c0298e9901ea3abc0d28e7705c61de40d38eab006a499446d925d1d5a156c2c5881d1d620ce4ae28ea709a212846d243398ab61b6c60795c51d4d0b8e7568ea30bb6174c75988411036069c15b92751d5503d610f8ea300a63a6407a81a71d560b8c759841b0fda1d0473782bb1bc10b8e0298e990e020b8c0d38eab0ce606942ac87391d5a0ce42c985d90a1e10bc1118c18885f176c2ec85d308c90b8e0298e99034a069c73b8eab006a1934339970511ba25ec21782e31d6510be0298e99034e3aac0d28e77006a5c1446e897b0c9a03d419c821f1d46176c2ec85d3083210bc232c4370af910be3398cd71b8a1c346ee81378d3a1e3c2518ea881eb03d43808339043e3a8c0298e99067e17642c985970b1610bc75984650a1e1e3c20c81a51cee04dc0928b6f0e162eda232c0f500a63a642328eab0ce618744578709034a1566326855b0ab122be19c821f1d461064665461d88ca3aac339864d00a63a642ad870b034a156673b80352e0a23744bd869b0d3a1fac24984a11d624a34753446580a6069c74c442f843e3a8c20d885300a63a642e9858b034e3aac307864d0fda19cc3a0869b1ba626840aa891d069d03d60298e99085e3a9421b8eb3034e3aac32687ed0ce61d0434d899d034a235407a8e76885f165c9354339855e087c75180531d3209942ed83950abe158419c818f05ad0ce67528407067e16542cb8e9f06720d941878d18843f04fc19f80531d321194aa38e890242069473b8559085e087c0d38eab018e3aa460c8eb3084e1fb45dc442f8b2e10bc0a5455984ce155605c8e8288cb3a7423284db818a39da232ce9d00a63a640b38381990e02fc74141278926128497c8ea680a7156c64c8c9511b622ac46c89250ab2157c2b0858b18aa3a9c01e8053061a0c4474f816b05ae0d8c1c08ea300be321c73b8057024e09ac20c8125018e01ec754849309423aac3c683a503e631dc15e86fb086e26242a9412780a60c4474f816b00be321c08ece77018a3a7202fc5970291014e64a88d3139a47c42ac833f02da014c751805f023a049c73b805728d2061433d8eaf08ca3a0c11c84da88cb119426dce9d085e087c649446588ca14343b9873088cb39dc160c0c91d51049e08e81bf1d3a049c0c381850c3a002c02c82c51d063a7c0b58c86824f08e411d8e831d5e01849e8850d01963aa208ec22d030e061433d80591d5e0a0c741405f830216542cb8eab0cf249eca3481870016016473b822d1d06321c0b595451d3e0b040e28363085e100a029cc9518aa3a9c01e88d9123a234c8f8833f0736106426d834b06923a2408c8125024e04740238e7700be3a7410088af08ca014c755446590260e6c0b6855f08ca3ac4181881d02d63ab4643865b193e3a0a232c65d2515017e02981bf1d55014e46d925d11a647c419f8e750aaa49ec3f2805300be) (ReplayFast.packedGroup 6 0x15049bc4c0fa3c64a0a253c783094d1ebe16887ae9623029c9474ae9910e184253ed71f23c61d82529c5eb0ffe216c1a387d30f6e48cc9aa49dfa0d641b43f39066939b17e41dc49b1822a100462649a1a5124b540ec498bac7e489c927494384f601842868919812e02da457c50d0a9922a6312948e913737f422e8e4e9077012c4124325864a167a3fbc7f710ee21a466a47f799a621c468945cf8b9a173c6b084f08b5f16bc3fb85a30b522fd22aec86f0ab91bde115896f01311a667998f0d06e23c9232ac6792441188e79f8f41102e3cea2cad11b0b2a439230ec16702d20a1a2cac37120f9157629a972f274908a6114881e8ab3016433c8239210515564c5904689b70914126904288e3199c9e943ab8db653f4a79438187fe31320f4c27703d10d3e08f80e485f709cc0f442f9861620c4b1042c19bba376c42a8dd881eb08ec07a4237897a4a5a112c86115d1047611d811c843f24744724187846e51b20b1c50d0eee5c5209ac76d284904ae33986490fd6480a093c68704fe066208ec31101eb19ec0c340e3846a518a029c0531d1a03d40718e9d02ca0e0207ac11d00a63a3407a82ed1d4103d60938eab1cee014c746811d067e0be474481230b16165c09a855b05f63ac43f58bed0ad23a9c07a91ea824f014c7468e7701c63a7419f811d0b2a165c2c5822505f206841708e89026a3a6419d8e9f02465b7c188891916a60a7c1a4411d80a63a340bc80531d1a4bc417f8eb105ce3a7c3cf82f31d423a8c0718e9d02ca156c095821f295e3a9c32a811d0742049c64381b9033e3a0c7558e9908761fac470898f0f75049e0298e8d25e20bcc75082ff1d6239dc0b18eab01ea1fac09380f1024a2f220b1c5db0ba6014c74692f105fe0b0441f8eb10ab6087ca578ea70caa113c1738e9f0f3e058c0718e9d02ca06841a7877d1d323abc33d82e311c225cc35991d28583014c74692f105fe3ac42ad821f295e3a9c32a844f02f60b9c74f879f02c60bcc75080e31d3a059416087eb0fd23aac75981a1069e1df474c8eaf0dee19ec17186b313610b060958ea3023a0e840298e8d25e20bcc75080f1024a300208ec0e31d3a136c0298e8d25e20bcc0dc819f0239087e0298e8d25e20bfc7588ea301c63a742ed85d31d5a210c1028c9c825704ac0298e8d25e20bfc75882e71d3e1e7c1798ea10bb60e5c0718e9d02ca16542cb85d3043e06e40d089df1cee3a64188920d1a42226c42188e5069e0b8c757421f80a63a3497882f31d420bfc10f8eb08257014c74692f105e63a8417f8eb10256087e75587eb00a63a3497882f31d42176c17383971d3e16542cb80f1174e049473b819f1d320cec1888d1e8257014c74692f105fe3ac42ad8ea3103a3ab4a578ea70caa113c33388191d66204c1738e9f0f3e058c1798ea102ca06841a7877d1d323abc37b920d0cf61acc311411d9d563a6475080531d1a16542cb82ff05ce3ac474f833b0fd60c4461740f58ab6164c2c5893709a1038e0718e7700a63a3407a82ff1d1200cc0cd81af03663a647508eab00ae19e408e8ea70942250c45491f103160c441748e9e823b015c0298e8d05fe3a24019855b23d6124c174894318c23a7a07ac0e300a63a342ad8eb101ea066c0d781b31d323a8475586490fd624dc75586791cee015c0298e8d1d4e128434f899b23e2062c18882e71d3d03d60298e8d01ea06bc75040f581c639dc744803300a63a342ad8123033606cc74c8eab00ae19e432487eb2d3a3a9c8f584932775038e02981b11d19014e0298ea101ea06ec08e8e8900a63a8407a80410256156c17b8eb105de3a8c1608eab0c9a038c0f9816d0b26162c74e822b043e52bc20e83ab1026206475984711d064ae464393f90c5a18ec2a8c7830de911c605f8e9c887719e4b69411d823a3ac406e80531d420bc4978442f808a52b208ec0e303e600e41608eab0c9a45e407a80531d420474753842f1d3206ec1608eab0cf203d402288dd12f6234c8f8855b1d3a5b4c741843b08ee124c25e83a70eba3aa221dc62d190d10be2ae856101ea01140b38065005e027407143a78c9a19e434e411d81c607cc01c82c11d5619348bc88db24ba234c8f880f500a63a842b4841f092606ec0d48e9d1d3219e4b698e832752038c0f9803905823aac326917911b222fc08e42c181ea014c0e08ea0823b046407240f5823a3a740298ea1037a39dc75581271d5639dc01a843b11ba25ec326811d1d3a038c1608ea901ea3abc339869d0e720e9a160ce77006a10ec46e897b023a3a7407180531d42088c7569681085d03d673b8555023a3a743bd80f52771047673b82c11cee047405d8e82823b39dc08e81271d5611c43b9849301ea14342a844719cee047409384711d55047673b80bb1d0603d408e8eab0ab2182e3b993b88ab33aac73b8471806a10ec46991f100a63a842388eae823b00d421d80bb1d0623744bd88d323e21934a2d8eaf05023a6433c91bf053a1a7207ac0f5023911c617181ab1d310b8e11d946e81eb39dc01a80e300a63a840de81a308763aac74c88dd0cf225ec07a8ea92d020e9a07ac035087623744bd864d01ea038c1118ead024e176c2ec85d30d3a1ce405c8eaf1d061434b8a857c81eb00d439b80f51d5a194c2388eab08762374450897b05c61de43c78eaf1d5219cca3242e388e2)))) (q (q (ReplayFast.packedGroup 6 0xb563ed82d524a141b61e4887f29a141ae3898521014e54ca514ca29173d3fee21a843721451ebe0bc82b7038d15568a185551f311eae3d587ae9ff311748c143bd877a1bc48ca4ff58d72015c33d82470312471438b4fe18b4e1014735837d1fc13fbe3f590b49fc31edc4524fd5ac0243fa25ac4b50d6127961a38aa08a4b149434b89e497070d0c5c14fbf8e42064c1444ab18b4e1edc70e48a586862294b1246d18a5a1a5c36843e18cb20e0a14dc29b15620f8491449e58e121d944dd89590c2e27927d9c29b15621c2c8ed4b198e722c6219bc5eb066d386670c975e9f6319ecba144e38bb2138a435c50f27b918864358620907317ac41c4c598b4e31627cdc8732d750e6622b83989f1700d491547af901a1eba55ac03715693e2602591a6955715145554f878bd25b627c2c09d2ef93dd63bd971a9d4b0e4406a490d8a7e243219bc86d066d246e01c891a89c7175427143ad8b6a0eb2229cea508a501d64348074907321b441c4d3f8c9a50fa28dc51b1a7d224e0b4976a81ef224c17880f69acb48f4269405d80ba35927a7c4f71d53094c6324381a5120e0238fc2cf2425137e4338d9883c71c7c0f184de8a17142c2cf4cdd89ae3d3a1ccc62b0c7a3aa2176c39905da1aac66e47fb88ae11643fd4f5783a232327aad0f520ca09347c34f4f8a364a6a793c2750e690e061ff8399070128163898a0528593bae2ad967923d13b9ea0e86f69d6714440ab4daf8db636ba758cd911a1607446484c6f82ce05a41424c4f8b4a146c63745fd8bfa313a757c42521d53ab62e0935e9d570f7c1ed8d1a9d531c8422c934902ad3a9e14893569d4b0f841ed8cbc879f0f3ca5e4c618a5a1c242c38c609d47599cb1c4ea187fe4db270fc2c3249538769bd856e90e751aca46887310b6399270dc9eb11f6082270cc2a52eb9383623e851b246d347e7068d1f07ba330270bc665099d38361ec83d71959231e7be88c720a5379e81f874d208136be29a87629b074c4c059802e82b7204c0ad81609aa71c4c2909531155134ee2938dba938739444308e548da311f44e144df89be1b42673c6df14a1324e4de9282927b1f4c36d87ff10ae24f2635c9bd0ec52f466358bd11c6e1c2c6794c6ba756396a5e8c7130e1233f2531c7d914c52caeabb854e889b0774145872508990cf6bbb8713014e0cf2594d0f304063fca4e1c29d13852bfe1f388a695fb14fcaf045c996562ca401743c58b920f1442f8dca9507218c4ea4881a94634723fdc51702ad172643383c485db072c0e382ed28f50f2e1ad95dc878b373c43c8e5e86bb0d746d783c502b2385a1aec7fb1b06387c1e28e1711022f443978b4f1a761f641e58e1d0bce386c541853d1bce0d74b6643cb91022f4492c83d525e62d3c0848e1f078a385c57f8afd277a0f2c2fc9583013a10440598e0d0a56172470d4881878a055470b47fb878a385c3fd83c51c2e54240aa8bd08ff705646d743c5878a214c57f8afd1c3e1fec6d78e1b0fa617cc3df872f1a6a2f4469d8d830b6a0d14081921907ca4d8c4fb868f119223ac1e1831b06b605140c080dd01aa04a421b95fe8ff7054c5268bd0878b0f143fd8dae878b4c5c5e888811c320f1470e8e1f10ae31ac3098e1b0b2216f44788de70e5e360c34b93631a7531ae4408c6b19ce01dc0a680b5192531ae28c88811c320f1470e8e1f10ae1c2c6a993bf1b064cb44fc89bf06b6209c6358e9f856a53a26a9c8811c32387c385822d078a387442b97191aa6360c17e83f31a760fa48a64d53910238641e28e1d1c3e215c385822d2e324c5c5e883e7229a0fdc69d835b221e0d1470d488191020f1470e8e1f10aa386a440c3c51c3a2bfc57e93a31bce1fec6d78e1f0ffe17cc206872f1a6a4dbc30885911a76360c706851902960f9423e8b1100ed1fee0a9931717a10f1670d8e7d17a23a844408e9f1c3247d46f3887d1c3e1f4c2f887fb1aa65bfc6c185191c1a11f41e2952719ce5ddc38980a72d71220673e8bd1068e0d146d78d3b11025b5274fce1f10ba1f4c73e8bd11d3e379c2de89b51d43054c6d74e9f8d2e14fc03c896902a6228cba68dae889b0de42264e9d87aa0b9274cc13124824e626a9c5f11aa53a3604d838c9c9b3a34726870d1a2d3a3638594809d1316fc92d4d619ac221e44338d149ac3342c4308d069a9735f46ba885f1af113ae2758d6103f6352a6b0cd6120013a0e40582e9072d39de78c81fb1e1139d632487e70ab1366e7dc81f51f651a362c6858f0d19365e83c82411ef1359639082869ac313ac0fb8fea9a9741cc0fa90b29a3b567c68e9629217934769c181f71fe1143e22b84590a1e055a2f7c5ef1079344641e85ef089525be4b78d111a3a07dc1028fe09a3b3fbc0ff8fd49a2325bc9b082072ab13406167839299f3024c672c23d2dae2102670c1b50895337e287942f0e4e2a8c2884cdd8d4e190a1d9c3b329ad30562f48c1499b757945cd4cd9807a1964a3947218e4e055c3904cc58d4e489a661c239205532fe31286270e6932ee2ad8d4a9973024ca4b4cb79892053265ac5312ed132ae2f88c6713693296652811f02423c2a652ceeb024a3ec2651c90104ad327e2d68604859b18941664c9d856a110264cc133020e54ba3b3c5410ecd325643796b6992749dc2a64c8f815a467263bc631243931864dd876298ab) (q (ReplayFast.packedGroup 6 0x2f4c5fb84ef16c102a615b90bd053233d202ac05b05fa016c1ac8ca9113613d40f98363045a02d40ee8f9920fa074c04688ef11e6473c45880a90002015402c8f41208e06b489c81792456402a44dc8cd14d2226c7558d1b21f13aae1ac8179201642f40f9833f037606f40d18f412272411c7c586790c9a234cba291f1237e0f74215892d0c2e0f74a9091a30b5e22943d888d71d5627549438e629d573f8472a489b82123d0cb46976d113523367558dd11b62349c66788cd053a375c38589d513f226fc94187631baa1b4cb674eab86b20ad46184d518876411a68dd68317ea0d046ad48eb9a7a35446994285a17a3e6405d8f41007e06a4a9582849137154cb659131224e23ac44d8e2086b33b4495b91a680b7016c1ac840d2f4217cc98b92710b2216dc2a381450296052497c804725723d0468d826b1555346e0a2804725723d049e8806b208e2aac7a091270e6e1e343bd89a52272450c83e96f30c965e4a555c0c521790d661ac951306b208b402d82b1217a346c44b911b1d5602d4141827704fa450c83e8aab208d3aae7cc82b11bd302fc85e4d1b856242f4a938dd71b622b445698d751a4e0f9490c80bf223627d44fc8f9907da257c05580b501620a0c0ec8dbd019603146ea8cdd22623d042f696bf1b461b4c264879295571ae433d829f0196031447a91311e8225ec2a58493097a132489391390c96516a465c1f301410d6602d88cb0e5e2aac85e8d1b1bd2114c88d953f06b20c8c67a9047047608bc8414de99a36232c3978dd7199e36c46ba91c7019603148988f41197b018401f93d10a8a4ae2555c05b1bd22aac65e88cb02a646545d182b72f3e3aaa8cad35d23a246542a59130a3a302b415b968d01412aae65e88cb0e5e375c6d88d7507ce20148e38bb523a22aac6d18079056e477a8e8c0a31b7a46548358585251d2aae6ba80ad155607c483e82b723d5471e1f388050e5e2b4c5688f431b8e374c2f487d3236641ac4fa8dbd07da02b4059961f08221ef46ea4de980b6346e96388ca997b232c3978cbd1a16333c1ed8cf51e8633ec683917b1cfa3422465cd1b23a242f422380770aaa41f48e388cb09ba1e4c8a185671bd1471e7cc91c70291474615d8d1aa38f044c12082392286049c8235195818e5bf47a04eabab2e2d826f4c23b208d3566b79913880b73b4402d840d2f4217cc98b85910b7a05140a58149008e024495c9195115e02847a080b50166576c8a181f31ab241f4aeb8403061a031485e821b04462994805913f0ca6120453a8813208e29dc0b39699005d356636696e294cb07cc10d8223201644fc28e873911a644e48f891e5034e471a02dcca914ca016c6e88e211b1639941ed911b1bd2100453490bd057a07cc6ac91310a6637f48e8935d21f239841a38bf29ab3299402d8dd11b1639941ed911b1bd2100453490bd057a07cc2a991d309262fcc8e88d591cc137a66e88d1b016a4bcc4a0c15317e5016e02d913111d6250453288cd26ba054c29448eb91d637a24a0ca6500b644c468d80b501823e62475c5311511233629c8db0912f3aac4668d9080b729942a9849323ee016c05a92f32df6225a466c3d71abd225e0a691a307aa5a0c0a98ba3171e2fe4466921880b702d497996fb1f3208b427a8ecf1da636c46ba8d27176a375c90c87d907ca040c4fa89f707da254c47593a51baa5a446e385a91282016c44b8dd2a3ff297428b489782060d143d196d10d22225a8fbca651a3604548e9814919ea4ee48a1870b1bae054c5fc51d394ca346c9ae85529a37100c88d84532402346c66751d1837a06ec0d781a322723d0480590470c9a50d49e583a6a347054c5fa4cf5999e054c5bc4ce999d21c2c67a4ce99c861c346854ca98a9e44c46548e210a4238f2654c54f226214e48d14a65880a47fc674872f14ca388c69e91d317a529969d0840514ca276c65491f694cb39846c68d071cd24cb414e870b13f242f44df8a65056a3232654d3a119d21cbc20289db23a2053488d93b9228648043858cbd07ca32a2900cd911abe0f8c68551d1a74201dc8e8870b228614347cc81490226049c8238245047241f485e82b527fd47465fc8d5f2bf20d148e84ce9880a33a48ffc54f226247fc8d18e20a3ff14e48f9c9db1cc133a692c83f90212042c98991f316022c0c7108ce9082237a485e85c1086604ca8f9d1ff23e639828ffc40513b647ce8f991f78a7244c28f9c1092626042c92c83f925e62d3c2a993b90b82450c53f870b167257e42089763217947ae66781d1128d39467118e5108ba37fa8efd29f1e8147560d2904699d3388414e8ce8a3a70d141ad90f88aab08bc11982350aa94746ad790bca39700fc9554f579b1a3d5c68351c78012411a8d3c6fb191644fa8d1c54f1c1e14b48984de98aa637a429f9130a32b37942a69130a31f17b4b5f5189817e3e628c1c22b29b2339e61a92009917322c7318ce71c49458632397849917458464586db18d946066b98d790f6e35ea8bbc1f3232a210cb6b896ea2c31b743708e2099eb1c2467a51118c525e020cbc7dd032d44061f492f4a1fb43f45fe86e117a943f636e86df17b143ee91f89d8a1d743ac36e86df1b6d43ae6ed86e11b6542fe1219052a14b42943858709199542966df871319a1420e83e84dd2285346e1f383e91a351f6e3ff88031b31) (ReplayFast.packedGroup 6 0x1db48a18285224e5bcca2d899b133a47c446a815d017607cc68e8f9908fe0b8c82340d1a01642f432d877f01a207cc0ea40d19f12449c32c86010efe154c24985190da650d456587f511a6178ca0b91f123ca260c05d894f1f3213c424d84d92286038c171907d208e09cca514055809e05dc06881b1201644fc01f95c720fa07f43008055089a0154898803f2b8e41f40fe84930c16449c32981d3133a23540b8444da2624cf415b865480ab00fcae3907d03fa194c35b83592272015424984bd224e11340ae9143094b23744bd88b080ab0d6489c85530ef6450c339803f2b8e41f40d282b7208e0284910805486b31e3499840d182ee013c068913f217a18041ac91310eae00fcb23907d128a1adc2d58493037244e432386e5094916ae3008359226219540dc879a86b342f401f9647128a0d6424984c90fc246221acc03f2c8e41f485e913f0aa6152c1ac8f9903721a4c89c88ef1132067c6a840d1a27e42f48058177009e16ac068861a8ceb030c7cc461ba17a032c898460b89ce1fd2068c4930406194c7678ed30a3212f42649127227200f40ae8acb0ea2236446e85a3282e22fc450897b1302261434e86a112a6186c33a86770dc625c492193550236034406f45aba27e42f480582030b5644c4305879b0cab14dc60e460ba836449c273853d0fe916ae30085530a9644fc85e900b09ea16ac3058de91f3116ae39b820328361dcc893914302ba1ad446989791f6213ce0d6904682ef05dc2798f41227e06cc89c821b0092571c050907d01221adc7cc85ab0336411c122943d224e19b40248825136e05122d5c19b0caa411a279c177009e012427981f32b4625122aac5f92d9e33e2279d0bd1e8218042aa81dd217a3d042d5849309e61f8689f91390c8e42f43a8804901220284109907d0d6e1b94823828122861e4ca2d8673046a153c4cd84f52f211b9611786790d3a25ec47a45aba17a16ac7a0460ba7e2154a2aad0bd1e8244fc0ee90bd1e8213cc3008f410fc2124c7c49127006e182c8a186e500ae0b8c47388ab0aa91f8627985530a96182c39b84f522861ad436786e58342411a367c2e3238a3ec20bbcf41009e05dc55545ab8aa6152c9f784f381763e620eec0c9226105de89f900b02ee07f483e809303e64eb48a186531e8218040ee849309e644c4ae3804700963f3c89385ab2272246c45845abab8e012c893849301264eb48a1878d0a9e13d42d59495057a06f455c45ab8d6a08b4130825d1f32411c6329457161a2382279c1fd20fa07cc28c84f3017a3e62279c093275a46c413086cf25f622420eed13f0ca618040ee91312b8e154c023804b1f9e449c48d84f2857f2354b4541dd81264eb40ee91270096571a0eec1dd228644fc39e851909ce2ad46f5893f0f2222b4ae3889b008e3f3a0bbd00b0ca63d0430082bf2262147437288d311ba3e240258979114225ec89c95c720fa16ac24981768b571adc898860124fa154c2a591450e6e1dec27a91932286179c40a86731162464434d87150b56092c3f089f08dcb449c89886531e8218040ae88db11ba22ac4bd84f30aa6124c37280471f9e226c89c81779162450c58b817691631ce4a2c489b834e06f482390f900ae5e52372d127226218047a0865302ba23744bd84f30aa6124c2a784890dca44e426885c12262180405c8f9901222c5c0ac81550142450c15a8739176d1b960ae88db115600d437281a7208d1b9602b855582aa01ea279c7370f1a1dec89c91430942516215fd00b09e6449c02586531e82147446e88a10a6e1504ae382bf0dc913ce80586531e8200d498e8ab4894b067c823449b8eda4ee2226cb17034a3e64823899507bb234c0ae43ad8422581c95b93ff2b5a02bc279435983724fba15fc6b720f90a1633292e483bb128c24f91392f32449a0eac6f90d8a34720e9c493037e069425e9139208e44c43a783a683070b6c8d6417781723e62054ce8311ad016e7a080a1017601560488f98809f016c02793170be63b4420697a10b2216dc2de82fd028a4be40a581492a4a024402392b9014201542a382b7016e3a3403587af02f21dfc115405583e63d0489383631da21534b8c80b30a0e450c1c6907d018a42f410d8a65201619640ae88d311ba47944bd81d5208e069c0cc91390ce25bcc34e404f80b60bf402a805b009e0ac41ff92592a4e05dc6d88d27176a374c1a290f9050a02a405a80ab128e36f429091310142152c01f80490d5e071c1398d1c82ef42f41ff911b015259241ef829f185502a61ff839107323a84b2d880d059e027c624844c809f015402d804f057630c2027c05500b6013c6d88ccf1a4e2b4c5688dd30fae02a492c81091e860f546e38dd70bd241ac6de810b2626104473d8dd50ffe4a1c163961e8153374c6938737176a0d1487c8177217a279c0548dd682ef06f40d181bb035e44e48238f41201619340c1803500f24f3a054cd2707d2446c15f82b702f2375485e85ed250e31642aa89f51b8e41f41f680fd071247bc0bb404f80aa016c05490f91a3604247a18915009e449c47583431ca102a61af87370152074c85e829f053228fa0e9c33f1d9e3b4c14881bb035e06f40d18f41201644e48238057006a193433c970511a623748f8897b24f646fc34d869d07ba129425084a3093610ac452892d125e1ec41d6894f11ae))) (q (ReplayFast.packedGroup 6 0x191cad185550062011c0258fa91ffe1284a2d899b133a47c449c82e3051e119c19c90090ac65734a1b434b81321bdc10191330c9a080cad1804700963f2c89084a11236516a197c04f03da07cc0628fe7216e42e485a8a0d0ca6120428e881711ba42ec4bd88b10926128417dd5eb216107b602786f7012607b43cb82fb0696026434990b3216e3ad485c873d0d6a15547a78f7d065e04e42f9860319151a4e02781ed05f60d2c34980c9819244aa349c04f0132080c064900086971e5c0f9834b21663f9c85b90b90e7a147435a8653090219ec46988db11ba205c4bc925d114242ec55a970b0cba42c402591f9138a14dc290871510aa39821a5c6a105c6238446a80c92002147489542fb809e07b43cb86f70d2642cc7f390b7205e0d2c0f982fb0d990d2e85c90b30e7a147424088d911b6205c48e925d21762ad432e90b1009647e44e2834b0d9b02f47be434b902609cc2b381ab061a428c43996dd06951a4e0f686930d77032405d8f908d4303248964693809e07b43cb86f70cea032481e46758a1e05a434182730ace1cbcbd086751f350d3e06780de863344ec101900683db0c640c0804f00e6070c1a781ed1fce42dc85c80350ca61a4ca398f7c8d2707b485b90b90d6a1cec75a80990dee024c2aa8693065e525409c8c310be63e6a197c67b045a09dca37832f1fd11a4ead1804721721abc34984f50a8e0dfc1168251292a42bc1f9837c86ff19ec631946e83db19dc0f6837f01763e521bfc09904060d620f6c6f70126568c02381ed09ea1a4c35784c5081a153a0f6c0990dee1a8489d82e304761b3c47486b312fa07b41bf8277108e3fa2350c203200e1ad436746938d16152a1a7cf8903e603147f390b1216e42e401a8a6d0ca6113c39d86b511b223744cc8481117e22843ce881309b219743e682f70ac60d3c7dc45ab91c223a48f8897f12fa240c27bc6e30e2e216c1534319809e0c6404c83390dee0bec30d83590b56026219cc4f71fa50bee17d82fd13550c6618c83388c3702e47be444d82465bd218cc319018a3f9a18cc319089a3e240f9803514da2374450804f0dee1a0c0d5827300d6159c48c82d50c3642c485b90b90cb21cec24084d9102619747cd85430d61186e027861b0cef1d543a4913a8c372c6c0f9804f0dee05a4279861b21e610946ed8675a696192e91388368c371bdc32986e309021acc87a941d084a5b3c6ed44f3a386386218cc04f0632186c7e98fe70dee13cc1ac461b809e0c6404c861b09ed16ae05d85aa8c37013c04c86f709e602e42d5cf7d04063e52279c2fb2d9e13ca27bd02f04064102279c1ab04e626ac448854705aa0df21c2c15d070a284226cd0b7217242ec35a88170dc50c6618c844d818a40ba18cc31906710d6605d8f6c867302e40628f7c863306ac35586a703e6013c37b827300d6159c9e881dd8a8e077436682d5106e0df216ac3f7088507760b4941d07fa0b54221864306fa532418c41d784c61b2c02d41778cb200f402b849f182e513a068c03d28e5022e251979280b7083c99f40558cd61c82027c04f00aa016c04580d10362402a068ced10116088c02d803f014205dc89c80950122571c83e80d12262075c3b7925f0caa22a42fc929d235d075e8988f9922861d0c27b86b9049a31948ea41778f02196c7c240d18116088c02d803f014202447cc95c720fa1804768878706b205dc92f9139281e449c0d2803d208e19e419c8df48117016c0458227037244e40cf90470cce42f401f86011da2591c050907d01223e141178f990e6e10ec474897d01a2030c89840d1837244e4333943101c6449c8a1864b232250ec27a94448117016c0459131217a00fc06880a1012219d2068c05b011644c480590bd007e07cc10c809d20fa034489c875d03ba124c0eb912708aa52bc332882509b2113482344d9845e10e2226c16700ca03fc0a244398c9a19e41d3899b133a47c446a8189075b00048bc41ddaf06449c24e81d681a3086483e81f32836449c06891430ed21954249941b224e075e29b87f481a34e1446991f123ca0024279408ba01642f401f86d30c0214640ee95a3014241f468e808b012203447cc914304661db462585530df6503c24981d683bb180428c86d303e6086483e80d122861db49dc85531f32124c25e8233011a075e893938515961fd446985e3282e47944c181d7129e1aec27840d181a244e432681dd092612f4a2d9127133a23549c241dd846a034489c87450a965e0c27a9127232259549c240d18efe4cc202dced100b6088c06880490366199c0cd91392f3a450c0bb91310e86450c82380492c8e028483e976f01221ae47cc84f718c905de11187871f0a0282068c0d12262031c7a040d19e82402c02d822305221b4c3008ed10a321e1c2a9854f24be22a42498489075a17e483e80d1227219340bb8701162e1afcbce8f99281e449c26885a10e5a08b41349047287610e43b181d5a8264fd20bbcf4124be17e40689139044605dc331940f228a20fc89385dd2aee024405080471f9e074eb83931b051d05de92f85f904463b448f386f881a3088c76891e700dd016e02d80d081c71db4625405b8092089c02d90bc81a33d0485e81dd1e8242f480580350c02034489c864d01c6124c1c1864d11ba25ec05d945b1f32126c8a140e3a01619347a090bd0aa6) (q (ReplayFast.packedGroup 6 0xc40a1832303da19dc120832f0196194c350903d1f2219ec02c838502ba1c0c88e803928360e9a120c1ed0cee0904197d12b01863e52120c32f2836032c32991291f2209042d581a921dd0cbe0d6834b065e09047c984811f1d0cbe329832f02ba030c7c7434b8ca644a488e8f910ce60574120838483db00fc3cb850f0cee1bdc0498169082e01840f6913b225a0d6482183ad2246506c89a83390926130421c822d016e4a2497d92550bba30d44858837069610a46ed4339807e0ce21d6c4e70c16124c29e92b9262e38821acd12d2f4206a487a844b075907b601f86f70a1e1e5c33b81ed06b2506c25684672266410421c8493067112b611d80cb2079119e329941b0d2605a41c28703000200e41d3846704ee02d406a8de51f5a3f24249843888cf12b467543a7a25240f47e3978523521f9c897435986b2032c8954359874e119c81d911d04760d6413b84adaf4212b2233c65302ba139c2b3903c83db01843cb850f0cee1bdc0498273035a02dcbd084f50cea08fc34184670cb205740f688dd225644cc4bd849d28b51a0e0d486f701265e840b4803f035a09cc030802f0132112c34186cd0ce61b3c1949213028246a48c1883d069621cc6ed46cf807e496406a80891f86124c50046cd875a43c2341d12921de1fb42128dd88ceb09ccbcd857f8352112a233d11d0352112c87683ad884a36cc29b8dd083db194c35a815d11a623744bc88a112f607b437184e7225219cc90188550e290c8e0a180311e6e0c8c0618ee2864700c4027867702863cdc79d8f3d075a3c0c04c850f0dee119c79c84811e6a024c0358169013e00bc0e693c304e601ac0b483290646484c0cc80ff0afd12b629b8d048903127430544678f2e19d21d6c6530cf608ec1c28170874f07b44d489ad23e2473c0ae87032076000418cc23b289d050e0a18319017e3e5a18cc04f0062050c79e86f7007e0c6404c8ecb200e19dc1d6904308ce13dc24984c9097a44d48918683074d119e01881431e7a018402786f7012600fc18c90070cee05a43c98f890992448c95c81c1007a057408c931721ea112c46c88d5084a22fc48282a7045a119c31c802f0822033c06f8fcc88cf07c4b67837c875b07742404143809e00c437b814305f70264ad1803f1dee080c79d414382860bec05f8f6c85f7050c80286b500623bdc74881f3009e19dc37b83ad09023f4c33d823b08ce09dc7fe884714220bec38b43ad8062050c77b90050d6a013c04f81f30cee1bdc3c981dd09923f4c95c81c10cf608ec98b8ff30a96109427a82a70e320bee4be8908828707cc02786770062050c17d8793095a178435086930ca60e141d646a1847609047b943ad82ba31e41d684bd25f24ff42a946938ce619ec81f44ad83e60bec25685e1817e3e522d5c6730fda1094901899f054d12b6329809f03e612b40ae83ad18f206a425e96cb16ad12b635a88d311ba25e4450897b0dc60cbc1208f930ce6516c901849310aa153427a8714865f23544828385054e19cc2128f39035243c217dcf8905f60cbc2568f9522421476a2b923b02b912b611d867b1f12194c1c2815d075b02fc7c7432fa0763dcc0ae824111aa241421482a685f73e240d68f351dc6057412088d5120a0a9c21281ab1e55050e0f9804f0cee00c437b8169082e0bec79d832f095a410411d846704ee445c4238a11120e240c8e7889912f2513c0a183ac88cf018404f809302d202dc0098507005e4f0c23380770be65e6a256c06103e61bdc0498273035a02dc89985070c9a119c2f981410aa63f2c24984bd0072516c9e58a6c865f00c479d81f3009e19dc37b879303ba3e248209121038208ec0ae90f311aa109425642fb809e1bdc0b48031082e027c0f986770d6a194c17d8481065e08b413b835908b6147433d83850e0600042d5944e86b3194c1ac432f8dee19dc0b484170902194c04f81f3065e17cc0a0855309261784349823b2bae5e6a349d03f0a3a516c341d3cb02b917863298f8909925c247818a6d0acf19ec11d8384865f1bdc33b8169082e1204049832f038e018405b850708cd147681d8f03097a0ce6b6592b8865f194c35a809f03e63e2419c815d11a6237446a91f112f2228448281ed0dc613a440b832f1e06132427bc06109e75e1c0444481812609cc03580b70a0e119c2fc85f32bae3e6a233c16923060514618838d1636035220bcc871cf10d2e61884f285f7194c0f9804f0cee00c437b87931f1207741a582fb045a09dc1acc3590cf60e140ae87032226000450891c9289d0e1635a88d311ba23544bc88a1120a13da1acd03b070a40e21a5cf890ca61ad40f985e10bf217dc0a0970914da234c46e88d523e225e445089050dc6205c1978f0303820ed217dcf89013e07cc37b809302d20ce40ae82fb11ba22840f643399e6a40ec264806104764ae4009841102890bee32986b503e6057427488d311ba23548f88979114224143718813102e0cbc74d82fa865f19ec11d80f5054e105c38b42fb813e1bdc04981691e06132403092b9016e05149b791832a1253dc20841dd8f2607cc049868304e601ac2b381ab016e1aac0ee428f8d9a42ca0f6c65328f100c602781ed065e00c47f390b7217242d401a8653051e19cc45897170926128417d90ba85b322c4147c2d9133900c604c86f706320d2c1ac90052006) (ReplayFast.packedGroup 6 0x13c0c781b683bb1f9c40b8d13014e39220c7c0c3000e013c20a84d9095a08bc0ee902f216e42d4323879b09ba414c39387370a96124c0c7943b1ef9137626c8279276907760cf819d03b912b626c84ad0ee642cc26c86f704f209ec2218f7d038202f478c44d98e4e055c39284d906fa20f4b6785f90c9619ac37b827904f6024c67c809f04651056498804f000e10541be44d982ca05a437b44678dee1b2c77340c3800e013c061842908cd12960fc9064882f0bd420b44678bf25b3c37b88410d8e3b9c13c8467107a111c77386f704ea137443d84a525820712252c67d0e563a8c8c644678bf22104403883d082a119c02ac16500a9119e20a872702ae1c942fc88410d8e20f437b81692c7d105e41e866b02ca17e4420880702f25bbc94f864b296e586220ac83d0bf2210436396cf082e3b9a1a5cd6129510c1640895d10f5a0c12061c0c3000e013c1a5809912620a8c112434b8696105458e4425a4ee1ac220ac27b126208943aa85e086970d2c0bc80991262089414b87f686971bdc007867d06960d66498822486971d543ad913286734a240a44233a5120542117c4670ded060e0c18f79045e3dca0eed4a10885063e1418446818724c406141838466330a061c339009e0df42f98e7f0e6e001c0c184d90f36151c1a5949b06fa4c5c2f98e7f030613641ac80c309ee072a061c19f031e09fc06181dd082a1fb46ef8d791bc234ac25283e51e650d2e027837d27fa17cc0038425033a14742b387350c620b34408834b2cbd1096027837d27fa4c5c00384f706fa17cc212418386fa17cc73f96b127fa4c5c0b284d90f36151c0ab84f70b561c94305817b0305182e0b281cb04fe0e540bd91aa8b570df42f9949b0849159e36495cd069514760bc889089ef05e494f442583961a1c140873503ba1b24ae684252e963b1c76688171bbd13660f6837c88cf09e42234339809e001c498833880631aec018433986fa17cc73f93170dee07b43cd85470672071c213c03f25720224031814886973b0c74d8e851cea3b3219cc6cb0d0e3c9a0f6c7732f4100de42c917e800f119c0f6804f000e00dc85a90b7067220f417a8931216a42dc85c873b21461fb42138dd8867342e439d91bd21760ce43f682f521450ce67148e6d0dc205e404c41b7926221ea01bc1ed000e068481781b91e3206dc8518339126217cc23390b72172013c39d8225107a5b3c420880710120d2c858803709ee414c123946f11c222ec17482ff09b113de1098cf8867307b423380070cc2013c85b84f305e60ce417a97892161045e08b833a89eb06dc279c44b10f513667dc844d213d119e2338007095a1e4a19cc2f306723ee2256c1b70895119e003879303da013c0db84668673194401d82f505b642ec19c909e88cf1e5c23385490a8e055c98b90a30f26198485b81650d4e06e40d0864b1e3242e4817867b02be015c02890b10ca2113c35a873b0092591c8298ff5048e0624470897f12e61e74252919303e6208c05087cd012242ec14487e91a25129642d88551b4e01e45dc44678f2619840b286a706fa192c160d4c916762b4c4308b32844b0b041128c1110da39c221cc5a916b1105620a8eae83db10e40f6800708ce013a240cd0d18ba3412233c1b50896067c02496470f2619dc0bc8099014202440a18289053e334221cc1ed0372001a214c83d082f0bfc73d42418d6a3d3a0f6c241000e07b402743398ad2205c44f41ed8092591c1ac8143051219dc0f6879303960ce468782f510790ce63c98143051219dc4988cd1053e216c19c80bb1ef23e5c7fa8f7283db0124b23835902860a2433b81b703ba10940f6866106b21fec0b286a70c960124b2387971f121abc1ac81b703ba10940a18289082e151c4988ccb1992331c6698cd50a36208c6664417889651d21d6cc5b1a1651dc68443398cee3c3479d8f3d1e723c0c19c82470c8e1adc33988f5114225ec4d3886d0d350e9ea5396dd288e39c21c2c0912a310d6604895708697059422a932500a10ce67868f3d1e0608bc153890712062264197d1e5001109060038241009d0bee0628c78848306843c9819d009219dc0bc80a10122030c0ee84250fda24c46ec41ddad363caa0a1cd97046a08cc7cb40c39e7202ec7c94065840644ca018cee301863cda003c04f0062050c78c800703e600fcad186f6800f050c02780311e3201943cb90b3216e42e439d86b51fce07747be8f4f205e001c0d690b4800f42dc85c873b0ca619cc24090b10482267400388b12176124caf54241a16e42e439d865311aa25fc38184d9007246a47dc41dd807e1cec32983ad2162506c19c90b509262c644588817133a42ec46a91a90e0600e47dc4065809e00c40a18f19007e42dc85c873b0d6a3f9c0ee8f7d04821e4c85a82fb00ca40bc1298c65087213d4191c4930a990bee329978d09e642c424984a502b909067c481ad2162147481741dd8062050c78c8061009e026401f90b721721cec7f386530d6a5e34858815d11ba22844bd84d90dc6204c0ee84f70926132445890b483bb050c0188f19009e00fc03086f72f1a42c42278fe7216e194c85c86b50f260774264865d205e4ae44cc954b0f3a1f320a1c04f00621bdc0a181f305f507b62258cd08287050c0f680cb200107b6027814300620c8c0f68241225a030c7cb4241809e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fd21d6c5f925550d860c182890695092e125835b04960624225424b90f6001c0c4864b0a3a1a841d685d50306032c062844b0cee092c1b08cbc8a3b1bc4356809900365bbc00b818f0bf24aac28e94528c970df435081890c96024435dc18306951a860c486a107f20a1a356d37f007e070e1ad81c28d430624144809106fa192e0c480070dce1bc4376937f00365bbc01f81c7045f1a9c4c54189845e192c35082b5000e06240f5925e831308bc325818928fd1a86003868584460af2325c2af10f608be1178091056e001c3c382b105760d2c33b80c71ea6092a30dd37f008e1ef2117c2b1057606241a5418f9d223ad40fa8052806f00dc0aa818e806f00dc117460bad6a21d442f8bfe8bab40bc829824721710a3e29c8e268287050c463403180620a3c78c456787ce375a2aac79b12861e4a240d71d088d0bee63d82fb0c3510a6249855280cf031c895406380c6019a0c1c1832f7110563f68414874f36e46d8885f1b6905d60ba83a6845f05545ff418f992a2fdc42b8bf882eb05d4a528e6910ae399a0bac85d10ea21a473540afa2661cec89a4007831e001c0cd818f000e1a8410d804903665ac405080910852013c2b38de70d765dd43a69077048a3e52003c18f02ea192c0578481015e001c0c7864b02ea013c15a81a7045e026412484ad8e821d3489d4007831e192c0ba80af000e120634382b5084b52c4127c72f0331001e0c7824f000e192c15a85670bf221040f585dd165502be0c7824f000e153c2a984890c9605d4155826904ce2cac05784ac849f05d4027818f049e069c305424f831e013c00381750c960ad40d283a7009e02642aa824e83db419487981fd1fe505d63258007009e063c0f686850baa154c15786bb056a02640ba8f7503ae10940078481048a132483b874d20e905d615a8553045e062404880a1010a05d2117c2b5292a0d6c55c4175856a154c1178189086602440e480a10d5a05d402394fa8bab1a14325804f031e175430581d7056a06fc12780988d771aec683886f1a251aee43a88691a111a160f68567800e0e9c027448188ce02e4212424f8186031c23341ed8c96001c027818f2d9e17e44208809100e265c0f68481055e154c24982b50132006cb7781eb001e4c942128249049e1d3433c9077048a37d4474897b0d3e2174a3e44818baa182c33e82af0e5907b60c796cf0bf221044048997100e192c003804f0ace154c1578481056a026400d96ef03d6003c992842503da0924122843320ca07243f680871cc205545fd4567831e5b3c2fc88411012265c2ee864b000e013c3508481056a07ac2b387310e5a1a1428846a1831e0abc3254683a346374a33bd03d20e6091c89646758a7e2a22325c00710f6013a305c60b22561d34894460b8ea61d6489945d58baa44b439d912a8bab1d1c3a9913a8b5701ac48c424b9e1a092c79e44d9a00e07f483c424380d64f420cac195223e128c79a41ed848616aa0cac49d093e3ce2003c0070576013c00381ed0329093e323864d2009092626c913283db0df441e85f9287207b2121c2491ee6090c7bc4249849e092481541ed857607b2233cef71e7607f478641ed8bf22104363883d056e5bbc00d81ed0d0e58fa0f6c2b70562075c2fc87750ef6119c04c80c32d9e1cdc1a5800f084a0164bba81ed048a093c33c864d20ee136c201830d25e649ec474897b0d3a5a04249929f1e1916ae7c69039048a41ba0f6cfd91fa609147b64195800e013c0f681950576086c0cd82b10b55065600382bb032907ae04880a1008e4ef2061c0c3225506560f685f910822024b67883d000e013c15b82b103d616ac15b809900365bbc15885f9032a119c21241958696175426d8403032a58fa2eac255049241e22d5c5f910825b3c0f5834b0acf0624233c09108cd14769a58cc489ef44d483a824d1f25137605c80c10009136e8378ffd03fa445a007c00f2081136680181fd20e912b62ea8467af5e0282212cf95082f3db40fe8f78882b1934a4c8f8a86b33c3479e824d1dc5092e1238f02845f092c1179043048641e2125d06f2232091c81c422f84a2092c81541ed809e015400341898312410c815824d1ee5077615b801a8313062426d82471f2d062683c82531ef1030e83981fd2001015615d837c801f3f4c0fe902a800f013c00380c3031e003c0c481dd216a17c441e9439216e1d342f8884110161bdc7f3846704f609d402a822d1efa40bc2498d3e83bb17c475a86c9107a19f4395963923190626007818f0186013c00385f1108207b485a91f50e6e202c02a9317082e20f202ac18908cd003e0c780550186001c02790b7001e077485a874d06b1077633e86610849003e85b86f7001e077485a400f8e9a46f411290bb27fa111c1668279001d077633e800f04f209ec0a64055831e17cc117879b0a92030c85a8737216e001c02781dd0312014485893fd082a42ec75a8054882b1f9c40b84ad150a38ba02ac04900aa05e43d392aa831308b498b90b70c8e1bdc7f3827504f64ff497c902f1efa42c433c80591a7e00f40c484a111c23c6446a929f03e645e20eec5470a92077420a44ad8fce205c70341dda16e4ff428e8f7d03ba42ecae682cd0e69105685b86f71fce1b2c9fe92f90e6a42c416690bb0fce205c0ee978b1c5e381c72e8c4f1c9108be00381ed031f) (q (ReplayFast.packedGroup 6 0xbbc2bf45fb940a33fa2bfc57f04ae04fc42981530ffe17ec2a38bd717c63a6430dc3cd16c917ee9388bc90dfe2fb497c8bd70a6611747a480c5218515fe12b888310fa15fcb9289e10a32151c7038e2f1c92135c9799303014639742eaccdd1f0e256a2bfc87d04ae0b860a98c0084af0bbc938888310a60b8412b83cd076e311c97f815309ef2eac5e68b6917e243ecac5425785c249c409f885307360f341db82570a8e4bfc0a984258ffe109427984f722f606341ea82e5170513ce1ae8a25173910963ff87d3084a13cc27bcb5f1d322f72279c7d3084a063466d88de884b0d7419b8b9c84af1bfc16e83d5250e27f4499917b02a6067416e81e907aa2d7c5d0829f2a1a0d0c5c6951304ae2dda170c87d09e60edc938813f10fa214c17085190a8e4bfc0a9830797522f2c5f78bd917ca52ec26b8f8713e90b861e68161076e067416e81e902a60a7c16e83d5175210941a18b952a262dfc12bc1d11e12031c82a41b78bda0d720a3c5a70f6e17ac70e413f91061e3c0db8307028e5c945dc82dd079a0edc1358403128e35e4bcf813f19a5051e18381b70f1e1e2c441887d10a60e6cb9286ff05ba0f5427b85f30c1a163c0a3826b01460a4415b894704ae335c1db8d7d2f3e100c09fc1d106a604fc6524257928e0e6c1ea83b708060d4c17081810afe4a1c3ff89f513f20fb448082d5199a35cc0e882568aff33546bd91b303a2328c4fc44f7977a2eec5d987ff08874a1c16382d485df16fc74482ef25a10c1e0db878f0f16220c43e885308865c9418384f582a6300a183c153079a5c9460086ff17da0b7413585f30c1a163c0a383d501460a441cd8b6509ea10ac19f813f076e2d946008b7d07aa0a442018ba703a20b840c0819b04ae0c1c47f87b10bf50b8619d82e1039113d63ff892f07da4e645eb44438f1e06dc441887d10a60ac4b9292710dfe20d416e814701460a441cd844309e6054c5e68bf109ea27b44b689d9188d13d61ea8bf10f6e20e44528bab07fa2e5a279c1531809110eb9286ff05ba0f541cd84430ffe45ec943815313ea0fb41e68b5f09034e641ae444385225c9416e83d50be618342c7839b056e29440a98b7f084a0cfc1a18b95076e2ea40e894bb13ea59ac4fc4425873610ac496861729760edc5d442dd8be6052c2c8860c85ab17acb0f419d8be606720dbc5f30f1e0676940860c831f369c2998db4831336846d58da71b5201562f587b70b4e4682027c04f000f001c0db837c800f001c0c4819d00a906260c4818f036e015400382670d0906de0c782bb031e06240d181b707ee11120dbc18f056a062402a800704ce01ac4548198831f062402a8007031e06a422582d5035213ca0c7c055000e06dc0c782d586fa0676048861a831f06740c7805506b60b54b09419d83120154003819d05ba175435642dd83120674279427f8f3e4a620cac1950901070e16e8e7a831f06240c9818f06fa21ec0c48167000e1bb437382c11315063e0c4805504fa111a02ac18900aa069413f818900aa06940e18007031e15fc350834a831f001c36786ed00aa06240cf81670d0e1db427a92270de20d8401f818e86b31894363405586b20bec02a82fb06b2001c7cd82b50df50d6621287370386062400394a305f6069c3b7819b03460aec1a5835909ee1aec7aa864d006a1fb422186712925110e00386f12dde1b9c376818902ce262a212c1c30312001c3678223057a22a421241c383860ac443d82af0385063e378937f013202540c792528387070c13fc57f06f9084633382270df9070e0c4819302ce001c17d819f03521b3c37686f10422110c1609223244e157c0e142118de20264376816704fe09c43fd818f04211b3e43d857f831215fc17d46cd8ab652ba363c62f0df91aee8038f6d049a3f62356c44b06f91a86a5181428cef148429b8dbc8c9708641b0428d976a0d146934189851a21ec498828d10f6001c0c486bf056a0abc454872c890344a479b84a122390a36146800703121dbc498428d800e192c1469311000e0624240876f0ed2072c1be82f31cf5192e378837c89031dbc3b481c6851b0df4146800703121dbc240428d851a001c0c4876d09ea1c943258006851b001c0c4876d09ea0a341be44f588ae1164759428d800e06243b7828d0903528c35d428d800e06243b4876f0cee062400387690ede071c003876d0de202643b784eb051a180c5688b3910c22cc2146c0070de202643b7818f0e4a1bb4108d227038717e48e54189800e062410c82110386001c0c486c5051a025c240428d8d120a34a5141c3838621ea108c007031213d40e18007031208447cd86c5047a1be433188d68387070cb588188874f0e9c623886110ce388a10ac01f26a5070e3508215038607141ad837c8d4308540e18007031219de3788361038d08be2fc94ca842b001c0c486c50562016a0e1c189000e070ca0c877f0a1e1b1432d82150dfa50640b4822e8387001c0c4867729b6070c003887b06fa1bc40c4836181263d4a0e1c361038619de003818906c213d615794a286c3001c32d818910f61a9c0b4837d000e0b04362898a8497012411392d28313092c27a83610312338443d44f589ea0d840c4933310f513d6125818909ea0d861b081891261192e33381650dce262a1b0c00704960df40c483610bab0124956451da766) (ReplayFast.packedGroup 6 0x251c3568dc6842f0f0c10b8817104f05646f148178786085c40b81591bb5205e1e18217102e0edc0ac8d7a902f008c1e18f9b042e205c08492f301ee028c41b80b502b2209a41bc1591b9a33546ef85410bc62a62413cdcd09fe370a40bc217084b0f0c1c3c15502b22eea10bc817104e085c1db83c3070e46d42e085e72a2605646bb8dd919a25a9c54c4387842e05641e19586842f209c40b83cd076e0f0c1c385e7236a475c2e0842502b235e48c082171ad910968da85a110b205642128946870f0f0c1db838702b2208a1c3c3c3079a056442c89472ac6278c30b932d2a2605545b740558ffe21641c38054904f209c1e181591bb9209e1e683b7078605644a38d7d1bc221bc413481782b2205a413c5ad0849208e0aa8b98902f0f0c40b802302ea179c1cd83cd076e251c6be8d792c4e34646bb86dd0fb216b4b5f89e313da185c44a85891506212449386051ae232cc3808d6d0a32482a40bc02302ea05541e683c3128e205c5c88b851a5e558c92c89e307aa185c3ce4817879a0f0c4a388171006179c4118ddd176e37641f287d92aae16b4b5389f09047179cab1892713c6185c90c8bbd2aae36aa40bc9811306185c1f692192ac637723fdcc8103a233ea3f0c86f0fc11fde1db8d748fc3505ca0994b48c375b0c5b045d582a62fda2e7c88f057a417a2e6c0230d0513de0e886e1041223dc47e891f12ae55b42e6975689eb56a44f644f38a7a14dc6ce40f78bee03da226c6e11c36562a212c5e718aa558a1d5c15317910c7e0a98bd8806700cc22643079772209c5fd425790ee211a112c83717f5008e1e1802283134ff46e7402380464c5c01193fd07a20c1c0c48db51b96008c93b8da708ba2ee42d480790be6109c97c85d51ea23704426936f1bb10626183802303122ef493b8bad2c660f445d78bbb10aa023c27a8bb683130f440c4830700464ff412b80230be6211c1128e7f0b6a0c7c42a8dcf1b56276403c845d12d646dcb3d936f1b890c7e12b80230be6211c1128e7f0b6a1fdc03c8dcd004617cc18f936f1b85095e62388551b6d06261e8802327fa0edc18383ab00460e6c93b81891bc6095c6e74189804617cc30785912f42146493b8307031237346d084270296052403c83cd0b9e1fec9b78dc88313008c93b83b7060e0eac1cd85e903120f3421241899b52062409087e0884b117403c929f25f23d421d5c0230736311c6b78805081a16442db814b06ba0f548d989f507da0b541e88db6860f0edc011830702a62e9c1d583d316ca0a7c5eb8ba72f42103428c85910b6e16f40a592f902922fb45e480a303d21174212882717f6151c6348be2884b421c86381d104d62df21d5cc0317ae0e6c40b8c010c360a7c370958b13c627ac30b88fb06f608245c981d12a262df2183c3b702a60f442f98023102e4ff49398307180a0f3427b4307804617cc307859127fa49cc308881707360c1c27983cd0296052421283d50a8e02d48bd882317d612fc1d58ba0860f17cc01186110a324ff49398ba917b22fbc5e594bb079a11744fa830702c24b742a390fc909b378442b8dde908f21a442e8de2906f1fd460088571805209e43b88651805208e5e68bcb179245ec5e14817902e300c4368c04902f218442d8c00902b36ac42e8da68ff71cdc4a3893b05463c8a3fbcda91c16218470347f58fea301442e8bfc8feb21544348bfe8fc32154558433d8fa60cf23ced28725ea34aa0dbc5eb036d1dce426884f0ffe20143ec8d2080bf0284955809100bd04fe4b089fb2975008e2f983c3027e0f441db888714ee49c452694e3042a0054011806106711da630b92f48ea727fc1bd45d193f226fc2e847478a7214fc6ce44f7980613dc5ed473b973248645c24719a512052a38ad75b1f011c0e36e8c608def09c4139814c88a34294228413f87a20f0c09f46e58a7e1a5c03c88a312d11b3e2d882c88d8f1f5c9aa46bba78632da1d5c6970a620eaa09fc13f110d1ab62f5966e8d0b0dec1ef834124511746384852d104d12a629696e4864b0c9c19242ef83a23eca106c3db0419095e2e88daa827f095c441813f09520bbc5dc44a984ae04fc44192711b4e16cc25485471b8201e497f85d59b6a369c18f8dca8953220c09f825724e2369c2d9887d1bbe214c6da85ed1bc20b7437f83d51b9611741e683b7128e35e4ac589e313da185c4a6896d250a15b42c2811f031e12a209fc257110621f4429813f0d0a2ef4b9289e10a32151c6d58db91b8a4bcc26b9303014617546e746859bc60e6c6dc92711b56174497f8dce8ba31edc4ec86a3062e274c4f4918705aa34bc17e9626827f0bbc1e6885310fa220c12b84f50b6a49c44a3813f0d0a14642a392ff0b9f1ffc4a385ff07360edc2e786ad0ba20454a89889102911ab66b9835d1b761a86ac59241026117463db82d513da27a44b689532c96461c69145cf9ada36746d08d9f0bda1b84ac5855709ae173c2e846858ffe0e6c16e86ff07aa4a1c4fa83b707da0b546b9958b06b904fe12b8883027e21f46d48db700f214cc34285471b860c7c97f8dcc8d0b001478e89e719a913d61cd8bbb175e13d42bfc3cd128d13d6370918f13c627b430b8957250e04c41ea8bb10a8e0b7212bc257110621f42bf84f52e4a278428c85471c1238c472584d725e64c0c05185d51cbd13d612b84f50aff))) (q (ReplayFast.packedGroup 6 0xf8c5d547a59772217c5de45cf87fa04342e7927905964d1a3cbc10d0c4e05fc37794d88ed35d2c87c476785665cc2381cb9307c62df2356c6310c6e5b843be94d8844b1fd4112420d90ba0832228c73708a10a36b41828c81171d0c045468b808a5e32342c10d281108de4e4823689ff218c27f414790aa051a30dc6471161149642e852483c7203c0f1443188623fea30ac10d29cd174608693688b5709cc2d5424384ce090a2e7c10d10891736086935a8b7704343d2457f8046272a297c0230d150c260868308861704341854303821a0c0a180c10d06010e66320839889eb0434ab744818576251a226c22119310ed608683b48887215c53e42f9821a0be202ac05526690ede1db8ea4884b04348ee43d980aa4bb21e8c05529f50f360538d52878702d40ab8c488737365442f8d92866f0a743b342f1853a2dfa150c86f1b5d0a4e5ff83e916f5001e00390bc84b3214c003410d87a2015207bc1d107b20a4c385932d13f22404610825880ab015401180f71cd60f0c6ea83b71b1e0f6c1e68a51073604345fb82a1053e544c733837d1aba52ec1a19228854339ac6ea8d8f07b620145288b37166a342414981d102124bcc92c837d0146100c15096991c825a346c1410d804603dc02a83c302a6375207bc0f700aa0f0c41340f782b201541db83c31af62014086802302124bcc92c8ddf06fa0f5407b87d30b5a37342f189f10a5614f46e18da9016a17048da8402821b109402ac02300aa043422183b71b221204078844d1abe39a49b98343066e395477785bb05e208c2226d513021a008c02a8443076e0f346488d0b05263ac46c8840507360df42268e2689030434011805517f2054c221c10d00aa008c1e18dd6821b008c1e1837d079a1ffc02a839b021a042492c80f707aa110c27a917b250e32044fa83ed090113d602a83c300460df4086810901ee49641ea8443076e1a1497983cd0ffe323414f84f5080602d42e744f596662cc492c83d525e6028c084969908023d5c68382a12d1a360c71f44438ffe008c1cd8dd30886371a086c02307860df41db83cd00aa0e6c086852f0afe5a0c44b928709ea27f4499829f085515fea89805500460f0c1be810d0a5e0edc1e6845309ea1ffc94389fd126627d41f683c300464e645e9802307360d1c215829319e914be1e185cc821b008c1e1837d00aa15fc2e8810d0a5e349a086c3c3004617442bf810d2df636f43508db0821b0f0c01185d1021a15fa2e7ce3f0d42388a297d21913ea0fb4ac58db089eb008c30d410d999e074414a839b089a36c202ac3b702b2015408683c31af901560ac83b700aa13d408480f689eb04341e18822842f05545aa40558ffe2164086839b076e0f0c6b98d7900aa0b545cc89e324b2185cac9410d879a04341e18464821b008c1e1837d0b9e043410b880306c60e6c97992590212100c07b80b502b2179c6e78de11b8a168c16a852b26f1085e8da85c1188e14bc0ac8daa821b043401183c311120df41b185cf042e0e6c979925902120f5420180f704d60a0c0ac85e70f3a27d44fd83ed112a5afc36987970a321814a0b85ad1b9504362e78355021a07cc1b183c301e2495caa291b50b821684b4c802311120df49799259080207a4b4681590bce008c1cd86151b06152c27a81d1052a113484686838a5636b230acadb00262b1c29b8a988b9f05541e185cf02b22ef22e7c1550b9e0f0c42c861513ea0fb4ac58159175d18561b181590e75173e0aa85ce89eb332466584f52b15173ea8983c30736056442c8b6f03a20a542268bae85431c4c8ed942c85370f941f38b6a842f008c10b829b05420edc6c742a18046085c14d8e631cd620141e18f9b1baa0f6c1e68a510542357430a89fd126654741a18e6685430a6c011821707863e6c6ea8e63079a294473580230542544c68442a185420f6c385932d03a227e448092c904b10a6e10b80230536173c1db8d908b9f008c10b829b1cca0e6c1b1868307863e6c6eb83cd19220a847349259021203dc1ea8e550f6e169c4528d5f1cca375c64882a11f364bcc92c951303d23ac42e746838046085c14d8bf90786054c6eb45d180461fda14dc21700460e6c14d81090ba20f0c6e8925901ee39841ea917b1c9d174614d8109042e008c42b83cd076e0f0c979925901ee0f5434286832a2602d42e886ad1c6a320415087028d07085c1db83c30536042407b925907aa1a141e692f303d21a0a342c023073635d46c4917b1b191a0e1e183b7079a215c10b802307361da4b1185cf1eae45ec3fd45d18bd6215c3ff802307361a0c4fa83ed0ba11a0e42b92191ab64abc6a445d1acde587c646429b842e008c1e1829b0a4725046e8429b80460f0c1db8217053635d4177c15317450a6e01183c31f36085c14d8023079a0f0c17795130c36008c1cd82a10a462fd43428d5a8a475a0c10642ef928e374c17796fb1b7a174495742ef976a16d43ff86ad1a4e0a3407e83e526ca0b243d88f591b450a6e01183c31f36222c1db83cd042e1da41ed829b0d06100c0a685230146420417788171ead0a6e011839b16c228fc64687d3068e0a6a341c1150292028c3b483c300460bbc3418817868e0832177c3db17ea2de43e982ee8ed30f0c1e680230736251c66786dd03a20a5c99689f511f20822356c6ad1a4e278c1f287688d5b) (q (ReplayFast.packedGroup 6 0xa4c1e493bd06b641b41d7807d085a19d404f872f013a110c32a46758026250a32ac155146a18045d38a3317ae2e4c40283390bca298c3818be30b5e03b49f944439e5e0a4a216c601080a10b40788155114910b6397842d00262d3c3dc80d502aa282a216c7d30b5a0f041ea8847181a23c203ec293277a037404e835b08862d2c5a48155180610b4208807d1159110e3978293277a0ebc32a860106b641b4202844313b638b232ac013150e15de3dc80d488870a4c9de809f01e2027435e8155277a03c42d68a3b17b60ce49fa80a313022564a8589a117cd0ebea6783ae878f0ad4afe436b8caa0daa149c72f05250a3e1478e6486d719d46fe85331c410bc6996870b053a303a15cc9db1c410a4e1e3835b057217cc639829317220aac0a282f11ace2a7c54e88f5195a35046b480d51a6a0a7438585390db60f543b191e30ee50bc61ad82b918e60f1c2f9829305560514178844324ee214c1b5444381ba2e4460684431a6e56646a195391aa9110e2bb87d312ce34c41ae8ca70d2e14fc36d870b088515de69c8d45011e355a1b5c35b057231cc1e385f305260aac0a280dd1722546c48e836b195e350c6b593971a9a34841f3906a86d70dac4b38c0d06ba24f46a3436b9a8a32c45478d4e85e30bc454f8a9d0f7e2e4a178cb9105e224bc5c38c0d172a2e240478b8c85e317cca8d892d17162e545c4893d172d0a4e1e3836b05720aac2f983c7013e0a4c0a2809d05e22d145a38d131c5e39cc19c83e90fb241ac4a08e4885e30d6c15c8c73055617cc1e3809f05260bc408c814501ba02743eb8345065a15dc2138c0d25f21ab43b380790dca3cb4715845d1cb11d9e3eb8af71bde2bd46718339123e25046fb46ad9c161b9473845778fae0f1c2f9814505560d6c63985bd2a3618340ab94430d5a15dc3ed891f1c8e39343b347db80ee2a0406a476786b60a7415a90aa8aef2c2c7158cef01aa0a7438585768d5b055c5a68e711a2e035414e8e4d0aed0bc6356891b05e11ab65a28b470f7e3002178c7d70d5a24bc51b8a3917fa2dfc6028bcb17b20bc469a85390fea229a356c5f32a3624b45bf8c0517ca247c5ec4293878e0dac1e382b90be6051406e809f055602741ad8c730526046449886ad084e303497c832d0fb624fc4858a7712860fa43b392f51c0a387c72b494380ee29ec06a47678db614e43b3493f9bda2c1c7148b0919da01e429f8339053a275405191848fb738247188e6f16922d2c68a8e5f00f2035414e845d086e3c6a356c9310be60aac1ad8c7324ee16f4a8d891d0c1a1f6c28c893f0fb2250c3568d0d123e3912356c5ed0fb21b6c9858d8719ee0f9414e86ac92870d6c15585f3078e055c04f8145013a2c1c06a8339086e5bf49e8806b2aa524fe7188e6f1a2a2a3c7254931878e17cc0a280dd013e0aac04e835b18e61f5c1a2936b126230341ae893f12ae2c8c4a18b211299255e06e936b127a1b945768df115d6253619c894181d64fca49fcdfb0dca396a498c3c70be6051406e87d7068a4dac155835b18e649dc2de951b0c1a510c498893f128230344a1ccfd079a38da4a0c2ab06b631cc49e86db181a2f446799109053a088c855493181ba4dac4988941181a396a4a0cc0d1c762a3c681493182ae38547168b0f19e2035414e870d0aef10dc855429385720aac1ad8c73052615dc4978bc917f62df46018bd70a7e1b6c3b3c3e9053a1c2c3ec8c928aef17cca8d892d17c62fec5be8a8f17ad0a4e1e382b90be6051406e809f055602741ad8c73128224bc498890b0aee0a4cb398c0d17d515de4a185ed12ce1b6c29c876707ca486451089f50f62253c2bb8bc315fa2dda4a1cbd516e62efc1f48afc92632f345ed8a3b147a2ffc498808f25120ce46c180ed17e124be2df931714fe24ba4a0c3c70be6051406e82ab06b631cc2de951b123a1834496851912621d9c1f29673127e250449e83cd16f525066068bdc927f30341ae493197b62ffc5c08a8f17cd24be92c87bf086e583a496ca0325e524762f9951b02ae49dc1ad8c73078e247469a491f87d241aa48ec62d02ca05a431d83910dea10dc115491b90a64c5c11245778b6e1bfc2bb85192ac1245614e870b0541211e2a0884692170f1c1f983c08f2f150454847678fb22e945b68b9d0fea0a7436d86ad937a1c2cb8043c186b6327215ccc0d05710aae1e3835b05565cc215cc3c706b6242c15c83c10ece11041f9879702f21ab41e8928b0d09242e1ad88851d3d08a636d822927e907c667381f092131edc510490780fe56ca482c48f233923fe29e93c691fb0c2c06b830291eb359c42b8d6891e74e4c6c848f18bca178c1ae48eb9e4602fc774470397ea300c29487030ae227c246fc2592271233687483692101231e12c90e49037206c7b0451d8c16147245dc7d310aa4daa458c5a90add0ebe04f88f10b36165c2c8890b075e0fcc1c8809d298922b67048e5f18a638c2452c9db17a9228e3e987ff10aa1edcaad935491431f5c03a489f821a0f2a44dc10d1a0121d6389939490e710c487c48678c6618e4396850e909b22348b248478e164e52422c3d501ba59ca41bc3d52ce5209e40387209047451c1b3908c902f05ac0b283028d770fe435d480f8e7243323fdc16b0c5a059431f87cd06051fde5c8886310ea35a21cdc39b10c621d46cc47f587d2) (ReplayFast.packedGroup 6 0x2b5a1ecc3c310cd0f2e45e8a18876305644904381840e3fc21abc7870ede143a16ac07d2ddd0b26340894520be07fc86d42b388420962114c01d005a19041e192f280eb01f414a801580ea0554114801516d108a62328074842f17e422d856d01ba05120cbc5f7021a547a079c5ad29bd00560798947002a12c20b0d17b0832316200ac015128e03ce0ac807481570fec0cb84788133168c2f18228802b1cbc00a809914a20296a67876681330054a8481611302185c05587d90132440495880a516a24e845ae870916c60acc0798b6482c301d40aa809900ea505c00a80750a6e54245ad40ab802a0294a848b52802b05840558075002a0b2461f8c3705aa30e4756821685ab1f6403a85a30bc6026429582d507d221d216ac075169e085a164c01500ea178c2d187d901320f949e3853702aa304c5ad401582c201d404c8b91183e0054a0b85371849005604c89810c2e005460393410fa630ba00ac099148a290c15986bb002a005c0ec8a5101e630ba0b0c0750b46178c04c8161183e150430289810c2e4cb4603807705a905861648a510ffe05843ec80750b46178c04c85410c0a1c0c4c097bd0c2e4e842c48c38859305845238a4900ea168c2f180990a8218144c0861713aa4ef403b80d482c31f6403a85a30bc602643cb40ab821a058439780750bc6026405589271302185c1ab89d524320b2460443578132307c9968c07059301dc1e541618e5e01d42f180990156249c4c0861707620fcc16483cb02c10b560a693a1014613fc61342c980ea02644ea95092f75058603a950902aa2d42079c7d31302260c4c2861707da254c079833f26a902ae60980ab080a01d42d185e301321cbc0528b530a7a18144c0861724322d5424083b107e65142079c7ff250e569416a40ab80ea168c2f180990f661f640528b632a122d3c61f83e711fd02960aa80758156008c0b08381128e0b2437983d901ba01d4b39896711760f5419f844109020abc51f83e90f6501d605582c90de605841ec80dd238225ac8db80f30702251c05285f300ea325c50396ff16d231d455b8c7e80eb02ac16486f302c20f6406e91c10d46274c4b591b70f6e03cc1c08947014a026429f88a1121a01d46198b690b0a16fcb43835687b314bc05542c987b20b240558381128e298452f8c9b014a17cc01180990e5e34d40a28c2f1882037490c89f50d46492c63843d98d7a02aa079c0ab014a16942d885b3059203cc5b2438187b20e023a4d3c3078605321c0c381121d0f6652680aa87030e041a383d90e92311405586f30be60584011809905fa0514bb28c328e9302ac37985f302c2008c41c89ed12da59640a243d987020d1c05581610de6294c2058c58870302ac1c083d92cc2282437985f302c2008c0a28845076d0f660558b690a5e03bc96992f2870302ac52680ab02c22da45aa83db073e0e02055c3d90eaa1d24b618b6125e6496420180ab0e9e02823aac3d9187a1d244a38c9107b60264a898c8d147e52ec3ae89e713fa5b0c4998b6108560e7c3aa4749992232343978c2b0f7e29446098b6107b230f404c87490963303416443d987b22d84a84894707b22d848d292590dae30ac1ea8a3f1922279c6468755068602641bd8c5913fa0b2449985f72c8212c23dfc5f90f7e30f4a9683d916c11efe2fc810d191a026463694e10592169c2f48c130e5e4ef4ac18b611856324406e85910202166c9b1834524321a3c4fa89f70d4623242b6924b0252116c95d8c5e8e931edc9b243d987b21d2461543d9ad865484186810d14b20fcc3b383b7029a4e6c9f296b106c226ac1ad83d903911d9e1f983b727791d761a38b6125e65a3496947559cfa29423a7c03f009650541648c9101e249640978e7d191a0f5419f8c5914a11d26aae85ce8e07179cabe438182c245ec37941e583ca0e02379c6bd059103ce07980a5092623b235ec0a509264bfa164c2c90d7a32042f98023028a03c40a98b5e85931af4640816119121ffc0118a5714aa02644a385f3014a321424985b11a6a1efc3978c3b16be0514614921907ca0374081834526c627dc16488c9190604a4441848106b612847ea46bd88ca05545af446598261192221c291088614a2356c20503f241d483d87eb20c91a064a281f7040a426233ad7230cea40940ff8fe48ceb07ec10390988beb17d43794655adb643748b7875d22c915de2bb90c921a21cf486945778aee1d3c3a190d68aef203c8654529a2b61d2c3ab916888871d143ae915e879f1d243aa9168879307fc7b54297852e1c2c0e8932d07ce476a1e3cca51f8207fc62143c1a92a25ba1d7c09702710cb659490a2857322945fd407d80fa214c19642b58fee356a155c8f31b190a4e2ed8681244d0a3e91393e684b72444342407d86b60a4c03e825b078e02745998b310e5e4ef415580d51ab6388c04f89431cd20f543ec906b134238fa12dc29300fa0d6c836825b078e101415c425b85260d6c1e3829300fa3cbc1e4809d06b641b439793bd05560ebc04f937308860a741e082b507aa0a3c385935113ee27e44a988b51202096c2da83cf068a2a5454b8d3d20d626846a443cf86b642ac9948c770f62501c1e7425b8e160a745168a2b0a520ce44dc80a30d1e096a147cd5f17f22cec59c828f068a429c4d0854e888729cc0098576885b14e43b1407d8556)))) (q (q (ReplayFast.packedGroup 6 0x3ccc8899115287a445a38cce670742363215ac2b50fee4e1a388d0f30fd644ca1ddc71107764342388c1f7040a423a160c2c10e2207fcb518fef21451c4682e90510fd6415a1f7c1ff1e110eee0ff905686a30fbc1a8973b13ad0aae1dd82aa865f47c419746f382f20d4c18046f184b244fa35ec1410bbd1aee0918681a92201ea055c6cb0961004e00980aa83cb004c0f2429380260a4a147c013051d190e00993f28c83004c35d41178026045a31ec01329890ce600983388467004c11942ed80260bb231cc0131b0518ce00989a08c57004c4c54621802626c22f1c01318990de600983788b93004c91145bf802634d22c4c0132c7d15b600992888aa3004c449452d802659fa1dbc013076d0ab600982ac81ab004c06a40ff802603fa0ecc01303b1145e00993248a1f004c913441180261042281c013235513fe009918a8963004c321402f802600ba240c5eb12110b1e90c82c72b1511e60fb95508583434416090a88737214cb6782ab87360aaa232c465203607ec8474465840e07fc7ef406588ca400c03290b488cb1194100820721a1119680d82051fd911660fb8ef2878301f41e0801488af0e2422044558cb200f424e93c12e09108e009871887f756ec5fb43d397221b7c36e8d4287973a4c2ef43bb83a251fa1d8c3bb076214842958e20877714b429c85411c1d0ec671e85371c210e66086907486af484c1e142d58de20052164c9dd0029055e1df81568543054c51d427b8c7618b430685510c1d08ae115896f0029055e405949e813b004c0cc801f00d60ce2044c2592ef100b604e801480571f6448f4025802605a49a6401d84b2446a009c2d500261154a0a94eb0795004e01582a100260074438886d167d007600982a1005600b45a388771681004e0ab801304f64c5c00e80250be658e4044862b0c660a84358802d06ae0b241dd83d300f20e647af83b1168d0f4e13d8157002617ccb1c802d0e222bca1ccc357077601e41cc43bb84f6004c98b802d105a28d21ccc35702ae004c13d9317003a00942f9963901120a84011802d0c7218ac7a0881d0dea3d8a1abc157002609ec98b801d004a17ccb1c80890c5618cc15086b1005618f401687cd08aa45c47b391570942108a150c1570026151cbd0827b80561014016888700265bbc0ab85470a1e1dc40ab80130a8e143c393862b267600b431980250be65c942138a7705fa06643d7402b805600b416a8ade80570b5401588cf15b500ae01582d5158d00ae00980230c7a18ac01687cd02ae116431c8457005609ec2a382a100fa005437e8cdf0dc2425c89e81f705764362150c50315b509ee01582d515b621a456b402b85420e6401582d506ad00ae315802d0c721bd4009802302ae115400e8459005658b42a191972676143c137827b0372566a1ccc62b005a18e415086f5002618f43e6815708aa0b5456b83570db658b499d8b1b037e43621abcadb159e2b040478ad68543004c0ab85470a1e1c04150835711062b6c5678ae715822aa4161c2c313b10d5e15081570026151c31e862b005a1f3422a863922ae459c27391750dfa01f4ba442a1a4e2004e016815708b20b54a7b801306ae2b7c56d8acf158e1edc38e8ac107325ec4444870105410e6601682d506ae2b7c56d8acf0f6e2b1ca7b863d0c561f3431c86f5111e238c56b42a1802600b416a94f70c7a18ac3e6815708aa455c15091670c42151457c42a18a6e004a0eac1d505410d5e0ac8012853304348a24013805a0b54a7b8b1f16660eec569863d0c561f3458183d30732004c14c835707f622240ab845522ae139c22e91670a8a2bba1abc02d05aa53dc31e862b0f9a22241ab90de87f700b416a94f70c7a18ac3e6888922e90f4e5818b33005a0eec59b82d529ee18f431587cd0c722cbc37a888f11c50ec601686970e210b26016871b167d0b063f590d88453043468e40a1821a0b22016d6ef07a601f42fc815704520b04b1e814501ba0ec41fd8e7d0142004c4338519162629bc016842382a62872016ca5b005902860ab845908ae02d48ff402d81420074016802b004a29e451e89e50b910fee31586330d622b1c56b8e7d08450ec611481572c7a0b04b77807d299e0ec40098867163614641fd8ae715b62a9c56b8aff15810feeb77807d0452055cb1e83b1163618e4319872d00260b042fc80a108aa0fec49a90c721ba054c57c870b14610fee11496ef076217e41e99339299e18e441596648763055c2fc83d32672116422b80b50a2e05340a482790b2226244158b1c84535bbc03e83b104520f2a1d8d6ef002601f41fd8e7d07610fee2fc93390ffa533c0508ae715b62a9c5698ac70fa60f9c2d688f12b010f2e1d883ca87b319d417f883c8583055c00e8459005a19048fa854307b2465a050c0a110a6055c2fc936f05aa0b02050c0a1160a0b545848877158d02864298157003a18e431e8641005618cc31583fb298217c4b1c86b1262e1194211807d0141119631986410c7a18ac31c94c110a64c5c43b8a6e88470074012808908aa2b6c5678ac114321a5c22e884a87f7108c4298157165e2c8c2f8963915e2117431586330d622cfc4298455003a009498b8089146201e47a587ed1e5a0d6c1fd44238c7218f432086330c561804a608b3f10be2d0a210c421083a108c8794421a16e106485443fb82a6) (q (ReplayFast.packedGroup 6 0xb540ad857f107a35b43fe87b1271e4c349c4896508c611844ac85fd2c9e4edc09d813d090a1c3c44e89af0dc50cf63e985f306ea24d419e43758a5e0374938885310fa24fc6db8add0bd2492c22e80d507aa582a19ec7d30a5e011c06e92710be6183c308936f0b2214640a4814b114e0f5419e8dad12da370c925837505aa15fc4b2868f0ffa185c15b9358867b17cc307859102960f540a480910c22146429780dd12e636dc562815b1ade0cf466480b1127525ce3e985a70bd2492c22e8e0d2f5a582a4b6cd9f00f22ec24b4ccc700f22dba4b0ce771de9255e029895703ee07fc75c49579d6a07e47634927924e3c6a4a6cd3b1b41251e77181ff1dc125163e68308928701c401749419e6207fc78541ed83da25047eb820720d125060fd81ff1fed207640e8e8f1d2a0814748481d903a08041038eb8903b3b1c1018eb4903731f40298ec703fa3a42311c623103a206c7b3481d903220747b1493f9b6e14cc6d442c385864a1a1f8cc5907e259ca20fd31b083d24ee07c80eb005d24c649d893f12623bd249fc203040a3bda49dcf211dfe080479d4931840e3c62497c361038d24b61009012924f080477c49218402404248fc0eb01f2009248ec6b9011a59a23abc09100d600ba33ec3c51b8d02ae33e80aa802b0b2c00a474b923a1d2c3ab9172923b458c39f916492371eb44084911865e234a02ec2c700ba0de2487c59b029524361e183389217098412f814c9213090c0e44901a3ce19941f1457781b600ba07dc0fb0ab603fc294c33900da18f21dfc80b077e0e52088c71f0222100a221c57708861d4429448f585fe0ba490942db85e60b6c909485b84b23b42305d67907c510160ac80888573027c211418d97fe0ae45db818d174a101404482fd1722182c5fe8bfb10c2202c517852f01aa0ffc5bd83df0fb2011c2f98bd500be41ac01689008c17101415c8bb7031a2e9451780890a5e03541ff8b7b05fa2e441ef87d901ba17cc409885b22022ba44fa86a32a422fac5ea906b24962f842a18bc6831b10145ea82b9176e0f6c1b18a2f011214bc06a80470c162dec20188f5022a05240488bfb0fa60634430906b17fa24063198be08c1702242978047145e544c5c8860b005a23fe19c88f381d60f0a305c0890a5e011c2f982b9176e0f6c45381490b22183c429921913fa24cca86834317f5101647982b9821e1804202860b057123d647f88f50112043c8dd92db17d523d647a872f02b2372247ad1d711e923fe73e8beb11fe492404448ff9cfa23d639788f382b22eda476c10d009d238e6d989db1bb1233e200874883e707cc97148bd83e63392379c1f32be90056379801480bf07cc02f48ad83e644421d7c1f3075d17d62fa801491534ebc00a407d80fa00522e7c1f30b9d0d660f98358914f07cc96948a583e624ea450c1f329610eb60f983ac86c307cc1b041eb83e607aa44fc1f31915038e0f980e283c7078c00a43bd877a005230ac6150029224e7198014912307cc758488f9d42005243ac1f319f121ce0f988a890db07cca4a41e983e607a21dac3b500290de61bc801488bf07cc22f486983e6224223fc1f308fd01be0f9806e90cf07cc625484b83e65e72422c1f3240920e60f98c18905b466c00a480f83e65b5a156c2ad00291fde0f98aa2803707cc00d457f8afe00523fac1f32b591f6e0f9939e8f7f07ccaf747b383e6568a37ed56900291bee0f9940a8ddf07cc94f46eb83e626aa374c1f3236105be0f9816e8c8307cc8e6417d82fa00522dfc1f31df513fe27f80148a471bac00a4227844e005210ec21d0029084e10980148437086c00a42238446005210cc2190029027e04f8014841f083c00a41e183c200520efc1df002905e60bc8014857b07cc15e44f78dd2005215bc2b7002910d60f986fa87c707cc37e41ef83e607ba163c6ef002905fe0bf8014827307cc09c42a985520052147c28f0029043e044810f10a60a6e27b840c821f148c04485f3021e0b1c517872f0b7e0a6a163c76f12690a6e2f9807d002a008c2979583008e006c2c881090c8218345ff8bfd17aa2e945bd829b0a320e841f1410f80fa00540878b3d1cda39bc71485bf0f660b1c6c9410f80fa1bec2f9807d002a008c3d9852f2b060d1400d94b1008e164408785bf01aa32e42068077086e10d414a905110e607fc8544523811226d427bc5910be601f4011958287c70a5427b40898a4602243d940a584b243e2044c52301120fe4044889f0a45022608680a51cc6148c03e80151a0a0a543df8bf30fb6362ca4a83a107c602223edc07d07e605341db92d30df6322c01f835b1f811efe3ae8522814b148c59680a50df303549de40a58fea20242ee83d51cc21f6c291810d00fa02946c596911c9e169c71085e91cca20143e98e7b01ba011c96983f90f7e55dc3808c2d10a21be44fa92d910791fd62fc8523277a148c03e804700bd1f6e7108523080a214c8f940a5814a148e2918e648f7f341471e87310e2638f42a783b11f3d148e291810d1e86393c710925907aa374473e8e631cc231640c683431b160ff45c847af821a09623cbc10d02891dc60a0917c8edf1d7473e87679536223a3aec07d182502260e8808920dd1616290906b0b0a2c423aac0530eaa07dc0fa8e908eab3ad40fd8e8e8e9f45dc049822a8e5b17c4421471ba072) (ReplayFast.packedGroup 6 0x1be406a83d08e071c0c0614611855e10dc308807c8bfb10dc2fe807c8ed34f0c321814c8ebf141c0a64757985a219a19eccc1067a32b21a4c9411e55087e7ae8f3903fe3c4a0c2c057024a0c4c1a4821f03091d2e21b807d00921cb6453814c8e1f14641d8919906d51c0e06083c8821f180408744db8b2e164c2b08942895716342c88070882f12ac26d43c99ede105c10383c88187030c38181ff040e3f72381d08b03f6405a371cef303fe3bfa1e4c3c91edd1b3e2978047114d18e684a913b03f64082308c8a127a205322fec01b0bf7035429745b790da16da2e5c1f3028916de12487ed0ce9119681181ff040e3f8a124c465049115fe45695a08aaf1da4ba590f10fce43da28dc0270032232a27ed0bf215d12ae25581ff03f64032255cfdb040e41fa242c07d0fea0f021d9c07d076621d2098c62f026104f641f813d107904c631b81308137026c9ed822a88c7492c9488cb488c3011c3d9409990de0262079c85f01e5075643781d483cb05a40f2444d90b21c0a178c85705e107ae0f5807c880f21743674375a83a08aa1a8c75f0e950cf60868350863f17ac451431782ce1d5a055c16901550b86011872c83c713dc0f142a182d61ea425841b78092232c11340f790ca03da0adc3ad05a9051e086844c827b201c2e441318b92143c42040fb8a5e03ec938813d2b7204c407883aa827b04f407d81970276214cadc81310a5e49c40a380f108c5051e29780dd0f6e47042d386a3062e274c4f496252cae04fc6c082fd1a7104feb398147080e22ea09ec0fb027621f442995b9026214bc02392711c0e2bd46f78e0b01aa1f4c1ea80eb01e2109c09f83c30c86338c8358df681f714bc07880fb032e04ec43e95b902620b84297887d10a604f40a98bee827f14bc0238023033a1e243c1878f02b600b4049829f12de0bfc17982c0827b04f40a98a36827b037406a83d5063e17a4299924b08ba054cb068c0481f7065c09d887d10a656e4098852f008e037493880fb0b4a04f43db91c10d46274c5268427027e03ac15081b706710a863fd833f26520a820dbc04701ba035432183d52ce629e428d8460827b03ec09d95b9026249c429780f1084e06dc09e83d505ba053406a87770f1e1874bb341b78a5e03c407580470a8e06743218153146504f609f852f01e203ac02380dd027a0674051833c827b214c28c87890f1e056c051813d1c262c1c623847d07861ffc9478cec82b74fb419c413f804600b404883a3033a1e3c17d40fb827656e40989271004603ec016809107460674979878f084e0bea07dc13b10a614bc0239271027e056c07d97252a964bcc07392590a8e0d7472f8b2507860f5471c87ff0bf503ee297804717ae2fb45198c030b6e1bfc07680d5067203ec3ff854707860f543e78be325262df20add5b902a604c209fc13b10a656e40988a4d02a614bc0cb804706ba289c5f880d50ada0ce43e983d501464a144fc80eb12be18e466e8bdc827756e4098852f008e49c42f993fd0c1e18449b789350b2214640a4814b0146229c1ea813b06ea0d74242815317ba04fc66e81b712b6257c4a789f9233e4a1cae7413f86ba2fbc5ee815b19ba2fc409f8ba0890b4ff41ba85f324e224d4adc813108c7054c5e14375827617cc30785910a5e011c0a488a72b7204c41ba85f30c1e16440a589350a5e0374938848508c6054c5df448587aa59cc21c44638be6183c2c8814b07aa05242d0936f0a5e011c06e927108c621843e9848515ea37dc83580eb0786338a242c02305aa15fc41e87fd0f6257dca8044638be624d4938843982a62f321bac13b0be6183c2c8814b07aa14bc0238149114e028c49a86110a324dbcadc813101ba0dd4925845d0bd225944b589590c2e255466e84ed0b9610e4430846182a62f9a21cc1532a022f9a1bac5f30c1e16440a583d50a5e03741ba843910c229e221cc5f30c1e16440a583d50292028c3088519126a4dbc297804702a62f3c50f8bd908fa15fc6c287fd251e23cc5b94375ace629e209dd2710be656e4098936f27fa17cc49a860f0b220524051813b0a5e03741d5833d827a063e0a98bd6827b492c4b2895919ba054c5f1413b82a62fb2098d2710262369c09e813b1bbd04f66da887d240e58f49fe8bb91b8210e46e5413b826204ec0cb8dca827704c46da85ed24e2369c56c818f0a5e011c06e856324961174239896b12aa13bc8cf802d1b820ce42a380b32e4a2ee4a7180791e9104c629780dd0276204c0988563027a59cc45d83d5067e1fec06a413d9b7249c42978047027604c43db813d1b564c3c370802d15c637140c4c56d067203ac31c413d826249c428d8daa826304c40cb8dce826314bc0239271032e0d745668da101aa0f5494389f513f2253c4af81311b76151c0ce8091016624ea098c13119ba028ca824131879a04c4016833901460f0c66e8cc6827704ec09e87d30312065c6e641898a5e011c938887d243e481cb1e93fd0b2216844a68bb306ba36ec6d08149029601e423e84d70146229c1ea84fd05aa15fc4ae896312be1ff44a488b713f212ac06688510d1e3a9a09ecde310fa062209dd271027636ac6f1887d240e58f45de8dc5087236e209dc5a70aae14bc02380dd24e217cc39b8023067a36746d48abf157617a443e921f2c7a18442c88d9f0a32052426b80a3114e))) (q (ReplayFast.packedGroup 6 0xf4408680270456067c213807d004e0f44086822b03720d6c22083f300ee0fdc1fc87272a0a05240c185910b3608e410281ff021e3ddc814825320b60f4c3bb84cb07df065c49b43d387a20434115807d18ee0b5c827831107a62e449de86df05fe0b046a0423987a204341ad844100ee060c013807d07de07dc7bd823920590fbe1e8810d004e0d6c2208077045601f482c9033048a1c9c7c042f3a0aa07fc859424d87de3c62087c3d100fa043c0ff90508287115c21f410f80fa043487984a50861027601383d1021a08ac29782f3004e0f44086822b0a5e012417382ff1106043c2f9883f08820934314863101d613541fc83f7013a31dc0e581430c865bf226ac07d0456255c0d086b12a361c9c8d7828902850cf60fb8f14849b04341e88027045614bc173807d05fe220c08785d909aa1c9c0a1c441045601f415181431f021c5486b90b720b2428485481b9033e0da412682c120660c4419e414380fa01dc151822b028607fc356905b03721ce41dd44d58bb20f4408680270be601f439984d51106255c41f87310d92546c258920f0dde58623a2d4f1018e3c82399c02707a204340bd822a8d5b0a547bb829501723c220e8c1d121c24184188902c890b032c85b4479a16e44cc3a2913a85830b0422b86ad08f21c4221fd6a3087e436222bd6a3040a07dc84b443f83fe41721fac10d07a2115c21f83f505be11021fac3d1021a01f404984570f520e2419481e90e6612141fa874e88af009c1ad84568e9f146c16b46778bf21d3a22bc3d1021a08ac22b83d1021a08ac03e84850de618dca45940880231e7c00845678cee36c2229c453199e159c6ba47a58f4a2ed240ac64306711cf60bc83b50399079608683ff113607941ca45518ada178a1f3ccd31af20f9c6f043518aa25412183c35121b6437439e90ce84af1b0440840238e6e21ec011885304ae4c5c18342578046095c0a98db484af054c39b887b0046214c93b881510a64ff46e5845d0be6183c2c8927725f25e8408c873700f21534297842702920374286938b0e823d32011c73710a6095c42e887710f617c4011869724e636aa011c85d188e21dc42580231b9d212e39b8d6310f51ef61a982d68047217443b873710f6214c98b8bbd0046095c93b87bd102a037403c938a8caf195c32c9152908703c427a483f82ca05a411547fb8c864b3a393c049114d1be6405880e8dc71be41d34467818e030a103c4670dc6081c0fd8f1487c718ac1f145158e4e02d428a47e990b63a5c1038ede8ebf410483b8f952f2e44ca3abcf931ee6251ca1e8f8e8e9709643a546bf81261afc1be474ba27e237c8939047287a3d0200ed00f003a081c8a5470382d618fc4a246f98a4214dc33b8e3f10c2390a365d4af099518e612c90010f1e402a26cc4d90c711afe2fc96cf11791a2692c826b25e519f66eb815524b22ef2327c10d049118ce0868ef68c2339b415d8dde8bfb0f4441c45578aae174c0ff89df21221fa484945d38ba65a7c88587e72209174e2e991750fd645b22e9c7ed0fd245aa2bfc3750afb1b2c35f822a88b3043400341458bf203540a2444b805a027c3194445878604be016833881030d540488081025e10de030802e878b0d0c62c438b821a210a12dc3c5138619f2091ce8b1d7a048c740404d82f2096c02685db0ba6017a1acc02d005d096e08692f0849f193c12790270fda4072127c7eb0fd2407a108c96104020d62013c35b004d047e086825b049e084408f835988b23bd212dc25b06b2047c6cd43599cee07d4786425b9f52047c77b424f840207ec7d742119f4e07dc7d24027838a093c2bf807d004e10d440b88730cce143c3ed84b10d86219c02482112bfa1a242fc810d0bbe1b0c4538b2b0e1e17f4760424f84220714344857f021a0e2c2254211838a043403e8027086a17e42bf8437102e21cc41f850f0cce235c1fb825a838b043402ac05507a2111202ac10d0881009e08695ed07a252cc03e95ed10fe22b41e8857f021a11041089573038a01240a088cb00aa009cba8421180fa1d542be41c580fa2284af687830efa21fc1e8857f021a051402388cb012a093c0e281cb042255cc49b84d50d82538c63384cb0b2607ca127c07d0c2257b4450887f06b2093a308d5ed0bb30f4408697308aff04342bf88310bb2112a2fed1e700a607dc75b45d9821a15fc2fc8145021a15fc41884450d12198c03e884b105e17e402382ff0bb21b0c37391e71956216c02981fb114e1c3c5958e928bb301f4086857f0cc6534cb73457f8cc601f4456928b0cc601f41f1810d2b9a17dc0a2443f8bb210fc1c588310afe01f22ecc3d100fa043421f838b10621d54331807d0baf0f8c2fb91e68b970d6c180438b87a201f4086835b087e172c289875508820c2c0f9882b0bae57cc1c583028baf144c8f396e68b9721fc1e8807d021a1d5421f835b088215f603e830b060605040f991e70716246a289c833086910fe1e8843d821a08aa1e8c43f07a218443a582af087a01f415d857d0e06497c3ab882b0bf2172c289457d857617f40f58884887f18442fe84370f1e10fc3af857d0bf222122e5c5d90b9510fe37c8437087e10f42eb814501aa18ec40b88292ba11fd604895768df30f4421b843d07224f9406a939a87a31d2c1578437087e01f40b487f70126016c2df86271836) (q (ReplayFast.packedGroup 6 0x3cec01c8013200a1c0404880f500fa040410788d320ee0cbc820816700d6069c899867303460adc8798107227e2234086913f0c0e24ec37e4107821a12b420a40f5821a03d4879835b057a20e4378854710d103d60868f3b067e049407a83d1227e271ca6a81eb044903d608682bd10721e3437881c90a8e090a070c10d200a032479d80350072004c1168267208251bc47088d502020824068c04b114d032608680d100260324048803f1195032608690050c9a05c446981a520820cbc1bf4039821a032479d80390376043406bc485225500e6086801301923cec8798061200a035c7e584f5007203d407081ad2e0e0e0c89e86592242130ca118045257a15cc0128107026506b608680c91e76004c8028fcb0072236445f95cb07ee04341a78fca81c3043407a900501ae3f2c01c801301923cec030912b0e0244cc2e2864d0ce65c1446c88dd061622fc4bd869d0926127489080450cd211dc95e80250ac6046406780e081eb043480280d71f9600e427a801301923cec8958701007e0fdc067843f2266171432686732e0a236446e830b117e25ec34e8493093a4ae489081190cd211dc2b180e081af043487980c91e76091c89983af11a60f8408680c91e7601040098061035a009482080cf01ae438c18881bf216e03d4470831523c252121d7c10d048e44cc0648f3b23e206b4820810d21e6004c1d782eb21c604740df90b6887f04341f0c1bf04550ebe40b88fd07ed091e086801301923cec89590050d1e19343398743062a23744bd869b0d3a1c44123913c862b04340209005114e05c2123c10d092612742ba91208193043480282470192043489587012266171432689ce8193043412380c9216e40140d39041062a0dfe1079076862b00d419788d324c9091e086912b019242dc18a82470026098476383af0dd2189c0d3904100ae401401a883b2242196424f81bd21e604943404247821a40140d39041006a41dc1238125037a43ca123c24728de239c45586b900ae01ec293853f06fd0c560869005006a44ac38091330b8a193433984a3279d032608680c884130f848904101821a3e2c0ae91331f124482009c10d0026178485b4013821a3e542208f3b0026083c83b91fb11de226408681a5087d03460df91328027043438084411e760a447ca90051d8a3b240dd80d1034a06fc879912b0b8a41048998f4f00b2094c32686b30d725e1469f9077041216c43f287eb093a12640b4805b0de623e4461913d22420ac408083150cd2004c5c840d1821a110479d8f95200a06fc89981a50c9a4104450868b01a24482220c073021a3e5405c8f3a887f515c82043f5af421bc20e5c051126e072c916438f821a1d540f942ed821a157c3aa81690d8a12c2168c76d2d8e152a159c10d2d49005e29186c10c7617e4450805f002e0762110c10d203244c40fd908c83df043430180c280675b7c45c80328107374c0aa8bb91cfa0df40aa8bb91cfa377c07881091b6a14dc0cb8dcb282e07bc4c187b1129e088404f80832e5613ba110d2f301e2229c30a41ef832e372c38e8da702aa14dc5dc941724b203c42e0898107aa088430b879d1bc1079e03a888c803b0434159953e80330c2418587ad0f79001e086801d0032571c45383c9000e1e3c06080c28033043400e80070f1e0ac401f801910da081c08684668033006400380fb139a222200ec10d000e03ec00c86771111001e08684410456001c1b0801c800f043400384410456024c40e827703ce0e2421f830883cf024c407864108ca1af4185950503dd007608684410456079c00e86f30c6e0b949e182d683cf0434220883f01aa0c2200ec10d088208ac1c7800703ce1bdc16882ec800f0434220822b0126207441e80fb003221b43fb86fb0b7e1af43c9836106121afc4988389003a04343579759070e0b941fa83a3000d11062208361021a110407d8019094a188c35f810d094a0ac4220805b0c4e024c2df87f710da006407d87e908ca1af41c4830b2f1200740de975905ca052c9e283f50746451489f91272016237c37094dc87eb19f44b483e907ea349a252c10d003220f407d9759070d119635e83088883043400c883d01f61cdc33a8259088220642328207018e030c3c682490fce399c0ac8dde88cb04340dd81bf03da092420d87ed0c21115e0498138888f0434904401988ae1ecc0868457012601d415d8019008e0c2c18481ef088d115e08682bb045511060868464870f0e1c2ea8dd4887f011c4654437821a0aca0f7c31d07120b5c31b81ee800f104c0034431821a143c904440b807e017a1fcc15501110fde01f8091086d0fd60aa8b84879f28343ad83ce87a70bcc8b7916d0e7e4352179caad21b61ce43a890dc849b18b431d86f5107d08e68a3840b2261072e2c792fc8343012c3d941839f563ed40fd8fcc824f1e1c3c289c4821f5dcc1a6407580ea01f4230810f07ea172a087c07d00ea027602487b280eb04341e88027107e01f41158049013a0d6c22083f907ee01dc08782390672052445080950306049c0d0961b181a24dc9e2854b00ea1e5438794f083070f44086807d12ae060c0e587891656483c44285f90d9108e6086807d07a2009c393822a83070f4403e810d00ea0a543a2407587a201f4086807505e6031c126410f804e0f44086822b00fa043c39392f2821f) (ReplayFast.packedGroup 6 0x4347e4423b821a3dca11ac10d206908ae0869036841704347814209821a3eb2102c10d1e31080e0868f9283df04347b641eb821a0e5a0f4c10d20e507460868f78839f043483e41bf821a414a0c3c10d1e1905d60868ee282e304348514167821a3caa0a3c10d1ef90476086913080fb043489c4077821a411a02ac10d1e81013e0868f98806f080c0004027804e05c403e80370092013c219872c809f05c415d810d00aa05c401b81bf07a20a4408e816700fa1d74606807702ea5a7c0d8804f028e04940c680b9018e061c1d08ba117561c2c3f04187980a0a5c5d44147821a01f40278f1703fe3d8a01bc10d037e05c41e8811d02ce01f433a8187006e04340c3835b02e2059c0df807d07a219d40f780f1028e17042a941bf82e20f4403e89a50ba221b20d6c1ad067a3c820d6c1ff040a3c2208ec075021a34440d68e7b021a01f41e8883d05ee0bfc078811c835b04342fc83d110ea01f20b3c1bf02ce17e408680750765059e0b38187011206b403e41bf82ce061c044807d035a05c40df810d07a220f403e8e7d1cf60bfc08ec11d07b106fe08683d102ce061c044807d0bde06b673387190dba00020b3c167055e05c20c8c3cf07a5059e0868187011201f40c883c107a2059c33a885d035a20f42fc96910f82571442088911caa389c40486df210a117470181bf258207b20dfc10d1672145c2db41ad821a061c0c883c107a201f40b381750ce9064603e886d02e204341ad8187011201f41e881b3009e0644b4f81ad0e9a0aac83441ada20a07fc8334191821a06c44e3807d07a2013c0d9835b035a06442ab41ad821a01f41e8804f03660d6c3f687eb035a174c0ff909c835b04340d889c707a2013c1ad819185fe39ec086807d078e0fea0c3c2bb02e301d44a5416790da01f2099c205070102a608680a882573e040ff8f76823b0bac08681ed055e0aeca3f839b0a3a05540928089040e1cbc0df81a5056a09243a681d082370434894908903f64052083c15715660e7456a4105821a0ffc1ca4101821a0e5207ad3c3062e0532070d50504d64f0a06bd18d034e19fc19d40c98f6603060238e7a812f043468e86c502d2024c440809708fe064c0c883e30cc624ec18581a90192030479180d381723e0a064c10d1f323d0405d90bc8183080478080bb1ee1025e04b93e90d8a05a4325847107c5025e3bf892e80cf019c04b849d21aa07dc8494097a18e07dc8434067a19e07dc84640438a1e2222012c10d09fa40ba007c10d001d004e03a88868003043400990b70bc20434000913b004a010c37887772771010e0868013216e17840868025002642dc41f80012276143429780d5018a0a0cb7e8f3a804b043406b8013821a000489d801300fa0f4401286f12f4249dc7ba8f9501721bbc79d4039949a0632009c10d000244ec0eb90770026410401c80431f2a030405c824522563cec3bd81bf007e06ec15e913321e609b433c91171bea103c18988e512520fac873816b0e91010e0868039000244ec7ba88450ef20fd201cc2b7021a004c8208001227600e479d8043225603047ca81bf226619e410d90050c9a09bc03093d1007e06ec90b88dd12f6019c8908097092614fc29e92b90ede5ba40444097821a44cc89580c11f2a00fc34e869f0eb21c4489f913d0cd220ec04b92b906e64a3204bd51b1119019e326849d08aa14e434e4043821a086c000913b03ae41dc0218f95021a48e4802404380c209bc28693d080730434000913b018e02e48958f751f29004e08680012276069479d8013050200e2009c10d034a019c79d4001821a000479d8013018a42da012c10d00ea4c5c3784001800205e40008727021a004c01280010086067c8204043821a3e5485b9077046a1ae400087011d8a3b240c0867b2da6016447088e511d206e48f08f0f12f625f40da913308f224748c890f30e2e13e4095913d05fe0ba47e590e30622034c1b882c50c321e8404b943b0ebe16c43f69307236500960008213021a073c0008013216e1c040dc913308f219cc0da819f21e641040648f95004a44f4095899b23e2061c08e911721c60e240f44025821a000402181cf037244cc0da90f3033e41040648f9500c223d401240c9821a00040b68ec51d9210ec02c88e111ca23a48f0897b025644f417f8fcb05d2438c18880d3058a186430f87a10ab2516c75487ef08fa025c4b888f70415025e08d8104807302e47ca4013821a000402480131e76043405c8f950122232c10d40138362000608680c9045600e40098ec701c2000407a9041012e027c18b40978b56141c9e18329012e050490940f5821a038408080f51e75040608680c9216e00e480282e32476040207ac10d019203840008013107e42dc07a9117020e108411d822b00723b1c1fb96fd0a0e025c0a0921307120c743dc4107821a42dc11d807d002608ac01c85191d8e031479d80612dfa141c04b868b199217cc2fc85f70282448412c8ccf19aa33347e585690aca58ac9fb40f5821a0f540628f3b27860fda000c10d01c2032411590b70072004c8028701045a09cc13b9041222e104c00088e123e22354481815d054e44847c484788003043485b8413018a3cec33d8701030e0c648798001038244cc23c924724550386064810d045642dc1b080c51e75025e04b838d03e1032608680e10192))))) (q (q (q (ReplayFast.packedGroup 6 0x9c5c246b3804e2ef2358c0271af11abe0138d188d5b009c6b7469b804e2e6234cc0271ae91a4e0138aa48d07009c4444681804e222a33fc02715c519f60138de28807009c2014677804e335233ac027199119060138ccc8c73009c6674623804e334230fc027194118660138b6e8c23009c6694607804e3782301c0271bb117d60138dd28bdf009c6e445e1804e335a2ecc0271bb9175e0138dd68b7f009c6be4573804e35ea2a3c0271aed08460138d2683eb16fc108863303ea061a279c1b903820c2c0e081b923720c0225fc7d30f6e17ac3ff94ef256112163e494c2870f009c353850f06f90c1601385db11120df43c884850d9257441c3830487cf009c68f83e6870f009c0788387018e15ca238c2ff0f2d10e63d78546885b0e8c000441188e20ff626780d687bf18b40b2870287b71e544188798878b01e406b4087810e035a1e1c027032a1cc442643ab87fa0b2c18a43478b1204f2106c2b702f20de421e413f9e8a0ad41b38f1281ef10d41d185d681af035c1ef84f3068e293421c40ef8db6000206bc0ef09e60d1c06b83df149a04fc27983470a5e03ac1ef83db09e60d1c52683ab0bb20f0c1068343170e544c08a80f716e10f0e2798347149a286c2978047005a0ce42088bbe875713cc1a385d90acd04fe0a98b9a81df13cc1d5834681af0f7c0778e7d078a17640c688651cf6011c40582fd03ca2e1c25f8b7101ae1c2c4ea89cd13f21b4c4df842d177d03be01383c301de0f1444393fd0bb229341ef813f179117660a983de878703bc52683df02a62f2a077c4f3068d039e07380ef07850f161ef80fb0789159e07d803883e7202c2fc81f30f2d13ce0ac83de81af0f7c06b83c507570f7c52683aa81af0f7c1e28a4d01ae054c50d40d787be0f1439b85f9028a0f5406b855b09e5035e1ef83c50a5e037452684270fa61ec441a92c101d60bfc17581531786035c994954925dd035e2978047149a0f7c1a18b872bc6045406b8149062e0722279c52f008e4ff437f80ed10521dc440a854c87bf009c1ef83471b56369c0aa8bad09e6009c92c83d507be0d1c3e985ad089a39f46d44551874200021efc02701f6369455e85fb07aa14bc0238da701d60f7c6d587d31b3a1d1c208819d02920ce42a6859b005a467415186df0e0231aa208c0a30c8628542b343df804e03ec0118da4859f0ffc1c883ff09f20b3c04f802d0aa1042e979810b0f2e02b420843c582b20d1e2ec8d7f068e0bf46994347804e380c6d183df068e17847004347804e380c1e28dff068e368a1e2c0271bfe17646bf8da31cfa38048d296f724b234cc6fc83d5078917662ec8e028bc3009c6d18e7d0bc117666ff85ef004e368c1ed83632dee176473e8e008bdf009c6d185e182a62f12040d69925e603c40404359813e0d621a3cbc5068e31640cb8df88bb337e47018d7f073e45ea1e2c3c51c0504fe5268bc30a5e037409f8bcc8baf1b840004567804e159c6f98a4d1782054c6cf4567804e05646cf44ad8f0610d2238c4d508e2128c108810c87e722b433185d72b410d6e379843c86a30d444864313a09a1284824427584ea10f214dc0270ace14dc3414235805a02d404f8338838b011c19c4195804e21ea00fc01f119504ce0a9818c812f0c4c187823480fb025c01bc07d026600dc1ca41338266579a03ec4590266436a03ac07d0001009e01380750535009e0ca83f3004d01f603e8739073502be25680ae832b0d6c0e2410d821a065211cc10d0471060e0868182828704340a1424d821a09322e9c10d0ead02be08680ae895b043425644d9821a1362052c10d0149174608688de8b9704343a545c5821a20fa2bfc10d0afd16fe08689608423043410845b7821a20722d8c10d2cf916ae0868638828b04340a2457d821a15f22cac10d103515d60868956843f043410f4207821a081a2b9c10d0c4507b608681ec8137043404d4349821a0d22018c10d006115a608689308263043409840c3821a030a20bc10d082d04f6086813c8acb04343aa4559821a21d2160c10d0581155e086871a8a8f04346ac4527821a223a291c10d0d310b2608682c880cb04340324217821a085a28ec10d118d145e086867489fb04342fa428f821a0a3a196c10d065913e608688a885f7043417d44f5821a5502277c10d0d250c16086830489d704342ca44d5821a13aa252c10d18851266086969e872304341c84485821a562223fc10d21cd0f2608683c888f30434a9f4477821a503a238c10d2819119e0868fe886eb04341ba4465821a4f9222ac10d1fa511060868ec2887f0434822443b821a4492219c10d1f1d108608690ec882b043479a4413821a41c21fdc10d21610fd6086911e87d7043481d43e1821a44721ecc10d1d7d0f4e0868f9087a3043489143cf821a44b21e3c10d21710f060868f3c876704348a043af821a44d21cdc10d22850e5e0868f96872b04348054393821a401a1c6c10d1fb10e260868ffe870304347e2437f821a3ee21b9c10d1d690d8608690ae869f04347b4433d821a3f3a19dc10d1dd90c760868f248633043473c4315821a0e4a171c10d213d0b160868f328577043489442b5821a3ce2157c10d21690aae0869136854f04348784297821a42ea140c10d1e7d09ae086902e84b304347f34249821a42ca123c10d207909160868f368487) (q (ReplayFast.packedGroup 6 0x6120c5c78b0a2e03ec3d7417180620e240b780010ca20e34319800b021a193c28c84a10ce61ce406b979308aa186c4cd91e512f205c42a485aa82e31ae415e845f045a099c1328b910e2e0f2420b83e5123905be319800b017610d43df80b903de21440a24127a93a51ba05dc03100161e1c3c0810c80cb066c0d781b3000e0192052c0c701720f4a018c3ef0061019604580a48063012c45387b300620156103804f81720f22018c665001600c407287870f021ed2018d4af050a1994005848d091212bc07282b10f0a049c9e887af009e047405e80548017002c018866501ca0924005803100ca0a1203bc4d101ad00c6124800b00ee04ec05d803107f6035c032800b02760abc12c8205086a005cb738663052e05bc465804703a60dfa0b7c09105f504ee32d877f01cb5b9c00b843480ef002c0248667119601dc3bf804d1f0901de00580491196199c05d803106e6035c7c280658f06152403b400b827615a406285b7087a03940b8837f00ca15a412c803502de236445f818b05c65bd403c800a83170ca417d82e50dd505c6049814105f609cc09c400b84b200d41bf816f11b222fc0d5800104b2194c01a832d02e21aec00580de82df0004b44825880cb000421e80e502de0f1c0d082590ca615a401a803105b20192072c43d034206fc06b80310ad209ac049846101ae01e41bf805704b200d421e80012d16234c46c91f1117e0394b7a80df09ea0b8c067865d0f5202ac1e3867b28de062c1168251061a26cc23341bf8ad209ac02b800104b200d421e80930926232c023837f2d16236c4559404836f17c441988ec82c70c641ec84a10881051e14f82a30c0502ee0a380c5063202ec21a801703e65b9c11e866703e9051e07d87af021a031402a8783017700042b481f900921ecc0c340778f5e116402a807d01761c9c0274025845a0af407d822d0bfa0af445087870ef61ebc21c80770736145c06b82530126151405b804e8007000c00380250436012402680db00020af44488a5d1135036e256851310565912012c0030e4e086a001c007036e071c10982270002036c0e88205055e09ac0df80570cf21adc910814702c600941b091bf11c2239c78788ab29062644001837105c60b9c1bf88af092650120e8c1b7038e089c0008751018a0ad20dbc1c702771c9c17d40db8e7e0f1c3a883ae800f001c3c781c7000e1e3c024838505f500c6102888f055d001e003810d0062012c048813b036e0594336879500a224dc9f585b909a635942cd848d01da5bac06d852d0f521c8209dc1c7000f043415b813b0096014498a927d000d04ee08682b7027624dca5795c5000d04ee2dc924d021a11b4235855b056e006cae388cb104a45f4281850f120249c415b87af02761a0c28b413b856e06bc182408b85621cdc19f88790276074408682030ef21e1400082b7039224dc02895ab0b72124c483824510d2090404580bd072d09161228247079e0aec30d864713365e4c8f881e928ae24641e942038f5e218402a41d182761ebc43c833f0f1e1e1c3bd85d100aa01dc000839b00ae19e40e481d10c36266c4d191f1115651a4bca8311067a0b9c28e41d18926014421c413b8276216a045c0bd0476080c323808b0096571c0e8424184160f04122824102e904ee09d88790f1e043419f849300a2072243cc0fb0f161ebc02a878b0f5e1e34430c0c70239137e43084df1b19218643088791b21163e2c785992c2122b6341837d08f10e561ca841d1fe11b2e2c9855b0d9522a644191e8914b03c492d488d81220522124c88d0491228e4518153031a287c36d8a36914720d444ec75d0db620e244dc7390782226605c839691230ad405c8202911f12841fd42498492031c102488d81960314122473f8e7e1ce4157488b87820f4425083ae821b133c08680d691131a9c25848878dd20e8434d42e18d0a201c1704883887a026c44148858e961ac42a386ad142a16fa441c82b0bbd220625080d6877b17e446b83bd03cd039e92c92f30f2e039c201487f80fe035a0b8c12502e121ee1ff85fa90eb122406b486fa4e6035a216c6dd085921962de80d690bb027c467485ba4e2035a041c36306e9009e01380828087009c0214107804e041a229c02708a51e9601387a48dc7009c3714023804e008a12dc02704b5044601381108ecf009c3b34859804e238a428c02711491e76013879c8e77009c39d4451804e1142146c02705190e9e01383a6909b009c8c0434b804e0d2a425c02721d5211601390a49083009c6a5483f804e2ba21bec02706f920f60138c4688bf009c22f483b804e211241cc02715b920d60138ad4903b009c564481b804e2b9240cc02715c1203e0138a668fef009c56c47ef804e2b4215ec02705791fa60138a168fcf009c69747e5804e34b23f0c02715191ee60138db88f5b009c6d647a1804e36d23c8c0271a451e260138db28ee3009c561475f804e36c23aec02715891d6e0138dc08eb3009c6dd4757804e36fa3aac0271b891d3e0138cca8e9b009c5d8474b804e35c23a4c0271a491d1e0138dbc8e8b009c6e74743804e35ca399c02717651cbe0138dc68e5b009c6e5471b804e2b3238cc0271b851c560138dda8e23009c6ea4703804e373237fc0271bbd1bf60138db68def009c5d746f1804e2ee2374c02717751b260138bb48d7f) (ReplayFast.packedGroup 6 0x25c1a582b11f7d031e05d807501161fbc04880c706f904161be8853032a022c05d85f90b9a01d43f781310c56123c3918c8f018f22840ec407586fa01d405dc08b0f5e0e7426f40af856e05e41ba408b886e022a04bc4d70e265ddc05392a68117009c04b808a814b0ac4b2840978cfe217c3f7408b86fa17e40ca885305aa530c62b808b0cba0e1a045c85306fa065416a94c30bf200b462b8807012e0a3c15685f90f2e0bac0a284030fba1e5c023856d01164b0408b409786fa065442985cc80eb055473e87a4802301d4008408d8b82035a045c1490f2e01ac048893a80eb0e741d18d8e80cb05fc163843c80231c441d08698801b019431d8011013e00b4006827d0845003603a80650c5e18ec31b843d00220de42be800d0d8252241ac85610d86177c2f98195013e189c41280b50762153c846916522a24064825891102b901d631d857d001a10f4360801129120d642b086c3002e18bc31b83790bbe17cc340400d887a1b0c360800d0c76004404f802d0d7a158448640658c76004404f812e801b004431d862f0c6e10f41bc86c30afa1e5c2f9800d16561c3c00284dd018a3dfa006c7970c5e18ec31b843d00220de42f9809f005a15b405a814b0762153c13e800c802310f436086c30c5e189c17686bd0a5e10f436086270c5e0bb436186bd00ca544c2be86370c76146c16b801107ee0a240d4830080230194a8986370a360b5c21e86c10c4e18bc17686c30d7a005c2be80110612047c0fa80c709aa12b41148437110e5bdcad04065887a1b04082400d887a1b04361857d000a031475b90cd20aa3fac81886bd006a29ac19784fb1f760034b31405b887a078402cc43d01920164450843d0126171449d852e80b31a0c1be8036809f3c440ff8b27229d00c626780d71f3a128c24e8ee4801f0454201400b86263c1a003d0c309424322001c0030016001c01881b3021a066c0d78065011615240b3842111020a9a001c007001606bc0019759031a129400382ff001d000e02c804f0016001c01881b3021a066c0018074801f001c173800f00b20004027800b000e00c40d9819b035e10541e0816704160ad4140831d089e194427786b50e72057c3f5827e801f001c173800b006206cc15e822d00b200040cd81af001e049402d88510aae0cd40788097081e1afa02dc00b0062001c0d980b900b200040cd8127112250f42194059800e199c05d80e4809f00c40058007036604343bd804f0cce219a027c00b0062001c0d9810d0ef60af4136822d1eea075c0cd81af0002174c0278415030e059c10582b50d6e023402c944911c23c3c49c81db0a460ba4173828106761fac23486df22c1013e0058007006206cc086819b1eea1dec15e822d03ae000405c85d2804b0254271400f854e1084a1e822a800f00c40058007001e09a40d3810d0ef60af2007c00f0016001c0eb8775004a081c41d804e804b196c433400f8016001c018810d0ef60af4136800f0f7e17ec0f388ec801f00c4086800b004a001c0eb8001040e193c007943d071207f420940078062002c00880a5021a016c01280af000e098415e405b8016004412e81a300b621b431787b31142011c0cc82cb060102be0058031014a04340088025026e001c15e825f015e08f4a8b8434815f001c05781e7000e002c15e825f02d217ea057c8ed027201d60578074827317cc526818d00f221ba003c00b0062043404982b10176001c2e585f30a9204e40b180d6826f00c420a86330782082c66c8174814b0044018800b037a069c05284150c660f040b3820b007a196404582bd04c20682052c00b002221e415e826111320af413080a5017207ba052c1a7057a08b413080a502760004093946f057e2382093c0b9047500460b880bb0022196c0724011806200441e88171017605bc086888b01ae03940c28663030605dc1d9401182e202ec0b780310016049c20a81870cb21ae409b82b5086a0af4339851b0fb6039411686630502062c0d1845f04ca099c0b382c5077e05d416b808d063a148c18780108317049c0b8803102de04dc05d80e50cc60a043ed8435082a00f432c820b0392062c0d0d47302e9062e28d800b102600c420a8851114e0efc023833b15f61ef418e41378062105401e86590176002c0de81a702ce082ca39838302ea234c42891f118160b12093c171006204dc086816f0176002c0c58659057a069c11680c7006a049c123418b818e0f8209bc171017605bc018800b057a04ec072822d0cc604dc1fa818b0702011c45380b90865062e21d80dd2e0e234c8f891bf07d6068c185413782de05c4005813b017603943318645057a08b421a81b7006a04dc06e95bf031605dc15586732e0a234c46e91f112f646fc34e843f0e82068c17c8298831702ec249852f0aa504de09d813701ae12841218047114e224209bc00b027600c405d81850486039432282bd045a00d405c834f04ce04dc10441858a3622843df813b008e00bc4538095165616f493b84d10b26036a0bbc41f2e0d05c60b7800b0002081c26c81fd02e2073c0bb85fd009e08b401a80010ca6099c093800e82ef00040fe800b0062081c0b881cf082604340f4878b09ce069c15e800f045a05da0b8c7af0d9e013a0b7c633072605bc027816f02e2002c31981a7001e062c15e822d037a07b44288417081e))) (q (ReplayFast.packedGroup 6 0x1894314862d0f8e0e2c2ed800b0fbe01fc2cf802d06b224ec06c8308801701140688007097a1304259857b23f216c41a987c706060e2c2ed862907721a1419588fd0bba18b400587fb0c425bf48ec400b8c1a079a003c42f0af65e0a002c0c9006600dc003800b087a00142e2819f02f6143c39393d5001d00de003800b000a15d401f83ac8067001c005843d000a06d401981e7009a0014003800b087a29340cf8043037200dc2ba85f9102614bc17f84270286124ca8d86490e4e003c1738289235e19c434f899d131e1eec3cf90a1209e07fc1714043800a001c005843d0372010a026c03303ce0014003800b087a06e40a3804385820bfc29740378776000415781f9073100ce00580070bf2315ca618809101611c41ad4031972206341a083450c05001e002864b0036001401f88a7001617e40188667000e067c007805f104e0a22018c005007e17e43cb88cb00160e3c415822900ea293493b8214800b17e400280db00620132002c031001617e40028c57087a024c37c400580660014450851b0f7e14bc20680470b22223401740338062001400585f900ea00cc1148559006e202c930866301c900ce00281e680630014001800b2d621c9c00381ad018a00c2003c66701c9001600585f9000a001c62b880910161bcc01980a0800f014402488cb012a001400596b10aea1714393800710fa17e42ef880702f63efc0214051800a01360058058800f001400585f9000e16dc22b843c800f05ec0034031817204aa003c005013a001c0058003035a012443e85c50bf201441c58809100e010c01883bb0e4e232c068804d01ae133c9e2848b0eee01ba026c493094601343bb89050a9501460058005013a15d40248124800f17e440583b905d207aa002c00b000e03ec00b877d0f06002cabd8285000a528c208400780aa1e0c41580510006002c02496b102b6034402981f7000d015602881650dda000c00585f900aa1724450851b00925ac439380d1005e02a404a80fb00ce035c245957b0b1e4f1407193e300df4afc201814e80cf01d424982d100cd01460b285f900a1015631887c102790146373877d0d4e0d1a00bc07500f9001e26780d7002e01440038f1c80a312742518f1a802f133c02880d6800b133c06b8003000a005c02a849f1e3e080477e4055925a4312002c4cf01ae000c0028055094624840034055924e000a002c49d09420012028d0c91e3e127c86240318cc2222200bd01504024322005c0c90062293400585f900a2005c0378055010a00fc37788cb0b7a1b2c8be882b0c25021600b806f00160214061828523ea02f2061c0030236133c06b8f1103f6043a02ac7270339014600580850186045c08f81b1021a035c028804c809f45742509150809b013c0014031809a030445388cb012a01d40058085020e01540618117023e05b40d8810d069a014405c8030820f08847d0816d036202e41a64055802e002c04285f90f0a20ac072866707960accb2f404d80ea002c04285f9009a015411080c301b720ac02fc05f008e1e5a02ac01b0a360124393886a809b006c00580850bf2015402680490e4e232cb2280950a22123c0bd850e80ab01d411080c30ed6297415e400b80161e1c15e8e7b008e232c04a80550a9e29743fa40559cf617e4005878701ca1994439801700aa1534395818524ee20ac20540558bf2002c3c38e7b008e015446588a7057a29748ce40558b1a164c06d860e8017002c02a80d1936e19b449b87c92f11015600588a10d16034402a400b820e002c15e85f9024e165400d813103e604cc1e480b9040e00fc0dd96451052544c170413390a217ea098c1070016079a093c5f9024e0e2c005810702ca05ec28781e7009206c40d98165057a18243cb96f101d6297448696c10a99049e024804d020e04962fc88292c89041e2fc94c3020e01d409241078016049c083804b08ee11d425c840c824f293493b86ee820f17e4a618107024b11c428b4107800629342fc8c571012530c011818d020e162409281b30d520f141034125824a01e406b85bd2de10496001821f040e06bc1a487ed0836180a005c78f0ef61e34005803381f601d2005c5f918ae2024a61851702ca06c40cd81af00920ba417f866b090a162424c868d23f2000cb7880d7001600cc0ff812522d900ce7db8f170066418a092cf630942455208fd08922b207fc15d41178366030a042c085022e0dac158800e822f021406b85330a7e293407d81330f1104360d984cf0af624da05ed6e700de385a042c085001f17e43cb801b008e0354465805f111a202c00740858a3217e4158808525960ec2042c519010a146408b810d091217e405a80bc810b0ac43df84890a36039432d8665099e02141fb84e1119502f62ca85190a220f242ee80bd2c8a00fc103411784c2098c8cc410d891204340d881b303961644204410d836206cc26741058a86035a069c6a70d560b5421840c783c2003205fc73302aa1cba05dc0c501a5022e74380bf1d7501d61be819510a601d440583a70bf2235c0ab96cf11261ec433186d30dce5acc1f1825b261e035c35286e7084a022c2a2965f0b160134b78864b0f0e1592045c6a509165a3c265803f0b16056a03ac0c7017601d4082874706fa214c0ca808b108217e42e687ef026218ac31885f50bae1f4c37983a70dc6) (q (ReplayFast.packedGroup 6 0x1ac06886650192030c03e83ef0bee014428381c7062e03b48f48c1b105e3c12035c02507de03ec06180c90a9e1e1c3c18051012202dc03581c680a301d405d402587de0aa407d80c9004a01440618273038d0146025802507de0aa407d80c30192071c13881df02d208ca012c0fb0192030c1f7802500a2153c282872905524fb421e805d0cca036409240518562014202ed4af087901463b6843c804b0aa401294c705120fbc21e94af0cca031c07d80c9018601f401687cb032603fc25887c31e0900961f7843d295e199401280fb0192030c03e805104fa071a028c091087a031c03a82870c3a01ac07f8f05094e43048a4914d28ba403a012c3ef01f601f41ea802500a20aa4063843d05160a1c30e802d0cca52bc03580ff1e0a129c4764051804a0fbc07d80c3055210f424d82fa804b0f541f7805d055210f4332876d093652bc09280250a9e31bc02880d98a1e32ea02ec05d07aa01d415483ef01f6032403e80c7087a0a2c143861d005a1994a57804b00d6209407f88c1094e417c7f2909b28ba424a02ec10707aa0d9c01c839108ca13e41f780fb00fa0efc08085db101a0aa421e828b050e5764025831701b20172083c36700720f5408341258cca04d2083c39109f20fbc07d80c901860aa40e380c7087a1a1c332876d284a049415087aa81f7065c07ac04b020d02ee05d88ea81ab03440184029856200c200dc1b10036052c08981150b2e164492c80dd076e00a407d840d05ba17ec023814d020a141c286862d0c7602d4bbf86bd01fa035441586f481ab17ec0b586350c5a214c018803924b211fc45188292822205c19f80d500f2289c50f8aa11465035601c813f0e721a5c1f38f46805301d401480d501ea17140ee81e681eb035431d862d01f203f403a80290036052c089859124b252bc07a86f50f0a1df49f6977f02d903d603a8029021e079a014c1ad01a9006e014814b022603540a6801b05524f42014c1b10296044c2cb804701aa05040a680f50052059431d863f072202dcb2f8287036604ac40841b38c6a46ba0d8c14b0226247c0a6404d809a01da0d7c7e902b228aa0c5c18b07f906b60b58169072200e427581ad06ce0d9483141ad82d605a41c88039119a13aa0d5d10d220e1ce488741a980b602e4aca404d80ea5114026853328c1068e3aa92190e910686020977e833f58c440f419b85fa00e208fc11f0071066623d8076832b0a9414e874e803f00fc00f977e8323016c06b418d8a7a01320c5c53f0099061e0c88793006106162c8859b01c9060e14e867482f71e6c018416f8be62194306408f88861e5401840398072023c0b78573000a1a4c07d85fb022e027c1ea8339014604f444240f781f600c2047c08f006203ec01cc0f702aa00e20bbc0671a51023e40987370026008c0b786b10b7e05dc35686dd0e6e03dc49e853902361d2c8b18155032e00e43a1808f020905de356893d0db61d2c349809f032e1da43a183d5090105be0a980f781ee05bc526803882df05bc07b417186aa210a069c0d3006105be30081592dee1a4c03a8e7d010203c42b986af0d6221343eb86ad02e214dc0469653067e08c207bc69b02de159c509869b0e6e2e740bb817b175221c436d80f70a5e027c075802d06b2243419c8b6d016628a20bdcb9d174e2eac0bd80051426027c01683390146285409e8b9e82f7284c1ea85fa82ef05bc34d4175894201da0b8c7430d5a213438e416f82b200e20b6c0d110ea039201cc69900720bba0b3c2b7006100e692c8109155e1a6473e808106be5a3420188ad111a232c1544031806200e4202416382220f7c1ac415f81ae54f407140398072054c018415b90f60ffc1c841478a5200ba09cc853011321942064031827239f40c683f9011204e404f87890062151c41a852f005a04f407585d90c0624343ab87d3012e188a09cc0890f1220d438a81390bf614bc1ea809f005a0ce4075890d0c86188c3ab814710a61034bd0832310c9051e0188547100616142ec40898062151c002811b024e154438a403185fa2e4441a81470bb217fc3ec80890bf62934206852f27fa0f540c6886501ba180c01885ef02061254b3987b111ae1c52044c5d900ea02240aa818d24b25bdc73e83d50bde1c542f585a30ffe27c429b8788828f20d43b7818d02aa02242fd887b07aa188c2ec87d90bb2214c41a80130f1241ac09e8756812f148404b4143800a0ef209ec005089504ee002860a827301d442c4137822e0762001c1ad000504ce002889e8023001400841318c9a195a095c0050591049e002884a824b001427f411f800a20b208dc0050869045e002802c821f001416a410d8926170a083c49308e5035e26980d681cb132c06b40e3899a035a06dc46d01ad03462a280d6819312ec06b40c3897a035a05ec4b701ad02e625780d681531a9406b409d88de035a04ac4c501ad021626180d680ff132406b407d8972035a037c4c701ad019e2dc80d680bf123406b405b8916035a02ac863108d014e1d18002801b0034362805a80a3123cb62404d809e3d6a022d52901ad010e34887070ec100de32181488067164cb0e402190aa12fa00cc54901ad003e29095b48017001428784ff0715001e0688045000a001c23a927d252e13f440580fd257a008400c40078bf212cc260800701a20114002857b23f2) (ReplayFast.packedGroup 6 0x43c00b92f32dee496407888f101720f54006925b07ee03a408880b5053603cc01340178072033c08780170032090436988f101ee16bc28c860513060fb40ac80218dd21ccc37887ff2d59005e00b87cf0b32167408780390042039429e92e70211008601c80f7021e1a0c00b8599013a1ed4019401781ee043c34180390042005c01986cd00620fcc69494ae8063027c077812b007203dc08786830042005c01986cd295a29c44128d2901ae21d4b2f8223006207241054033848206341fe4017804203dc087868304820064a57805b006603e40758017005a051c03287e8802f049407b810f0d06090400b4033848203dc087868300420064a57805b024a00cc00bc017049602ea02dc5931d023b540ba8edc8067043c00c83df0432049401080f70d06090405d809f005a18f42b680f700d2142c1ac8577288a0b4c02d820c8033156c2fb80fd23ce04ec00c85788043008401985f701fa1f1411b8578806700fc01c88f10482008428c80f70b5e18144c08617020e0494067810f0d0600cc05e81611196005c04881b50116167c0a68479022a0f543ce86e88117232c04880f70d0609040454161807221fc0b081590fd10586016863d0ac20d62019c0f72efe511403180610065008601f8021013b065c217402182c203dc08786830482027438092e7021e1b4c067803901ee056401380bf00421ba20b0c223003e232c0cb888d295a0612098c1590dd104b629b852b179d042693580cf0072019437487330b461132067c0650d66033c03280df9cfa19f2067d6f700ca00e412087b90e8a14dca0b89830d4603c430389d9008901960ac8039807203dc0328bf517a61b24515824105ca544c0cd83d516f22fe4402858517be04f40cb8bf702c22fa201cc0f700ca28ac0678bf70bf200e43cb8117028a011c47f80c8807303dc0328b8f019e2fdc5fc8bf50fae0a345e98241023e00e45bc87b100562f7c2fc80f700ca2f4c51582410f2e045c06e8047102a5d840768be8819f03dc0328bf5051a033c1ea8bf918b2065c5f440cf81ee01945fa8b8f0fae0a343648241046617dc5f4935513a2185c1bd8bf880cb0194078930125e602443cb85f9048a03dc096803f1196059c4564065848a03c4006d25b007e4bcc04896f70f2e17e405c8061005e033c0848577119608c492c80f704820b4c16d82df02c65bf4014828304ee0034032868300fa12c41ca84871fa204c48bc88d9117e037c19e841d1f79058e3cb85f924b25bdc97980b502c5091607b82450be9091e0468916848b5bdc07b872f0ebe49641ea80f10f2e09142fc808d0e220b0c2eb4245adee03dc397925907aa04243cb85f90e220fc42eb401581e200520b8c1710fc1090e0ac86f6848303dc03a423d8ffe175a11dc1550c3108ce00d8796845f1bec050422d80be01da112c737044908ae39b93b884531cdc21442278e6e0c8a0d4c7370a9d00c60d4803082db1cdc15e414382da00c2057c363015e00c2008c3630021029605280308073050c01c40e786c6039a0adc15b00710196032803084430f6c018420d841a00c200bc0170061087e39b83c2842b0eac01c420b859e00e20f8c36303e108261b18452840f1cdc12641e583ca00e2102c3630afd080e28a803084030d8c12b41ff862a00e200ac015007107f639b876683f7149c01c411b8e6e046a0f1c03103c600e2087c10f006107e6224803883ef1c7c01c415782ae00e20fac5cf007107ce1b1877283df0d8c39d41ed8aaa00c2099c737026507ae1b18896824f1cdc09341e98e6e12d20f3c7371089078639b883e83bf273401c41dd8e6e47a20edc6d70071076639b971883af1cdcbb841d3a34a00e20e8c3b90071073eb598038839b1cdcae941cb8e6e4e320e4c3632ba106fe39b95bc83731cdcae141b78e6e497a0d9c3632be503a607480388363548401c417386c6501a0a5c1730071050693c8038827f1cdc3984135901600e2095c4f7006104963c38030820f1db401841018e4a00c207fc723006103ee39b872a81df0b1c01840d98d5600c2009c7370025034639b81e681930d8c20140c387fe00e205cc0f107bd02a636e855080c7018cbbf407d855201f204ec6550f3200c2047c0a9006101f60cb8037256a199432f808e806f0fbc01b8019005a01f42e2843d00960d4203ec2a9006d01ae1368279087901761348274803303ec01285f3020a006403e83ef295e0864111802d00d64ff201bc02500ba027405c8037003614ba05cc5f30ab6176c2124037804a00b407d81050032032405c80c300fa0fbc01b809b039a08bc1928402813b03ec03e80250be6183c00c801280bb03ec03e80250be6183c0168019020a0fbc02e406b8ab6220c775405da7b601ac111805c80d752bc2ad822f1dd50176332960500ba156c4544051873e03ba01bc5f30c1e14bc00d91a9002627342238403092e24249634025832e0fbc07d80c9004a014401b92b50cd2189c31280d100d60dd44e687350d06061a035c2b7006f153c95a80fb0c5a027403585970ac200da035c025185a0fbc07d807d018602e4064809d00d618b4647833880d718b432180ad0c7a01ac06d81c906660cc406c40db86420c9c06cc01b242501ae316863d0c5218943ef40518cca4ad407e806b00a2199407d80d12f1220c43404051a95e088c07d80db0ab6)))) (q (q (ReplayFast.packedGroup 6 0x26e28f8006812f14c4003408f8a6a001a045c539000d01c62a0800680d303ec0034065a3da001a02dc763000d014e34b8006809b215c003403990e2001a014c70d000d00963b2800680330a7400340138026001a00bc0d1000d004643b8006801b001c08d842c800f00340aa80068017019c2bc4007802e03dc007801701ee1d7c2f4800d0032001c3d882410bea009460a88b101aa21d406e82030c72002c4e88617002255fc2eb40118022027c0168019002e03dc3f781f71029002e07b80170bea004400587ef000e1ec40068241230e0844b4c887f06b10096008809f005a005c07b87ef0ada006400387b1001a09044b286a30c2e274c8c382112d32190c2eb814f2c12050200fc0ed1029006607b80170e8e0094008801701ee1d7c120801f0bae082c0a580190c71009600b80f70e22005c07b81970e5e004404f87470fde1d7c2fa85d7004a0f34b4c86210c71007e008801701ee1fbc3af80070f62003412085d70bea1f4c9b280970422217431c401980560842008c01701ee1d7c00387b1001a090400287110bda1b842fa801900220a6c3a3957509ae1a844e9819f230e1ff410a82108033002c0068119003d004600b80f70ebe001438886e10bda001c3d8824101aa21d41018011047a207a008c0f7002e18e414a85f50ebe001438886e1000e1ec4006824113d227ac4a988fb230e08440fa80112b91002e00b80f70016003e0cb872e8017005c07b85f50fde1d7c00387b1001a046412085d70fa6003c00280c1001608441468103230e4d94bb089d1023e0374489863903ee0fa4015802d06b20c6c3a3856d02f2060432180188017005c07b85f5001a1d7c12085d70fa6003c0608563000e1f1c8fc80050b6a1fbc3d8814b10ba08244029501001627d44fb86a312a630543f880d50d1e0ff2007c0f7002e17d4006875f0482175c2b180070e221a0c0128029067e00cc091800f07e61b84778403381ba20dc00d4029802e03dc2eb8711004a17d474e8c58804b03dc00b85f5001a1d7c12080070f620464108828d26ca316418f83e90dc2082c31c4007802e03dc01485f50066059c07b8017005217d4019809f004a18e40038711032e1cbc3db875f001a046412086830bae437c7d183cd019603143a391671ece02ccbbf80d48067005c00380f700521c440cb872f0f6e00342d4875f04821b842eb87ff2b1a0c7a012c017000e03dc0148711032e1cbc3db875f001a0904a898211230e27444e9861707da009454985d6804b03dc01480172a260844120820b2432175a005c01701ee090401940078072001408781670b8a034c0128447100e17e40068119009a002c0bf83090cde00b400387cb127501360028039021e059c2e2809f009a23cc087800502ce027c2e2812e809b00e40808193021e00140b385c5013e0094184835704260a2201cc10f000a111c40485f9015e0742019c6390ebe175c2c28746805305540064025804a05ac0878447101217e40e880050386059c0698029264e020a014c00502f100960878447100e17e40e881731cf500660028167005a043c2e285f9038e136c255807101b20a4c248809b0bbd005e0a9800c801f059c1a9873c801b00e40ac800f24b20f5406780392dee23c4120800d0b42023429e86051302185c00b92870b8e260c4a78e7d0e063fe437e40178072003cb7b88f1048200342d0808d0a7a18144c0861724b20f5406780650fee1cb43d08c5301ba1e5c2fc86ff01021e72007c039002e00942fc810f000a00342d080cf007203dc12080650dee1fa42f2853727ee26044ac86170182006430c800f15321d340e881cf03c61f1c086858923f2035404780ff0d1a08840d283fc804b00e409880cf004a1f4c00685a10b2200e403286f70a6e49ac22640258072005e0ac86f0801b033c01c80f7001a065c4788a4b0b5e00cc4c186a3002e037400d83d5004a043c2fc80650dee1ccc37885370ade03cc3d881d0804b00cc4c2895301ee16bc34780cf007209040ac8028802f065c5258033130a254c4c0861701ee16bc006868f019e090400b8e7b005201343e987f9067e00941da404d9802014c1bd83b506a62e4a014c6e90e661bc43db932e8033043c00280cf048200a408f80650b8a006200bc197001a39ec279400d832e292c06782410066260430b8017000a01943f4800d0c32047c00cc85d03dd003601c8a4b00ca1bdc29b86f10e66005c00285f9013e00cc4c0895911e2003406782411532003c0e8874d0f621f1c38e91f90285005e5258039002e006403981590066263445b89810c2e033c01c86f70dd21bc430c853715524a1c12a823f019900665258033003200940b3403381ee16bc01c88f10482181429b8242804b260c1f6802480631bdc374873315261bc2012c0cf007203dc0ac8027017e1bdc54986e88033005c07b8683001a09040bd8187004a08bc120818702f603dc00c804d0a1a02ea00cc5c501ee1424a22805f005a0d6405b9504802f033c07b8683149616bc01c88f1001a090401480a502f6061c09687010c0a260430b801700320094487804c804b009449b80588033090406780f70d0600a40c38701002e00fc00c81150ae221243fe880503c90066014803f0036061c08085c5048205442f1835703da0b4c050820c802f0f5420081f301850036067803901ee) (q (ReplayFast.packedGroup 6 0x146400e819b2a264b1c33a80a30122006407b822113f222d44df80cd01f601cc03c868f10ca0414013c22d016d007600588130a5e03743ae85fb07aa1ee40268a4d0dee1e4408192f513ee232400e802710ca00c6009840c804f16cc9b3401d80161e4452686f7068a1e82005c75f003a5bdc07888130d06009c005811b02621852013c75f0bce01d403887a1193e260c35185ad06ba1edc2b5845b01e2261c4df898510261a0c19f802701d2014c0fb8175076a013a013c0f1008900860aa875e8017002c3d0401d82aa1bda005c75f00e2179c4098075193e2614010835d0bee03f406c80671a52016400e800b220500862f38c9f130a254c4c186a30b5a1dc492187b726aa03542b587f30fae1f443ea803b01961e444ba83530142443200ec0750236443409381590265003e010800f10261a0c052801d0bea022c013910d22c6065c0fb872f048e1b2409080d30bad009e2fa87ef10261a0c08d81970e5e04c43db91670352027c3b483d50902175a00ec00f014a204c341801d025e443420c80008043003c40986830042009c021805b0bda023c64f898307da029440f87fd1302185c2d6898512a603b44c389bf006207ec2f09625042a32c202dc0430bda023c0138c9f130e26fc4c18021001e204c34180a50f621edc0188159041602ac32040438bda023c0138c9f13060fb4010800f1026029440181072b16207c3db87b10d06205c0be80ab0c8205e447e84448063029408d81472aea1fac88640218042009e0ac80268043029404785ed193e261c4df80431306003c4098683003204240ec81dd02861c04067868f019600840ac83ed0bda029440d881900621ec4aba881f1002264c49183a5104100c640c881b07da253c2f680a5006255d4077881f21be45d4400821d12ee0f74127403182ee016a010c68f0bda023c64f898307da0294401958b103e1ec43db87eb035604b4881821d006e093caea90fe801f204c01080311006065c1af80bf00c6026400785f480c71edc013405b8c0e1edc3a24031867e0192010c083014a1a0c0cb802100c605fc01881591cd21edc72a403180b245d409790de804302940cb833f004217d4397831f0bad008604180a50116065c2f680bb130626144c383ed12a626fc02d80310e8a0d7c0aa802080630cfc01880990ffa1ffc10a87e70d8e181a018c7b70c0e0304308820b03b605540184083832e0cfc0c0835f010506060618019018a029410586110c820c7c2f0408380b21a0c0cb85af018600640418299031a17d43db872e801f003c2f680a5067e1edc40f89e912a60d4c10885a7246902ae07e800b2be2458a041c3a1014a016419f80830c7217d436480ab0422175c18f93630e5e014c0bb4083811617b405d89810c2e020c11d40bb993e009a041c3a1010602ae341969924da100405881ad06b1020e0aa81ef0d65018e19f806300cb0e7c083815913de24cc1a981eb018610aa031c15902a6018c1af8b7880c70034105403f807e018a02cc187037a061c32e82f705ea062c34180650f8617dc0c0807500b210f400580ab040501960c582f505be0bdc0c3865d2b9a04c416687cd0382157c2dd87a700b200b404f865d0d0601d40f380bb010607fc2b681c300ca080a041c3570105062e17b852e830f0bdc297868305ea08940c581870cc604c404e86c10d86306a0c3c02d0d06061c0f382b900cb15f4035820503620b34032418b8a5e1a0c17a82df044a00b404f80750376484c0cb83df2b8a20540d4818a844f3e8480c908d2472412a112c0750236016428b890b02d9002e0fb80370015060633181310ab60602110c0370096232a0bfc039018603040bf421fa3c604220bfc10923c605fa10cd0cf20323d6c0d38a752095084e43a81a8841b34f45268b88800f089400340a98152001a104c377000d06ae0d5800680a3014400342078456001a101c307000d010e0218006832b065400341fda68a001a0fbc229000d07d61138006835306a400341838306001a0b6c16d000d062e0c5800683e7227400341ed843e001a0f4c2f3000d079e103800683cb118c00340238046001a0f1c1fd000d046e08d80068133026400341d583aa001a0f0c2f1000d015602a800683bb245400341d9866e001a0ebc4a9000d0746b728006839f1b9400341cd88a2001a0e5cce9000d04ce09980068393101c00341c78a4a001a093c127000d070e0f48006837f079c00341b98da2001a0dbcc61000d06d657e8006833f3934003419383c2001a0c6c55d000d06163f1800683030774003417f8906001a0bdcb15000d05d6b4b800682e7160400341678b0e001a0b1cc23000d058652d800682a30764003414d83ae001a0a5d71f000d051e5278006828729040034141839a001a09fc1cb000d04ee0df8006826306e4003412f836e001a096d0ad000d04ae50a8006824b54d40034123951e001a088d539000d043e5458006821b53d40034109a506001a083d4f3000d0406628800681ff513400340fba69e001a07bd32d000d03ce9c5800681df47f400340eda63e001a074c9c1000d03964dc800681b314ec00340d593e6001a069c967000d034609f8006819f1c1400340cb8d2a001a062c2a3000d030e152800681831c2c00340bd8e12001a05cc6d9000d02be36f8006814b1b6c00340a18daa001a04ed231000d) (ReplayFast.packedGroup 6 0x14bc5268153014a01140bf804f002601440ad8a0b003e2dda028c00b0006011402788130be6064c006809f005a030c1cf8051027604bc10081e706e6576c19c404f8016000c0bf80c300720294297801b07aa06dc52681530bda2dd4a89815b17160e7c3a940458016000c006809f005a29340a980390bda02940228be709ae048c0fe8b8112aa056c4f58106808b293451d852f0026007c5f8401982b2000a009c52f001603740f2803a80070114005801900062934303867f0d6614bc06e80470076014c03c80f30e8a4ff400f81170025006600c80450be6064c00981f5011100660228003000a00642978047005a19fc47f404d90ca00c200cc00b022e001402280030a5e011c303867f00461d542f081cd067206e4053801928be02dc0368865021e1a3c0184045808a000c2eb40458016055403a800f0006037c3594043801611f426b80970bd2169422e93a709d900560fb8212800f023404380308007002c00380030046022c00a81970e66010c36494171302185c07b81ef2a261862021c00b002a000c0cb87330fd2008c003852f003603741ea8047008a1864a8981ef13ea1a8c92580430076045c3a683390de2028c0954045801614bc00d83d501ba005400181970e66008c003880501ee16144fa874d0d46492c01d4015adee293400b800b000e008c045804500b2505c4c08617243205c400a804f0bf2293402a804c80b3013c2fc8a4d00461fbc02c80172a260136085804c80b329343f7804f0bf2039c003404f801601145268023009e003c388404f8016022c0118007002a505c4c0861701ee013c02ac023000e4bcca8980b50345013e0058a4d0046003c33b404580162934003872f0e3600543ac92f3021602d42fc864103c21c0a00ac00b0bca135c0864007800e076c003811f0029010e00186e90076010c3a64015800e07e40ad8058800f001c73e800b00060054364808f0bca1864060800702ae01d400281171cf6027c0cd81450d7e0f543ec802b272a1d342d1801f0e65005600580070006293430c80231cf61bc400d87d307aa41ac0da803b0e99001e0018015149a1ba430c80070182006403187d903361afa00ac00b00aa025c02d804f03ee011400a40558016022c02a803b00b6074c02740598016000c37486c9030a1d3202ac00b0006015452686e90c32001c091874c80ab01d4341804c809f016c03a8055009e1c4202ac00b0bca016433b87e50fb20fa402a96f70b461c0a02cc00b0bca02943ff80590c3e01944fa89fb07da225440f94170f623bbc32040658fb223449424063801604248f1814a80b30164005405b8016000c37486190d920166060801903ba07544dd85830c2e052a022c075000a046c093868322c500c606b803700ed0046005886500460402001c011008a000c018403f82da435a001c0450006056c2f980110326164430480590291000e02280110232016c031803b016a01e40a48591016a0524089859d0b36165ca82803b0a5e011c2f9803f00ca24341ac8c8f0126046c52e800280cb05ac0b4827b03e63ca400083691e29018e02d80450a5e006c1ea80470022008c0758063005a243441c80431039018e08d8127018a02a40db871880b70114297801b00220324963801300b3002c02285f30022064c048822102a214bc0118119081a4ff443281f500f202cc0d08f651ea2030422e8640809f002c108863900324404060821e809b002c04581a9037e03448b2404580160044011800f02aa1c42021c173001500860fa81928023002c002801129c214bc06e801b07aa008401d8079008606d408886410e3608d2021c7f7027900ee082816e8043002c008852f00360f5406e80050116027c01194e1022e00843fb872d0eb60ce42f485a909ae02f40b380a3276e25444b2895f09e24e3c4fc86d30f62507c0ef402180160044297801b07aa001404f802329c2045c3e980210e361d6419c80a3024900863e985b5002214bc00d83d5004600840058023000a18d431d8157103a01a44028585024a203c05182a9298d0086005852f01d617a43e9801b07aa0014045809f022e0ce449d890d01460fdc0df812b109e1d3c0ca89f5036a039435188650d1e085c11640118016045c00281550fde17d40a2809f07aa0ce4051813d02561d1a005c00b00221bf4002875d004217ec08b809f0f721e841ea833900761e44a898675030606d4432816f0a3200dc08280e5016e5bf4347822c8077004400586fd0042045c3ae8005013e0ce405187b90f421f4c02186f70b6a17ec1ea80230a5e03740818345039e21940b78519006e04143d681d1017a2744462884f0f4604a401d89f88043004402180210ded010e008800b1cfa1bf2008c00b002205640a98e251cfa2f4a019c08d02bd0046019800b018629340a98bd9143e00145ed801102c6071c5b98235179d00460198a4d0016054c5ec8bdb0fa6045c2978047143e0ce4051800500360f54061801110ca05bc28c8037020a2f3c0eb80bd02f622cc4dd89f9019a009401dc95f00e61a3c0cc8500806729340c7401d900a0722005c01d02a6002a00ec01d00762f4c4098bd700660d7400993fc806714bc019883c807700745268b012dee0d74711803b0102083201dd25907aa2934005834318b2389a00ec1590017204c0058a4d0be61bdc3dc804d0326))) (q (ReplayFast.packedGroup 5 0x21945268001000e013c04380a7005214bc045816f005a07143478037004d00d609c8002803f007c018c00100062934070802d013e2434012c045010d007e004800310ca00040f380c7005a007c018814d087a027c1a8401f8012017c001815b001b001c00185f30002031c0f38359273a027c01681b3013a0d4421e400982ca000c0008049005a2434075852e80071a0c0068009000201d401c80070352086c00f8025007a00d403e806b000500d6825916300d24064148968511b622ac0689165041202140de82191eb6440c041803500ae01ea01ec00900ce17dc006800100ea00e400381a90436007c76c803d034e0694104819116cd00f602e807c804b06a403a8025013e4b348fc820904d232fa012c1a900ea083c04f92cd23f2082465f826f044d00360048007035201d400f80010cca03fc03e800d22c9002600080390446001c0d48075003e000401c821b2032454401e811d1db63b5c1489163011201bc107908d02ba234c46c91f123ca249403b836f06da24ac45989bb001201cc0d280cd2e1a412a004c29107fa1a3c0d380250012412a01cc007003e01d404081a90d06433a00fc07100c60162000c11b00ca000403f80c5000e007c0ad80d1001a00fa00fc05b0236031403281a9219600e400f400b8b0a002a001c239000500ae015800a801b00340cf409382c2000a047c12b00150236092800a8117043c005408989ca002a043c00d146d020e1a080028103030c001407f873a000a03cc3d7000501de00683a880df13a400540698172002a032c0af0015018e04d800a80b7022c0054059801a390202ac00d1ca501460068bee809f00345f2404b801a2dfa022c153000500ce1a18002800f00540278105006621d4003804b0061001e00a810500de001c979802e800f000c027802d000e079c04f8015020a01d406186831d7621d431e804500664354103864303d2036c09d81410fbd013e0058003000e0054061810500ea046c057868321b5001e00a8105000e05b401cc689005d001e0198015020a001c01c404b811a00ba022c91700730054082802e80670054082807f012a229401740158066005401d800e8067005443a808d0066021c0714033802a21d4b7b804b010e00ca00ac0151cfa000c006800b002a293403a808b2dee05640f180f52af2394a017c003001a05642ea401f8006002c04580c3023602bc0b690ca802b005405a819d001d0056001801502a604f45198a0b02c628ea00ac003001a003c297819d02a603e407580b3015a28dc017400f800600340ac8153145604f45fb4007802a07dc003400d8016000c01c800f0016000c006809f005a) (q (ReplayFast.packedGroup 4 0x6c1ea8117001617e400380c902ae0714051800f28be02dc03680050d1e004c0fa80530c1a300c5c9801117c5004e001804c800b02040038005002e15c40468be2801f000c00081170a5e055c0e28135013e17e400a88150ac2576a006c00b000e003400c8b79171e2fe4015800f17bd00360068007001d003600c8001000600b404f811f0016001c5158bdf171e15b403c8bf502922fe4051808e80170004001800d2a26066c96382e5022e028c1ea80132dfa02dc036801d0d1e002c029804c8017001c6018b7d17c62014005401d8102001c0028805002e2df40058be2800b001c5c0800517cd005e040805b000e03940478b748027000400692c72a26016c01d80b3026e001c5058a33012628ea006c001001a001c0d7813c801b005c0cd811500b606a4006840103da00640e5400d8002016c08e8ed90102433c2fc814f1046024413081f0801300cc00e40079cfa0002002c0290115000e00280018002001c2f980210006011404380070a5e011c0cb8051002601940168188800f00bc001c0012dee29340fb80150032016402180548003002400f8003149a00040038025004d002600f8003000214bc0ad8031005a01040f3833900c2002400640278a5e00b4b7e81c4803f000c526801f004e01140254027808a007c01a80030102) (ReplayFast.packedGroup 2 0x11401180010006001c005800d0a5e006c1ea8005023e003c11a803b1466283c0048a3a801f00040018005013e045c0078339055204fa007c001000a001c058800f147604da007c001000a02c4051800d0a5e006c1ea800b000e15c40468a23026d0016000800d0a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41554 : (runProg 6 (evenMask 217) (s41554,get4 s41554 0) p41554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h79 h84 h90 h102 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s41554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3111 45),Z7455,(R u1 Z3 1)⟩,⟨Z1106,Z3954,Z1106,Z1106⟩,⟨(R u79 Z1615 79),(R Z5054 u124 124),(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨Z2435,Z5809,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z181 84),Z3306,Z7611,(R u84 Z181 84)⟩,⟨Z1193,Z4414,Z1193,Z1193⟩,⟨(R u43 Z1793 43),Z5494,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2604 113),Z6026,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z3540,Z7755,Z512⟩,⟨(R u90 Z1354 90),(R Z4630 u102 102),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2021,Z5575,Z2021,Z2021⟩,⟨Z2787,Z6792,Z2787,Z2787⟩⟩,⟨⟨Z936,Z3758,Z936,Z936⟩,⟨Z1493,(R Z4978 u127 127),Z1493,Z1493⟩,⟨(R u43 Z2212 43),(R Z5724 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,Z7114,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3180,Z7483,(R u65 Z25 65)⟩,⟨Z1136,(R Z4092 u102 102),Z1136,Z1136⟩,⟨(R u16 Z1641 16),Z5444,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2500 49),(R Z5828 u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3328,Z7639,(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1216,Z4508,Z1216,Z1216⟩,⟨Z1853,Z5522,Z1853,Z1853⟩,⟨(R Z2653 u20 20),Z6410,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u16 Z577 16),Z3591,Z7778,(R u16 Z577 16)⟩,⟨Z1390,Z4678,Z1390,Z1390⟩,⟨(R u8 Z2053 8),Z5661,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2817,Z6825,Z2817,Z2817⟩⟩,⟨⟨(R u84 Z1019 84),Z3797,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1528,Z5006,Z1528,Z1528⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨(R u49 Z2908 49),Z7162,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3208,Z7535,(R u65 Z63 65)⟩,⟨Z1158,Z4316,Z1158,Z1158⟩,⟨(R Z1672 u80 80),(R Z5461 u124 124),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2520 113),Z5845,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3418,Z7666,(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1275 u26 26),Z4556,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1878,(R Z5539 u124 124),Z1878,Z1878⟩,⟨(R u113 Z2712 113),Z6578,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3649,Z7794,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1419,Z4716,Z1419,Z1419⟩,⟨(R u8 Z2069 8),(R (R Z5684 u102 102) u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2845,Z6855,Z2845,Z2845⟩⟩,⟨⟨(R u84 Z1035 84),Z3830,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u90 Z1556 90),Z5022,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2277 107),(R Z5771 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2979 90),Z7253,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3271,Z7584,(R u65 Z115 65)⟩,⟨Z1177,(R Z4360 u124 124),Z1177,Z1177⟩,⟨Z1748,Z5477,Z1748,Z1748⟩,⟨(R u113 Z2552 113),(R Z5863 u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3500,Z7693,(R Z483 u26 26)⟩,⟨(R u90 Z1338 90),(R Z4585 u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z1931 109),(R Z5556 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,Z6735,Z2754,Z2754⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3686,Z7838,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u84 Z1456 84),Z4961,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5702 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2861,Z6879,Z2861,Z2861⟩⟩,⟨⟨Z1072,Z3868,Z1072,Z1072⟩,⟨Z1581,Z5038,Z1581,Z1581⟩,⟨Z2329,(R (R Z5787 u124 124) u127 127),Z2329,Z2329⟩,⟨Z3054,Z7419,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3139 109),Z7459,(R u1 Z8 1)⟩,⟨(R Z1119 u6 6),Z4064,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1627,Z5420,Z1627,Z1627⟩,⟨Z2478,(R (R Z5815 u124 124) u127 127),Z2478,Z2478⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3313 u124 124) u127 127),Z7618,(R Z189 u72 72)⟩,⟨Z1197,(R Z4420 u127 127),Z1197,Z1197⟩,⟨(R u107 Z1815 107),(R Z5498 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z6182,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3551,Z7763,(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 Z1358 90),(R (R Z4640 u102 102) u124 124),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2028,Z5579,Z2028,Z2028⟩,⟨Z2795,Z6806,Z2795,Z2795⟩⟩,⟨⟨(R Z959 u20 20),Z3762,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1503,(R Z4994 u102 102),Z1503,Z1503⟩,⟨(R u43 Z2225 43),Z5738,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2883,Z7133,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3185,Z7489,(R u65 Z29 65)⟩,⟨(R u70 Z1141 70),Z4100,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u16 Z1645 16),Z5448,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2508 113),(R (R Z5832 u102 102) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z326 u15 15),Z3351,Z7648,(R Z326 u15 15)⟩,⟨(R u84 Z1228 84),Z4520,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1859,Z5527,Z1859,Z1859⟩,⟨(R u84 Z2664 84),Z6426,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z589,Z3610,Z7782,Z589⟩,⟨Z1397,(R Z4690 u127 127),Z1397,Z1397⟩,⟨Z2057,Z5668,Z2057,Z2057⟩,⟨Z2832,Z6835,Z2832,Z2832⟩⟩,⟨⟨(R u84 Z1023 84),Z3810,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5010,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2246 43),Z5759,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),Z7193,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3232,Z7551,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1162,Z4328,Z1162,Z1162⟩,⟨(R Z1676 u80 80),(R Z5465 u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2524 49),(R Z5850 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3434,Z7673,(R u8 Z372 8)⟩,⟨Z1280,Z4562,Z1280,Z1280⟩,⟨Z1882,(R Z5543 u102 102),Z1882,Z1882⟩,⟨(R u113 Z2719 113),Z6587,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z3654,Z7811,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z4726 u124 124) u127 127),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2092,Z5688,Z2092,Z2092⟩,⟨Z2849,Z6863,Z2849,Z2849⟩⟩,⟨⟨(R u84 Z1039 84),Z3843,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1560,(R Z5026 u124 124),Z1560,Z1560⟩,⟨(R u45 Z2300 45),Z5775,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2991 90),Z7260,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3275,Z7593,(R u65 Z125 65)⟩,⟨Z1181,Z4384,Z1181,Z1181⟩,⟨Z1756,(R Z5481 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R Z5867 u124 124) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3506,Z7711,(R u90 Z488 90)⟩,⟨(R u90 Z1342 90),Z4596,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1960,(R Z5561 u102 102),Z1960,Z1960⟩,⟨Z2764,Z6747,Z2764,Z2764⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3710,Z7843,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1471,(R Z4965 u127 127),Z1471,Z1471⟩,⟨Z2175,(R (R Z5706 u124 124) u127 127),Z2175,Z2175⟩,⟨Z2867,Z7044,Z2867,Z2867⟩⟩,⟨⟨Z1089,Z3876,Z1089,Z1089⟩,⟨Z1590,Z5042,Z1590,Z1590⟩,⟨(R u45 Z2334 45),(R Z5791 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3065,Z7426,Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3153 u127 127),Z7468,(R u1 Z16 1)⟩,⟨Z1125,Z4076,Z1125,Z1125⟩,⟨Z1632,Z5424,Z1632,Z1632⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z5819 u102 102),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3318,Z7625,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,Z4488,Z1201,Z1201⟩,⟨(R u107 Z1828 107),(R Z5502 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,Z6314,Z2633,Z2633⟩⟩,⟨⟨(R u107 Z554 107),Z3559,Z7768,(R u107 Z554 107)⟩,⟨Z1362,(R (R Z4648 u102 102) u127 127),Z1362,Z1362⟩,⟨(R Z2044 u111 111),(R Z5583 u127 127),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2804,Z6812,Z2804,Z2804⟩⟩,⟨⟨(R u84 Z968 84),Z3767,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1513 u77 77),Z4998,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u107 Z2230 107),(R Z5746 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2887,Z7139,Z2887,Z2887⟩⟩⟩,⟨⟨⟨Z35,Z3195,Z7506,Z35⟩,⟨Z1150,Z4108,Z1150,Z1150⟩,⟨Z1655,Z5452,Z1655,Z1655⟩,⟨(R u113 Z2512 113),(R (R (R Z5836 u102 102) u124 124) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3388,Z7653,(R u79 Z343 79)⟩,⟨(R u84 Z1234 84),Z4536,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1866,(R Z5531 u127 127),Z1866,Z1866⟩,⟨(R Z2675 u124 124),Z6442,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z3616,Z7786,(R Z613 u80 80)⟩,⟨Z1401,(R Z4698 u124 124),Z1401,Z1401⟩,⟨Z2061,Z5674,Z2061,Z2061⟩,⟨(R Z2837 u127 127),Z6844,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u84 Z1027 84),Z3817,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u78 Z1548 78),Z5014,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2250 43),(R Z5763 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,Z7217,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3237,Z7568,(R u65 Z71 65)⟩,⟨Z1166,Z4342,Z1166,Z1166⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5469,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5854 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3473,Z7678,(R u1 Z408 1)⟩,⟨(R u90 Z1287 90),Z4570,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1887,Z5547,Z1887,Z1887⟩,⟨Z2731,Z6598,Z2731,Z2731⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3671,Z7822,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u90 Z1440 90),Z4952,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R Z2100 u72 72),Z5693,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,Z6868,Z2853,Z2853⟩⟩,⟨⟨Z1044,Z3858,Z1044,Z1044⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5030 u102 102),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2312 45),Z5779,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3002 43),Z7277,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z139,Z3279,Z7598,Z139⟩,⟨Z1185,Z4400,Z1185,Z1185⟩,⟨(R Z1778 u102 102),(R (R Z5485 u102 102) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2575,(R Z5871 u127 127),Z2575,Z2575⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3522,Z7736,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1346 90),Z4608,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z1967 u6 6),(R (R Z5565 u102 102) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2775,Z6760,Z2775,Z2775⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z3716,Z7848,(R (R Z905 u20 20) u26 26)⟩,⟨Z1477,Z4970,Z1477,Z1477⟩,⟨Z2179,Z5710,Z2179,Z2179⟩,⟨Z2871,Z7081,Z2871,Z2871⟩⟩,⟨⟨Z1094,Z3880,Z1094,Z1094⟩,⟨Z1600,(R Z5046 u127 127),Z1600,Z1600⟩,⟨(R u109 Z2358 109),Z5796,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3073,Z7433,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3171,Z7478,(R u65 Z21 65)⟩,⟨(R u70 Z1131 70),Z4084,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u16 Z1637 16),(R Z5428 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2492 49),(R Z5824 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3322,Z7629,(R u65 Z233 65)⟩,⟨(R u8 Z1209 8),Z4498,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1843,(R Z5506 u124 124),Z1843,Z1843⟩,⟨Z2649,Z6350,Z2649,Z2649⟩⟩,⟨⟨Z565,Z3581,Z7773,Z565⟩,⟨Z1383,(R Z4664 u124 124),Z1383,Z1383⟩,⟨Z2049,Z5653,Z2049,Z2049⟩,⟨Z2810,Z6820,Z2810,Z2810⟩⟩,⟨⟨Z988,Z3774,Z988,Z988⟩,⟨(R Z1518 u77 77),Z5002,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u107 Z2238 107),(R (R Z5751 u124 124) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,Z7144,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3202,Z7531,(R u1 Z43 1)⟩,⟨Z1154,Z4116,Z1154,Z1154⟩,⟨Z1662,Z5457,Z1662,Z1662⟩,⟨(R u113 Z2516 113),(R Z5840 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3412,Z7657,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1242,(R Z4552 u127 127),Z1242,Z1242⟩,⟨Z1874,Z5535,Z1874,Z1874⟩,⟨(R u49 Z2694 49),Z6478,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3633,Z7790,(R Z617 u80 80)⟩,⟨Z1409,(R Z4706 u127 127),Z1409,Z1409⟩,⟨(R u8 Z2065 8),(R Z5679 u127 127),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2841,Z6851,Z2841,Z2841⟩⟩,⟨⟨(R u84 Z1031 84),Z3825,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u90 Z1552 90),(R Z5018 u124 124),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u107 Z2270 107),(R (R Z5767 u102 102) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2960,Z7229,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3267,Z7574,(R u1 Z100 1)⟩,⟨Z1172,Z4352,Z1172,Z1172⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5473 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z5858,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3493,Z7683,(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),(R Z4578 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 Z1899 45),(R Z5551 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2746,Z6670,Z2746,Z2746⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3680,Z7833,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u84 Z1447 84),Z4957,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5698,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2857,Z6872,Z2857,Z2857⟩⟩,⟨⟨Z1067,Z3862,Z1067,Z1067⟩,⟨Z1574,(R Z5034 u102 102),Z1574,Z1574⟩,⟨(R u109 Z2322 109),(R Z5783 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3018 43),Z7414,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3283,Z7602,(R u8 Z159 8)⟩,⟨Z1189,Z4408,Z1189,Z1189⟩,⟨(R Z1782 u102 102),Z5490,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2579 49),Z5994,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3528,Z7740,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1350 90),(R Z4620 u127 127),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2015,Z5570,Z2015,Z2015⟩,⟨(R Z2783 u102 102),Z6786,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z3733,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1487,Z4974,Z1487,Z1487⟩,⟨Z2203,(R Z5714 u124 124),Z2203,Z2203⟩,⟨Z2875,Z7098,Z2875,Z2875⟩⟩,⟨⟨Z1099,Z3884,Z1099,Z1099⟩,⟨(R u79 Z1606 79),(R Z5050 u127 127),(R u79 Z1606 79),(R u79 Z1606 79)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5802,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3077,Z7451,Z3077,Z3077⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3115 45),Z7456,(R u1 Z4 1)⟩,⟨Z1108,Z4061,Z1108,Z1108⟩,⟨(R Z1620 u127 127),(R (R Z5055 u124 124) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u16 Z2455 16),(R Z5810 u127 127),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z182,Z3310,Z7612,Z182⟩,⟨Z1194,Z4415,Z1194,Z1194⟩,⟨(R u43 Z1801 43),Z5495,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),Z6118,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3545,Z7758,(R u43 Z522 43)⟩,⟨(R u90 Z1355 90),(R Z4632 u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2022,(R Z5576 u127 127),Z2022,Z2022⟩,⟨Z2790,Z6797,Z2790,Z2790⟩⟩,⟨⟨Z954,Z3759,Z954,Z954⟩,⟨Z1494,Z4991,Z1494,Z1494⟩,⟨(R u43 Z2213 43),(R Z5726 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,Z7117,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3181,Z7484,(R u65 Z26 65)⟩,⟨(R u70 Z1137 70),Z4094,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u16 Z1642 16),Z5445,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2505 49),(R (R Z5829 u102 102) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3335,Z7643,Z300⟩,⟨(R u8 Z1217 8),(R Z4512 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1856,Z5523,Z1856,Z1856⟩,⟨(R Z2654 u20 20),Z6414,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z579,Z3601,Z7779,Z579⟩,⟨Z1391,Z4680,Z1391,Z1391⟩,⟨Z2054,(R Z5664 u102 102),Z2054,Z2054⟩,⟨Z2819,Z6828,Z2819,Z2819⟩⟩,⟨⟨(R u84 Z1020 84),Z3799,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1534,Z5007,Z1534,Z1534⟩,⟨(R u43 Z2243 43),Z5756,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2916,Z7172,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3209,Z7536,(R u65 Z64 65)⟩,⟨Z1159,Z4322,Z1159,Z1159⟩,⟨Z1673,Z5462,Z1673,Z1673⟩,⟨(R u113 Z2521 113),(R Z5846 u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3427,Z7667,(R u8 Z363 8)⟩,⟨(R Z1276 u26 26),(R Z4557 u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1879,Z5540,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3651,Z7795,(R u78 (R u70 Z717 70) 78)⟩,⟨Z1420,(R Z4720 u127 127),Z1420,Z1420⟩,⟨Z2080,(R Z5685 u102 102),Z2080,Z2080⟩,⟨Z2846,Z6857,Z2846,Z2846⟩⟩,⟨⟨(R u84 Z1036 84),Z3831,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5023,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R Z2294 u124 124),Z5772,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u90 Z2982 90),Z7257,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3272,Z7587,(R u65 Z116 65)⟩,⟨Z1178,Z4362,Z1178,Z1178⟩,⟨Z1749,(R Z5478 u124 124),Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z5864,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3501,Z7701,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1339 90),(R Z4586 u127 127),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z1939 u102 102),Z5557,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2756,Z6739,Z2756,Z2756⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3688,Z7839,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,Z4962,Z1466,Z1466⟩,⟨Z2155,Z5703,Z2155,Z2155⟩,⟨Z2864,Z6880,Z2864,Z2864⟩⟩,⟨⟨Z1077,Z3873,Z1077,Z1077⟩,⟨Z1583,(R Z5039 u124 124),Z1583,Z1583⟩,⟨(R u45 Z2330 45),(R Z5788 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3057,Z7421,Z3057,Z3057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3141 109),Z7460,(R u1 Z9 1)⟩,⟨(R Z1120 u6 6),Z4066,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u16 Z1628 16),Z5421,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2482 u111 111),(R Z5816 u127 127),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z194,(R Z3314 u127 127),Z7619,Z194⟩,⟨Z1198,Z4472,Z1198,Z1198⟩,⟨(R u107 Z1818 107),Z5499,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z6230,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3553,Z7764,(R u107 Z547 107)⟩,⟨(R u90 Z1359 90),(R Z4642 u102 102),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2029,(R Z5580 u127 127),Z2029,Z2029⟩,⟨Z2796,Z6808,Z2796,Z2796⟩⟩,⟨⟨(R Z960 u20 20),Z3763,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1505,Z4995,Z1505,Z1505⟩,⟨(R u107 Z2226 107),Z5743,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2884,Z7134,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3186,Z7492,(R u65 Z30 65)⟩,⟨Z1143,Z4102,Z1143,Z1143⟩,⟨Z1647,Z5449,Z1647,Z1647⟩,⟨(R u113 Z2509 113),(R Z5833 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3357,Z7649,(R u79 Z340 79)⟩,⟨Z1229,(R Z4524 u102 102),Z1229,Z1229⟩,⟨Z1862,Z5528,Z1862,Z1862⟩,⟨(R u84 Z2667 84),Z6430,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z605,Z3613,Z7783,Z605⟩,⟨Z1398,(R Z4692 u127 127),Z1398,Z1398⟩,⟨(R u8 Z2058 8),(R Z5669 u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2834 u127 127),Z6839,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u84 Z1024 84),Z3811,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5011 u127 127),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),(R Z5760 u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),Z7199,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3234,Z7556,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z4334,Z1163,Z1163⟩,⟨(R Z1677 u80 80),Z5466,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z5851 u124 124) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3437,Z7674,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1281 90),Z4564,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1884,Z5544,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z6590,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z3656,Z7814,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z4728 u124 124) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R (R Z2097 u72 72) u102 102),Z5689,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2850,Z6864,Z2850,Z2850⟩⟩,⟨⟨(R u84 Z1040 84),Z3847,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u78 Z1561 78),Z5027,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2309 45),(R Z5776 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2992 90),Z7261,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3276,Z7595,(R u65 Z126 65)⟩,⟨Z1182,Z4388,Z1182,Z1182⟩,⟨Z1771,(R Z5482 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z5868 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3517,Z7733,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),Z4598,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1964,(R Z5562 u102 102),Z1964,Z1964⟩,⟨Z2769,Z6751,Z2769,Z2769⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3712,Z7844,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1472,Z4967,Z1472,Z1472⟩,⟨Z2176,(R Z5707 u127 127),Z2176,Z2176⟩,⟨Z2868,Z7069,Z2868,Z2868⟩⟩,⟨⟨Z1090,Z3877,Z1090,Z1090⟩,⟨(R Z1593 u15 15),Z5043,(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u45 Z2335 45),(R Z5792 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,Z7428,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,Z7469,(R u1 Z18 1)⟩,⟨(R u70 Z1127 70),Z4078,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u16 Z1633 16),Z5425,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z5820 u102 102) u124 124),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3319,Z7626,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1203,Z4492,Z1203,Z1203⟩,⟨Z1837,(R Z5503 u124 124),Z1837,Z1837⟩,⟨Z2634,Z6326,Z2634,Z2634⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3572,Z7769,(R u107 (R u79 Z556 79) 107)⟩,⟨Z1365,Z4652,Z1365,Z1365⟩,⟨(R Z2046 u111 111),(R Z5584 u124 124),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2807,Z6813,Z2807,Z2807⟩⟩,⟨⟨(R u84 Z969 84),Z3769,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1515 u77 77),(R Z4999 u124 124),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u107 Z2232 107),(R Z5747 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2888,Z7140,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3198,Z7508,(R u1 Z37 1)⟩,⟨Z1151,(R Z4110 u124 124),Z1151,Z1151⟩,⟨Z1656,(R Z5453 u127 127),Z1656,Z1656⟩,⟨(R u113 Z2513 113),(R (R Z5837 u102 102) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3392,Z7654,(R u79 Z344 79)⟩,⟨Z1236,Z4538,Z1236,Z1236⟩,⟨Z1867,Z5532,Z1867,Z1867⟩,⟨Z2681,Z6446,Z2681,Z2681⟩⟩,⟨⟨(R Z614 u80 80),Z3619,Z7787,(R Z614 u80 80)⟩,⟨Z1404,(R Z4700 u124 124),Z1404,Z1404⟩,⟨(R u8 Z2062 8),Z5675,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2838 u127 127),Z6848,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u84 Z1028 84),Z3818,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1549,Z5015,Z1549,Z1549⟩,⟨(R u43 Z2251 43),(R Z5764 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2949,Z7218,Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z88,Z3264,Z7569,Z88⟩,⟨Z1167,Z4344,Z1167,Z1167⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5470 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),Z5855,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3488,Z7679,(R u1 Z414 1)⟩,⟨(R u90 Z1290 90),Z4572,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1888,(R Z5548 u124 124),Z1888,Z1888⟩,⟨Z2734,Z6599,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3672,Z7825,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z4954,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R Z2101 u72 72) u102 102),Z5694,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2854,Z6869,Z2854,Z2854⟩⟩,⟨⟨Z1063,Z3859,Z1063,Z1063⟩,⟨(R u78 Z1565 78),(R Z5031 u102 102),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2314 109),(R Z5780 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3005 43),Z7402,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z141,Z3280,Z7599,Z141⟩,⟨Z1186,Z4402,Z1186,Z1186⟩,⟨(R Z1779 u102 102),(R Z5486 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z5872 u124 124) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3524,Z7737,(R u78 Z498 78)⟩,⟨(R u90 Z1347 90),(R Z4612 u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z1969 u6 6),Z5566,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2778,Z6780,Z2778,Z2778⟩⟩,⟨⟨(R Z906 u20 20),Z3718,Z7850,(R Z906 u20 20)⟩,⟨Z1480,(R Z4971 u102 102),Z1480,Z1480⟩,⟨Z2195,Z5711,Z2195,Z2195⟩,⟨Z2872,Z7086,Z2872,Z2872⟩⟩,⟨⟨Z1095,Z3881,Z1095,Z1095⟩,⟨(R u79 Z1601 79),Z5047,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5797,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3074,Z7444,Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3173,Z7479,(R u65 Z22 65)⟩,⟨(R u70 Z1133 70),Z4086,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1638,Z5429,Z1638,Z1638⟩,⟨(R u49 Z2495 49),(R (R Z5825 u102 102) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3324,Z7631,(R u65 Z239 65)⟩,⟨Z1210,Z4500,Z1210,Z1210⟩,⟨Z1847,(R (R Z5507 u124 124) u127 127),Z1847,Z1847⟩,⟨(R Z2650 u20 20),Z6366,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z568,Z3582,Z7775,Z568⟩,⟨Z1385,Z4668,Z1385,Z1385⟩,⟨Z2050,Z5658,Z2050,Z2050⟩,⟨Z2811,Z6822,Z2811,Z2811⟩⟩,⟨⟨(R u84 Z1016 84),Z3793,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1519,Z5003,Z1519,Z1519⟩,⟨(R u107 Z2239 107),(R Z5752 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,Z7152,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3205,Z7532,(R u1 Z44 1)⟩,⟨Z1155,(R Z4118 u127 127),Z1155,Z1155⟩,⟨Z1664,Z5458,Z1664,Z1664⟩,⟨(R u113 Z2517 113),(R Z5842 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3413,Z7658,(R u8 Z359 8)⟩,⟨(R u84 Z1245 84),Z4553,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1875,Z5536,Z1875,Z1875⟩,⟨(R u49 Z2700 49),Z6490,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u45 Z637 45),Z3637,Z7791,(R u45 Z637 45)⟩,⟨Z1410,(R Z4708 u127 127),Z1410,Z1410⟩,⟨Z2066,(R Z5681 u102 102),Z2066,Z2066⟩,⟨Z2842,Z6852,Z2842,Z2842⟩⟩,⟨⟨(R u84 Z1032 84),Z3826,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u78 Z1553 78),Z5019,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2272 107),Z5768,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2968 u26 26),Z7232,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3268,Z7575,(R u1 Z101 1)⟩,⟨Z1173,Z4354,Z1173,Z1173⟩,⟨Z1731,Z5474,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z5859 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3495,Z7684,(R Z455 u77 77)⟩,⟨(R u90 Z1335 90),(R Z4580 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z1904 45),Z5553,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2748,Z6671,Z2748,Z2748⟩⟩,⟨⟨(R u16 (R (R Z800 u14 14) u15 15) 16),Z3682,Z7834,(R u16 (R (R Z800 u14 14) u15 15) 16)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z4958 u102 102),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5699 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2858,Z6873,Z2858,Z2858⟩⟩,⟨⟨Z1068,Z3863,Z1068,Z1068⟩,⟨Z1576,(R (R Z5035 u102 102) u127 127),Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z5784,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),Z7415,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3284,Z7603,(R Z165 u20 20)⟩,⟨Z1190,(R Z4410 u124 124),Z1190,Z1190⟩,⟨Z1784,(R Z5491 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2588 49),Z6005,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3531,Z7744,(R u78 Z503 78)⟩,⟨(R u90 Z1351 90),(R Z4624 u102 102),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2017,Z5572,Z2017,Z2017⟩,⟨(R Z2784 u102 102),Z6787,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z3735,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1488,Z4975,Z1488,Z1488⟩,⟨Z2204,Z5715,Z2204,Z2204⟩,⟨Z2876,Z7103,Z2876,Z2876⟩⟩,⟨⟨Z1100,Z3885,Z1100,Z1100⟩,⟨Z1609,(R Z5051 u124 124),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5806 u127 127),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3078,Z7452,Z3078,Z3078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3121 45),Z7457,(R u1 Z5 1)⟩,⟨Z1110,Z4062,Z1110,Z1110⟩,⟨Z1625,(R Z5056 u127 127),Z1625,Z1625⟩,⟨Z2456,(R Z5811 u124 124),Z2456,Z2456⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z3311 u124 124) u127 127),Z7614,(R u84 Z183 84)⟩,⟨Z1195,Z4416,Z1195,Z1195⟩,⟨(R u43 Z1802 43),(R Z5496 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2613 113),Z6134,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z533 u15 15),Z3546,Z7759,(R Z533 u15 15)⟩,⟨(R u90 Z1356 90),(R Z4636 u102 102),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2025,Z5577,Z2025,Z2025⟩,⟨Z2791,Z6800,Z2791,Z2791⟩⟩,⟨⟨(R Z957 u20 20),Z3760,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1497,Z4992,Z1497,Z1497⟩,⟨(R u43 Z2222 43),(R (R Z5731 u102 102) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,Z7125,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3182,Z7485,(R u65 Z27 65)⟩,⟨(R u70 Z1138 70),Z4096,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1643,(R Z5446 u102 102),Z1643,Z1643⟩,⟨(R u113 Z2506 113),(R Z5830 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3337,Z7644,(R u8 Z307 8)⟩,⟨(R u8 Z1221 8),Z4514,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1857,(R Z5524 u102 102),Z1857,Z1857⟩,⟨Z2660,Z6418,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z582 16),Z3602,Z7780,(R u16 Z582 16)⟩,⟨Z1392,(R Z4682 u124 124),Z1392,Z1392⟩,⟨Z2055,Z5665,Z2055,Z2055⟩,⟨Z2820,Z6830,Z2820,Z2820⟩⟩,⟨⟨(R u84 Z1021 84),Z3800,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5008,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2244 43),Z5757,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2921 113),Z7189,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3210,Z7537,(R u65 Z65 65)⟩,⟨Z1160,Z4324,Z1160,Z1160⟩,⟨(R Z1674 u80 80),(R Z5463 u127 127),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2522,(R Z5847 u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3432,Z7668,(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1278 u26 26),(R Z4558 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1880,(R Z5541 u127 127),Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z6585,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z3652,Z7796,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1423,(R Z4722 u124 124),Z1423,Z1423⟩,⟨Z2081,(R (R Z5686 u102 102) u127 127),Z2081,Z2081⟩,⟨Z2847,Z6858,Z2847,Z2847⟩⟩,⟨⟨(R u84 Z1037 84),Z3833,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u90 Z1558 90),Z5024,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2297 45),(R Z5773 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2989,Z7258,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3273,Z7588,(R u65 Z117 65)⟩,⟨Z1179,Z4364,Z1179,Z1179⟩,⟨Z1754,Z5479,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z5865 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3503,Z7704,(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1340 90),(R Z4587 u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z1949,(R Z5558 u127 127),Z1949,Z1949⟩,⟨Z2757,Z6741,Z2757,Z2757⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3707,Z7841,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1467,(R Z4963 u124 124),Z1467,Z1467⟩,⟨Z2170,(R Z5704 u127 127),Z2170,Z2170⟩,⟨Z2865,Z6882,Z2865,Z2865⟩⟩,⟨⟨Z1082,Z3874,Z1082,Z1082⟩,⟨Z1585,Z5040,Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R Z5789 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3061,Z7422,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3150 109),Z7464,(R u1 Z12 1)⟩,⟨Z1123,Z4068,Z1123,Z1123⟩,⟨Z1630,Z5422,Z1630,Z1630⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z5817 u102 102),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3315 u124 124) u127 127),Z7622,(R u1 Z206 1)⟩,⟨Z1199,Z4474,Z1199,Z1199⟩,⟨(R u107 Z1819 107),(R Z5500 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z6298,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z548 107),Z3555,Z7765,(R u107 Z548 107)⟩,⟨Z1360,(R Z4644 u102 102),Z1360,Z1360⟩,⟨Z2032,(R Z5581 u124 124),Z2032,Z2032⟩,⟨Z2797,Z6809,Z2797,Z2797⟩⟩,⟨⟨Z962,Z3764,Z962,Z962⟩,⟨Z1507,Z4996,Z1507,Z1507⟩,⟨(R u107 Z2228 107),(R Z5744 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,Z7137,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3188,Z7497,(R u65 Z32 65)⟩,⟨Z1148,Z4104,Z1148,Z1148⟩,⟨Z1652,Z5450,Z1652,Z1652⟩,⟨(R u113 Z2510 113),(R (R Z5834 u102 102) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3359,Z7651,(R u79 Z341 79)⟩,⟨Z1231,Z4528,Z1231,Z1231⟩,⟨Z1863,(R Z5529 u124 124),Z1863,Z1863⟩,⟨(R u84 Z2670 84),Z6434,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z611,Z3614,Z7784,Z611⟩,⟨Z1399,Z4694,Z1399,Z1399⟩,⟨(R u8 Z2059 8),Z5670,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2835 u127 127),Z6841,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u84 Z1025 84),Z3813,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u90 Z1546 90),Z5012,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u43 Z2248 43),(R Z5761 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2937 113),Z7206,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3235,Z7560,(R u65 Z69 65)⟩,⟨Z1164,Z4336,Z1164,Z1164⟩,⟨Z1678,Z5467,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R Z5852 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3439,Z7675,(R u8 (R Z376 u6 6) 8)⟩,⟨(R u90 Z1283 90),Z4566,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1885,Z5545,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z6594,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z3658,Z7816,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z4730 u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R (R Z2098 u72 72) u102 102),Z5691,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2851,Z6866,Z2851,Z2851⟩⟩,⟨⟨(R u84 Z1041 84),Z3848,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5028 u127 127),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2310 45),Z5777,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2993 u124 124),Z7262,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3277,Z7596,(R u65 Z127 65)⟩,⟨Z1183,(R Z4392 u102 102),Z1183,Z1183⟩,⟨Z1772,(R Z5483 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z5869 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3519,Z7734,(R u78 Z492 78)⟩,⟨(R u90 Z1344 90),Z4600,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z1965 u6 6),(R (R Z5563 u102 102) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2771,Z6755,Z2771,Z2771⟩⟩,⟨⟨Z883,Z3713,Z7845,Z883⟩,⟨Z1474,Z4968,Z1474,Z1474⟩,⟨Z2177,Z5708,Z2177,Z2177⟩,⟨Z2869,Z7073,Z2869,Z2869⟩⟩,⟨⟨Z1091,Z3878,Z1091,Z1091⟩,⟨(R Z1597 u15 15),(R Z5044 u124 124),(R Z1597 u15 15),(R Z1597 u15 15)⟩,⟨(R u45 Z2337 45),(R (R Z5793 u102 102) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3070,Z7429,Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3163,Z7474,(R u65 Z19 65)⟩,⟨Z1128,Z4080,Z1128,Z1128⟩,⟨Z1634,Z5426,Z1634,Z1634⟩,⟨(R u49 Z2490 49),(R (R Z5822 u102 102) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3320,Z7627,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1204 8),Z4494,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1840,Z5504,Z1840,Z1840⟩,⟨Z2639,Z6334,Z2639,Z2639⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3574,Z7771,(R u107 (R u79 Z557 79) 107)⟩,⟨Z1368,Z4656,Z1368,Z1368⟩,⟨(R Z2047 u111 111),(R (R Z5585 u124 124) u127 127),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2808,Z6814,Z2808,Z2808⟩⟩,⟨⟨(R u84 Z971 84),Z3771,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1516 u77 77),Z5000,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u107 Z2233 107),(R Z5749 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,Z7141,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3199,Z7513,(R u1 Z38 1)⟩,⟨Z1152,(R Z4112 u124 124),Z1152,Z1152⟩,⟨Z1658,Z5454,Z1658,Z1658⟩,⟨(R u113 Z2514 113),Z5838,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3395,Z7655,(R u79 Z346 79)⟩,⟨(R u84 Z1238 84),Z4540,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1869,Z5533,Z1869,Z1869⟩,⟨(R u49 Z2682 49),Z6458,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z615,Z3620,Z7788,Z615⟩,⟨Z1407,Z4702,Z1407,Z1407⟩,⟨Z2063,Z5676,Z2063,Z2063⟩,⟨(R Z2839 u127 127),Z6849,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u84 Z1029 84),Z3821,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u90 Z1550 90),Z5016,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u43 Z2252 43),(R (R Z5765 u102 102) u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2952,Z7224,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3265,Z7572,(R u1 Z89 1)⟩,⟨Z1168,Z4346,Z1168,Z1168⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5471,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5856 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3489,Z7681,(R u65 Z434 65)⟩,⟨Z1293,Z4574,Z1293,Z1293⟩,⟨Z1889,Z5549,Z1889,Z1889⟩,⟨Z2736,Z6650,Z2736,Z2736⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3675,Z7829,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u90 Z1442 90),Z4955,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2102,Z5696,Z2102,Z2102⟩,⟨Z2855,Z6870,Z2855,Z2855⟩⟩,⟨⟨Z1064,Z3860,Z1064,Z1064⟩,⟨Z1572,(R Z5032 u102 102),Z1572,Z1572⟩,⟨(R u109 Z2315 109),Z5781,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3007 43),Z7411,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3281,Z7600,(R u8 Z148 8)⟩,⟨Z1187,Z4404,Z1187,Z1187⟩,⟨(R Z1780 u102 102),(R (R Z5487 u102 102) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2577 49),Z5903,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3525,Z7738,(R u90 Z499 90)⟩,⟨(R u90 Z1348 90),Z4614,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1996,Z5567,Z1996,Z1996⟩,⟨(R Z2781 u102 102),Z6781,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z3719,Z7851,(R (R Z907 u20 20) u26 26)⟩,⟨Z1481,Z4972,Z1481,Z1481⟩,⟨Z2201,Z5712,Z2201,Z2201⟩,⟨Z2873,Z7092,Z2873,Z2873⟩⟩,⟨⟨Z1096,Z3882,Z1096,Z1096⟩,⟨Z1603,(R Z5048 u124 124),Z1603,Z1603⟩,⟨(R u109 Z2361 109),Z5798,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3075,Z7448,Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3176,Z7481,(R u65 Z23 65)⟩,⟨Z1134,Z4088,Z1134,Z1134⟩,⟨(R u16 Z1639 16),(R Z5430 u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2496 49),(R Z5826 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3325,Z7632,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1211 8),(R Z4502 u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1849,(R Z5508 u127 127),Z1849,Z1849⟩,⟨(R Z2651 u20 20),Z6402,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 Z571 16),Z3585,Z7776,(R u16 Z571 16)⟩,⟨Z1387,(R Z4672 u127 127),Z1387,Z1387⟩,⟨Z2051,Z5659,Z2051,Z2051⟩,⟨Z2812,Z6823,Z2812,Z2812⟩⟩,⟨⟨(R u84 Z1017 84),Z3794,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1521,(R Z5004 u102 102),Z1521,Z1521⟩,⟨(R u107 Z2240 107),(R Z5753 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,Z7158,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3206,Z7533,(R u1 Z45 1)⟩,⟨Z1156,(R Z4120 u127 127),Z1156,Z1156⟩,⟨Z1666,Z5459,Z1666,Z1666⟩,⟨(R u113 Z2518 113),Z5843,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3415,Z7659,(R u8 Z360 8)⟩,⟨(R Z1251 u72 72),Z4554,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1876,Z5537,Z1876,Z1876⟩,⟨Z2705,Z6566,Z2705,Z2705⟩⟩,⟨⟨(R u45 Z638 45),Z3639,Z7792,(R u45 Z638 45)⟩,⟨Z1411,(R Z4710 u124 124),Z1411,Z1411⟩,⟨(R u8 Z2067 8),(R Z5682 u102 102),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2843,Z6853,Z2843,Z2843⟩⟩,⟨⟨(R u84 Z1033 84),Z3827,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1554,(R Z5020 u127 127),Z1554,Z1554⟩,⟨(R u107 Z2273 107),Z5769,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2971 u26 26),Z7237,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3269,Z7576,(R u1 Z102 1)⟩,⟨Z1175,Z4356,Z1175,Z1175⟩,⟨Z1742,Z5475,Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R Z5860 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3496,Z7686,Z459⟩,⟨(R u90 Z1336 90),Z4582,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1913,Z5554,Z1913,Z1913⟩,⟨Z2749,Z6686,Z2749,Z2749⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3683,Z7836,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1451 90),Z4959,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5700,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z6874,Z2859,Z2859⟩⟩,⟨⟨Z1070,Z3864,Z1070,Z1070⟩,⟨Z1577,Z5036,Z1577,Z1577⟩,⟨(R u109 Z2325 109),(R Z5785 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3045 107),Z7417,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z176,Z3304,Z7604,Z176⟩,⟨Z1191,(R Z4412 u124 124),Z1191,Z1191⟩,⟨(R u43 Z1789 43),Z5492,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z6006,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3533,Z7750,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1352 90),(R Z4626 u102 102),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2018,Z5573,Z2018,Z2018⟩,⟨(R Z2785 u102 102),Z6788,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u90 Z926 90),Z3739,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1490,(R Z4976 u124 124),Z1490,Z1490⟩,⟨Z2206,(R Z5716 u127 127),Z2206,Z2206⟩,⟨Z2877,Z7109,Z2877,Z2877⟩⟩,⟨⟨Z1102,Z3886,Z1102,Z1102⟩,⟨(R u79 Z1610 79),Z5052,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5807,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,Z7453,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3137 109),Z7458,(R u1 Z7 1)⟩,⟨Z1113,Z4063,Z1113,Z1113⟩,⟨Z1626,Z5419,Z1626,Z1626⟩,⟨Z2475,(R Z5814 u124 124),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z3312 u124 124) u127 127),Z7617,(R u84 Z187 84)⟩,⟨Z1196,(R Z4418 u127 127),Z1196,Z1196⟩,⟨Z1807,Z5497,Z1807,Z1807⟩,⟨(R u113 Z2614 113),Z6166,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3547,Z7762,(R u107 Z542 107)⟩,⟨(R u90 Z1357 90),(R (R Z4638 u102 102) u124 124),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2026,(R Z5578 u124 124),Z2026,Z2026⟩,⟨Z2794,Z6805,Z2794,Z2794⟩⟩,⟨⟨(R Z958 u20 20),Z3761,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1499,Z4993,Z1499,Z1499⟩,⟨(R u43 Z2223 43),(R Z5735 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2882,Z7128,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3184,Z7488,(R u65 Z28 65)⟩,⟨(R u70 Z1140 70),Z4098,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u16 Z1644 16),Z5447,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2507 113),(R (R Z5831 u102 102) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3339,Z7646,(R u8 Z310 8)⟩,⟨(R Z1223 u20 20),Z4516,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1858,Z5526,Z1858,Z1858⟩,⟨(R u84 Z2661 84),Z6422,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u16 Z584 16),Z3606,Z7781,(R u16 Z584 16)⟩,⟨Z1393,Z4688,Z1393,Z1393⟩,⟨(R u8 Z2056 8),Z5667,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2823,Z6833,Z2823,Z2823⟩⟩,⟨⟨(R u84 Z1022 84),Z3806,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1541 u26 26),(R Z5009 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u43 Z2245 43),(R Z5758 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2924 113),Z7190,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3220,Z7538,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1161,Z4326,Z1161,Z1161⟩,⟨(R Z1675 u80 80),Z5464,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2523 49),Z5848,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3433,Z7672,(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1279 u26 26),(R Z4560 u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1881,Z5542,Z1881,Z1881⟩,⟨(R u113 Z2718 113),Z6586,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u79 Z767 79),Z3653,Z7807,(R u79 Z767 79)⟩,⟨Z1432,(R Z4724 u124 124),Z1432,Z1432⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨Z2848,Z6860,Z2848,Z2848⟩⟩,⟨⟨(R u84 Z1038 84),Z3842,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u78 Z1559 78),Z5025,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2299 45),Z5774,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2990 90),Z7259,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3274,Z7592,(R u65 Z118 65)⟩,⟨Z1180,Z4382,Z1180,Z1180⟩,⟨Z1755,(R Z5480 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z5866 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3505,Z7708,(R u78 Z486 78)⟩,⟨(R u90 Z1341 90),(R Z4588 u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1955,(R Z5560 u102 102),Z1955,Z1955⟩,⟨Z2762,Z6742,Z2762,Z2762⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3708,Z7842,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,Z4964,Z1468,Z1468⟩,⟨Z2174,(R Z5705 u124 124),Z2174,Z2174⟩,⟨Z2866,Z6883,Z2866,Z2866⟩⟩,⟨⟨Z1083,Z3875,Z1083,Z1083⟩,⟨Z1587,(R Z5041 u127 127),Z1587,Z1587⟩,⟨(R u45 Z2332 45),(R Z5790 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3063,Z7425,Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3151 109),Z7467,(R u1 Z14 1)⟩,⟨(R u70 Z1124 70),Z4074,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u16 Z1631 16),(R Z5423 u102 102),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z5818 u102 102),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3316 u124 124),Z7623,(R u1 Z213 1)⟩,⟨Z1200,Z4476,Z1200,Z1200⟩,⟨(R u107 Z1827 107),Z5501,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z6302,Z2628,Z2628⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3557,Z7767,(R u107 (R u79 Z551 79) 107)⟩,⟨Z1361,(R (R Z4646 u102 102) u127 127),Z1361,Z1361⟩,⟨(R Z2043 u111 111),Z5582,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2801,Z6811,Z2801,Z2801⟩⟩,⟨⟨(R u84 Z967 84),Z3765,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1510,Z4997,Z1510,Z1510⟩,⟨(R u107 Z2229 107),Z5745,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2886,Z7138,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3189,Z7503,(R u65 Z34 65)⟩,⟨Z1149,Z4106,Z1149,Z1149⟩,⟨Z1653,(R Z5451 u124 124),Z1653,Z1653⟩,⟨(R u113 Z2511 113),(R (R Z5835 u102 102) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z342,Z3382,Z7652,Z342⟩,⟨(R u84 Z1232 84),Z4534,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1864,Z5530,Z1864,Z1864⟩,⟨(R u84 Z2673 84),Z6438,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z612 u80 80),Z3615,Z7785,(R Z612 u80 80)⟩,⟨Z1400,Z4696,Z1400,Z1400⟩,⟨Z2060,(R Z5671 u127 127),Z2060,Z2060⟩,⟨Z2836,Z6842,Z2836,Z2836⟩⟩,⟨⟨(R u84 Z1026 84),Z3816,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1547,(R Z5013 u102 102),Z1547,Z1547⟩,⟨(R u43 Z2249 43),(R Z5762 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,Z7215,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3236,Z7567,(R u65 Z70 65)⟩,⟨Z1165,(R Z4340 u102 102),Z1165,Z1165⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5468,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z5853,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3471,Z7677,Z406⟩,⟨(R u90 Z1286 90),Z4568,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1886,Z5546,Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z6597,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z3668,Z7819,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z4732 u127 127),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z5692 u127 127),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2852,Z6867,Z2852,Z2852⟩⟩,⟨⟨Z1042,Z3854,Z1042,Z1042⟩,⟨(R u90 Z1563 90),(R Z5029 u102 102),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2311 45),(R Z5778 u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z7264,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3278,Z7597,(R u65 Z128 65)⟩,⟨Z1184,Z4398,Z1184,Z1184⟩,⟨Z1773,(R Z5484 u102 102),Z1773,Z1773⟩,⟨Z2574,(R (R Z5870 u124 124) u127 127),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z496 78),Z3521,Z7735,(R u78 Z496 78)⟩,⟨(R u90 Z1345 90),Z4604,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R Z1966 u6 6),(R Z5564 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2773,Z6758,Z2773,Z2773⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z3715,Z7847,(R (R Z904 u20 20) u26 26)⟩,⟨Z1475,Z4969,Z1475,Z1475⟩,⟨Z2178,(R Z5709 u102 102),Z2178,Z2178⟩,⟨Z2870,Z7078,Z2870,Z2870⟩⟩,⟨⟨Z1093,Z3879,Z1093,Z1093⟩,⟨Z1599,Z5045,Z1599,Z1599⟩,⟨(R u109 Z2356 109),(R Z5794 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3072,Z7430,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3169,Z7475,(R u65 Z20 65)⟩,⟨(R u70 Z1129 70),Z4082,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1636,Z5427,Z1636,Z1636⟩,⟨(R u49 Z2491 49),(R Z5823 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3321,Z7628,(R u65 Z232 65)⟩,⟨Z1205,Z4496,Z1205,Z1205⟩,⟨Z1841,(R Z5505 u127 127),Z1841,Z1841⟩,⟨Z2645,Z6346,Z2645,Z2645⟩⟩,⟨⟨(R u107 Z558 107),Z3575,Z7772,(R u107 Z558 107)⟩,⟨Z1371,Z4660,Z1371,Z1371⟩,⟨(R Z2048 u111 111),(R Z5586 u127 127),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2809,Z6817,Z2809,Z2809⟩⟩,⟨⟨Z980,Z3773,Z980,Z980⟩,⟨(R Z1517 u77 77),(R Z5001 u127 127),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u107 Z2234 107),(R Z5750 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2890,Z7142,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3201,Z7522,(R u1 Z39 1)⟩,⟨Z1153,Z4114,Z1153,Z1153⟩,⟨Z1660,Z5455,Z1660,Z1660⟩,⟨(R u113 Z2515 113),Z5839,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3399,Z7656,(R Z349 u72 72)⟩,⟨(R u84 Z1240 84),(R Z4544 u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1870,(R Z5534 u102 102),Z1870,Z1870⟩,⟨(R u49 Z2688 49),Z6470,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3632,Z7789,(R Z616 u80 80)⟩,⟨Z1408,Z4704,Z1408,Z1408⟩,⟨(R u8 Z2064 8),Z5678,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨(R u84 Z1030 84),Z3823,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5017,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2269 107),(R Z5766 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2958,Z7226,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3266,Z7573,(R u1 Z91 1)⟩,⟨Z1169,Z4348,Z1169,Z1169⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5472 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5857 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3491,Z7682,(R u65 Z440 65)⟩,⟨Z1306,Z4576,Z1306,Z1306⟩,⟨(R u45 Z1892 45),(R Z5550 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2737,Z6669,Z2737,Z2737⟩⟩,⟨⟨(R u16 Z796 16),Z3677,Z7832,(R u16 Z796 16)⟩,⟨Z1445,Z4956,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5697 u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,Z6871,Z2856,Z2856⟩⟩,⟨⟨Z1065,Z3861,Z1065,Z1065⟩,⟨Z1573,(R (R Z5033 u102 102) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2316 109),(R Z5782 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3009 43),Z7413,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3282,Z7601,(R u8 Z154 8)⟩,⟨Z1188,Z4406,Z1188,Z1188⟩,⟨Z1781,Z5488,Z1781,Z1781⟩,⟨(R u49 Z2578 49),Z5978,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3527,Z7739,(R u90 Z501 90)⟩,⟨(R u90 Z1349 90),Z4616,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2006,(R Z5569 u124 124),Z2006,Z2006⟩,⟨Z2782,Z6784,Z2782,Z2782⟩⟩,⟨⟨(R Z908 u26 26),Z3721,Z7852,(R Z908 u26 26)⟩,⟨Z1483,Z4973,Z1483,Z1483⟩,⟨Z2202,Z5713,Z2202,Z2202⟩,⟨Z2874,Z7095,Z2874,Z2874⟩⟩,⟨⟨Z1097,Z3883,Z1097,Z1097⟩,⟨(R u79 Z1604 79),Z5049,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5800,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3076,Z7449,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3179,Z7482,(R u65 Z24 65)⟩,⟨(R u70 Z1135 70),(R Z4090 u102 102),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1640,Z5443,Z1640,Z1640⟩,⟨(R u49 Z2499 49),(R (R Z5827 u102 102) u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3326,Z7634,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u8 Z1215 8),(R Z4504 u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1850,Z5521,Z1850,Z1850⟩,⟨(R Z2652 u20 20),Z6406,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u16 Z576 16),Z3589,Z7777,(R u16 Z576 16)⟩,⟨Z1388,Z4676,Z1388,Z1388⟩,⟨Z2052,(R Z5660 u124 124),Z2052,Z2052⟩,⟨Z2816,Z6824,Z2816,Z2816⟩⟩,⟨⟨(R u84 Z1018 84),Z3795,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1523,Z5005,Z1523,Z1523⟩,⟨(R (R u107 Z2241 107) u111 111),Z5754,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u49 Z2902 49),Z7160,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3207,Z7534,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1157,Z4314,Z1157,Z1157⟩,⟨Z1669,Z5460,Z1669,Z1669⟩,⟨(R u113 Z2519 113),(R Z5844 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3417,Z7663,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1254,Z4555,Z1254,Z1254⟩,⟨Z1877,Z5538,Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z6574,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3641,Z7793,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1413,(R Z4712 u124 124),Z1413,Z1413⟩,⟨(R u8 Z2068 8),(R Z5683 u102 102),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2844,Z6854,Z2844,Z2844⟩⟩,⟨⟨(R u84 Z1034 84),Z3829,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u78 Z1555 78),(R Z5021 u102 102),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2275 107),Z5770,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2972 u26 26),Z7248,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3270,Z7577,(R u1 Z104 1)⟩,⟨Z1176,(R Z4358 u124 124),Z1176,Z1176⟩,⟨Z1746,Z5476,Z1746,Z1746⟩,⟨(R u113 Z2551 113),(R (R Z5861 u124 124) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3498,Z7687,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),Z4584,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 Z1930 109),Z5555,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z6698,Z2750,Z2750⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3684,Z7837,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z4960,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5701 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2860,Z6877,Z2860,Z2860⟩⟩,⟨⟨Z1071,Z3866,Z1071,Z1071⟩,⟨Z1579,Z5037,Z1579,Z1579⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5786 u124 124),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7418,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3305,Z7608,(R u84 Z177 84)⟩,⟨Z1192,Z4413,Z1192,Z1192⟩,⟨(R u43 Z1792 43),(R Z5493 u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2603 113),Z6007,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3538,Z7753,(R u90 Z505 90)⟩,⟨(R u90 Z1353 90),(R Z4628 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2020,(R Z5574 u124 124),Z2020,Z2020⟩,⟨(R Z2786 u102 102),Z6789,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u90 Z927 90),Z3756,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1492,Z4977,Z1492,Z1492⟩,⟨(R u43 Z2211 43),Z5720,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2878,Z7112,Z2878,Z2878⟩⟩,⟨⟨Z1104,Z3934,Z1104,Z1104⟩,⟨(R u79 Z1612 79),(R Z5053 u127 127),(R u79 Z1612 79),(R u79 Z1612 79)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5808 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),Z7454,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41554 ok41554)
