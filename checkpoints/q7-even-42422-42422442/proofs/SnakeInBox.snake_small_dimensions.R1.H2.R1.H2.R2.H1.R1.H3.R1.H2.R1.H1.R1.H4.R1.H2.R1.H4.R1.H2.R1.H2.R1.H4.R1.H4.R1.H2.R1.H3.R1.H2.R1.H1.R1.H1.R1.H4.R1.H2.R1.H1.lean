import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641074869) (lf 882798996190953514) (lf 57349)) (node (lf 972865490711117960) (lf 12080021539) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1098977826827436180) (lf 98967589650476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 1004399485335765034) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 40133852274697) (lf 3285391) (lf 846773498109362214) (lf 40133852274697)) (node (lf 125906229469349) (lf 7084369458605781860368) (lf 125906229469349) (lf 125906229469349)) (node (lf 2089153) (lf 7600959383852160712768) (lf 2089153) (lf 2089153)) (node (lf 2056403) (lf 130856850522222) (lf 2056403) (lf 2056403))) (node (node (lf 918828891648401546) (lf 3309867) (lf 8781713156148537688168) (lf 918828891648401546)) (node (lf 10994736881380184383522) (lf 7822239225953552613400) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485861384) (lf 1071972718918615048) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 846774595607740424) (lf 7852630117) (lf 7852630117))) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (node (lf 16040386703) (lf 15033171996) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 1098994317488193556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 9003056020057410568204) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1204363) (lf 17114783927) (lf 882803394237464626) (lf 1204363)) (node (lf 1279072873654468628) (lf 12885450816) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 66524816023607) (lf 123156845821996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 950357389721616432) (lf 1728711) (lf 1728711))) (node (node (lf 92918464454789) (lf 3211535) (lf 1062952877561839658) (lf 92918464454789)) (node (lf 11342766215) (lf 109960827043856) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 7600977402648716738632) (lf 12953559217) (lf 12953559217)) (node (lf 794719) (lf 1071984269629177960) (lf 794719) (lf 794719))) (node (node (lf 13892722831) (lf 3178809) (lf 13892722831) (lf 13892722831)) (node (lf 26941055082509) (lf 112160387203096) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 122604942196748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 9002947931467330224136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46731190509573) (lf 3309933) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460881) (lf 102265185058846) (lf 12953460881) (lf 12953460881)) (node (lf 44535523123217) (lf 129757338665068) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449960527) (lf 738678309751390228) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 4630814725) (lf 136905574121688) (lf 936856485370658884) (lf 4630814725)) (node (lf 123705863954585) (lf 15033720928) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 9150539922645040398388) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 1099000916437008432) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885787659) (lf 3408153) (lf 8707908134668730171440) (lf 2885787659)) (node (lf 57728185999399) (lf 918817891967795224) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 136353267253326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976446263456) (lf 8781280757807751200776) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 26939175837705) (lf 3293509) (lf 26939175837705) (lf 26939175837705)) (node (lf 130304007577765) (lf 11274616860) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1004396184921784334) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121032777) (lf 801728703997820940) (lf 8121032777) (lf 8121032777))) (node (node (lf 954862087250813060) (lf 3408255) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816485367955) (lf 9150359772062875484200) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573321) (lf 950373881590972452) (lf 123709085573321) (lf 123709085573321)) (node (lf 909417) (lf 8560081965106489327636) (lf 909417) (lf 909417)))) (node (node (node (lf 9597689991) (lf 1040505) (lf 792723698129174564) (lf 9597689991)) (node (lf 417827) (lf 1116971880478375952) (lf 417827) (lf 417827)) (node (lf 106115557187757) (lf 123157516910646) (lf 106115557187757) (lf 106115557187757)) (node (lf 761883) (lf 116012436029496) (lf 761883) (lf 761883))) (node (node (lf 42333143965709) (lf 3178789) (lf 1062963868517138488) (lf 42333143965709)) (node (lf 128104984289447) (lf 9371702677753190219800) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 950350789967396872) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 1044923083607834632) (lf 1925351) (lf 1925351))) (node (node (lf 114909770817679) (lf 3457359) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879669903) (lf 12482723868) (lf 11879669903) (lf 11879669903)) (node (lf 130306960629957) (lf 1004393986301149204) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 7674638245168773726220) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 107213658325020) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325255864341) (lf 7600959370658021179432) (lf 64325255864341) (lf 64325255864341)) (node (lf 679955) (lf 122606687027238) (lf 679955) (lf 679955)) (node (lf 16846332147) (lf 936838893184614436) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 155659) (lf 1117027414004367540) (lf 1071950180540858410) (lf 155659)) (node (lf 3959676955) (lf 878307492667850806) (lf 3959676955) (lf 3959676955)) (node (lf 65424767508531) (lf 102266124582956) (lf 65424767508531) (lf 65424767508531)) (node (lf 729111) (lf 116011094589482) (lf 729111) (lf 729111))) (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 1044926379994841126) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 7084387473004291375120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114292407) (lf 9150503900445091135552) (lf 17114292407) (lf 17114292407)) (node (lf 2056347) (lf 1062965523690389572) (lf 2056347) (lf 2056347))) (node (node (lf 17043571204107) (lf 3244337) (lf 17043571204107) (lf 17043571204107)) (node (lf 12550774955) (lf 102264782405656) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035269) (lf 1004384090159480844) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1044909887320424456) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 92369580261406) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532684431) (lf 116009886548010) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315497005) (lf 765699907113009166) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1597587) (lf 66528440393785) (lf 12617777208) (lf 1597587)) (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 7379517383576880857140) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023647) (lf 116011094638640) (lf 2023647) (lf 2023647))) (node (node (lf 110511187435657) (lf 3408145) (lf 846774598292095024) (lf 110511187435657)) (node (lf 15503646887) (lf 112159850332176) (lf 15503646887) (lf 15503646887)) (node (lf 106115489988768) (lf 116561655005256) (lf 106115489988768) (lf 106115489988768)) (node (lf 1843423) (lf 1099008065611399276) (lf 1843423) (lf 1843423))) (node (node (lf 10671480967) (lf 3440955) (lf 10671480967) (lf 10671480967)) (node (lf 97318390292645) (lf 116558433779736) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214667) (lf 1044957718492545036) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 846754804666581004) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751733905) (lf 8265006123018195828766) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395977) (lf 1004393987374891044) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 103364831641620) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13221568645) (lf 8255266875) (lf 1044949473497514064) (lf 13221568645)) (node (lf 106113677861009) (lf 16644595832) (lf 106113677861009) (lf 106113677861009)) (node (lf 11585104749883086422042) (lf 9372062981116543303732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272277) (lf 950367285460631602) (lf 15101272277) (lf 15101272277))) (node (node (lf 9597722763) (lf 3375389) (lf 103366038847538) (lf 9597722763)) (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 7674485120582419595272) (lf 827459) (lf 827459))) (node (node (lf 10035389073414974177288) (lf 3424585) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915460010125) (lf 864790088797028380) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 122605076414478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1044923083876270092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3691175955) (lf 3539327) (lf 3691175955) (lf 3691175955)) (node (lf 8929043885775664726162) (lf 9150395800859894513704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 1062965521542905892) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449747505) (lf 936830091722686484) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 11208351879) (lf 1040449) (lf 846774597486788644) (lf 11208351879)) (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 105565801365684) (lf 7527136375461634375738) (lf 105565801365684) (lf 105565801365684)) (node (lf 614427) (lf 129757338239032) (lf 614427) (lf 614427))) (node (node (lf 81000834017446539126980612) (lf 3309861) (lf 1044949475376562256) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 7822194189957278826520) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 950356287525617672) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 846766899026231304) (lf 1990891) (lf 1990891))) (node (node (lf 97317584773261) (lf 3424597) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040468647) (lf 954868679756480540) (lf 16040468647) (lf 16040468647)) (node (lf 8707854109071898132676) (lf 1004399483859370004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255266859) (lf 103363488710668) (lf 8255266859) (lf 8255266859))) (node (node (lf 10330573028832560988168) (lf 109964249595932) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103915996995733) (lf 7822338313941447966760) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728659) (lf 1004410480183771174) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 1098968479770247204) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 103365905481776) (lf 1138821)) (node (lf 12550660251) (lf 12483584058) (lf 12550660251) (lf 12550660251)) (node (lf 12282388647) (lf 7822338316140471222316) (lf 12282388647) (lf 12282388647)) (node (lf 581655) (lf 1004417077522071594) (lf 581655) (lf 581655))) (node (node (lf 79791760605869320014209028) (lf 3227913) (lf 1062952877293404198) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 7600923328666862616592) (lf 1368103) (lf 1368103)) (node (lf 1499295) (lf 113262583201856) (lf 1499295) (lf 1499295)) (node (lf 6510321741) (lf 1044951125986181200) (lf 6510321741) (lf 6510321741))) (node (node (lf 9961376916589078724614) (lf 3227955) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8633913990596238000266) (lf 8265006119719660945432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 1004393985764278284) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 1044938476770623496) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 94568603549726) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 14161281080) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307833233612) (lf 846767998940528654) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1409359877) (lf 8121032761) (lf 129753110380600) (lf 1409359877)) (node (lf 1288081172555022350) (lf 13691543628) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 66524279119897) (lf 102266661453876) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023575) (lf 950373882396278832) (lf 2023575) (lf 2023575))) (node (node (lf 7379382255801213173892) (lf 3391763) (lf 1062946276330897456) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 123154966773776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 5239505895649074839560) (lf 1843297) (lf 1843297))) (node (node (lf 7600770206283894702214) (lf 3408193) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915460059301) (lf 139648178307096) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 1098994316951322636) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 846758103201513484) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3309941) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439150206995) (lf 112160789856286) (lf 32439150206995) (lf 32439150206995)) (node (lf 5436448785) (lf 950357388916310052) (lf 5436448785) (lf 5436448785)) (node (lf 17114718439) (lf 1062937482922655764) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074183301) (lf 16846315707) (lf 1099008062188847212) (lf 11074183301)) (node (lf 864779649745617040) (lf 6346364587667236257808) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 16845873339) (lf 9150449851752004452406) (lf 16845873339) (lf 16845873339)) (node (lf 15101272265) (lf 1062965522482430002) (lf 15101272265) (lf 15101272265))) (node (node (lf 10403045515) (lf 3490077) (lf 107764756545592) (lf 10403045515)) (node (lf 31339370061833) (lf 6641584554839210524696) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 116009617580070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 8707529810309797806088) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605734408) (lf 3375437) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 6936768500368374268044) (lf 864791188308672540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1044957718626762766) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899561) (lf 6493992581253686394892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893319) (lf 878307490117713936) (lf 10268893319) (lf 10268893319)) (node (lf 31339638579237) (lf 7822239234749645635624) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 1098994318561935396) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893009) (lf 1098981673104474132) (lf 893009) (lf 893009)))) (node (node (node (lf 7305658333200028598407) (lf 8120967233) (lf 1044925280483213348) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 8264898028930557345808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953542839) (lf 112162668904506) (lf 12953542839) (lf 12953542839)) (node (lf 1810643) (lf 134155384815672) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787531) (lf 3227943) (lf 1071984267280367720) (lf 112709673787531)) (node (lf 8560081976655523119240) (lf 6715425574329711493144) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 116011094310920) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 846767998537875464) (lf 1990819) (lf 1990819))) (node (node (lf 114909770817673) (lf 3359063) (lf 114909770817673) (lf 114909770817673)) (node (lf 1400999) (lf 1144019866924613660) (lf 1400999) (lf 1400999)) (node (lf 8707854107422429315212) (lf 116011094409236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 882808890453426188) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520954929289) (lf 10940039198) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702322573461) (lf 113260972589096) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1044957720237375526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272316468) (lf 882796797167697958) (lf 13724918087124272316468) (lf 13724918087124272316468))))) (node (node (node (node (lf 1138823) (lf 17114800375) (lf 1062946279820984368) (lf 1138823)) (node (lf 15944730714125) (lf 954868685058244672) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772813337) (lf 113261241024556) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827033) (lf 1062972119015325738) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325703) (lf 3195149) (lf 103365501976618) (lf 92919001325703)) (node (lf 10847144904496058220550) (lf 9371810759746200797200) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1144019870952112286) (lf 123158187999296) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 6241755165) (lf 1098994321514725456) (lf 6241755165) (lf 6241755165))) (node (node (lf 9731956875) (lf 3359031) (lf 9731956875) (lf 9731956875)) (node (lf 59926672416811) (lf 9150485864056349065240) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 1004399483322499084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 8560172030501967134728) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944596496389) (lf 3309929) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953460909) (lf 100066161770526) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 122608701145156) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 103363622928398) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483134469) (lf 136905708437736) (lf 127555966599272) (lf 2483134469)) (node (lf 10805829775) (lf 14228414548) (lf 10805829775) (lf 10805829775)) (node (lf 66524279021593) (lf 109963242962996) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 1062972119417978928) (lf 8120901717) (lf 8120901717))) (node (node (lf 7379454317793767399556) (lf 3277077) (lf 1062952877964492848) (lf 7379454317793767399556)) (node (lf 31339370061863) (lf 810731499300290584) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 136353133035596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 846753704886501384) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361898509) (lf 3178821) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304812884139) (lf 810740295393411100) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 1004392886386851854) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 738678309214519308) (lf 16577781927) (lf 16577781927))) (node (node (lf 954846693886673028) (lf 3187075) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031301390908245950482) (lf 123155906297886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223377) (lf 116011094540324) (lf 6510223377) (lf 6510223377)) (node (lf 7449976937) (lf 7674584206371291693076) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1105927) (lf 14093884496544902529118) (lf 8560036937906308562980) (lf 1105927)) (node (lf 1008911880453030032) (lf 810727101253779472) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12550758555) (lf 112162400469046) (lf 12550758555) (lf 12550758555)) (node (lf 14564270233) (lf 14161510456) (lf 14564270233) (lf 14564270233))) (node (node (lf 1155085) (lf 3440927) (lf 130854501072952) (lf 1155085)) (node (lf 97318121824421) (lf 7527028270378879615000) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 950340894362599432) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 792721504474628104) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 3539277) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709974640019669132) (lf 954863182198259740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 116009215361044) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425576) (lf 6494019602851450667020) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12282159239) (lf 10200834072) (lf 12282159239) (lf 12282159239)) (node (lf 64324987412517) (lf 7379562412976084877352) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 950356289538883622) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 860209) (lf 801730904363253796) (lf 860209) (lf 860209)))) (node (node (node (lf 40133852209159) (lf 3195139) (lf 1071960076413943844) (lf 40133852209159)) (node (lf 99517413531813) (lf 6641602564839673528336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581239) (lf 123157785346106) (lf 1581239) (lf 1581239)) (node (lf 1827019) (lf 127558315638888) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835717) (lf 3162411) (lf 1099009163579523182) (lf 112711552835717)) (node (lf 1400875) (lf 9150395792063801491480) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1004417075240370184) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 7674611221371986198536) (lf 7315726437) (lf 7315726437))) (node (node (lf 7674638247921714299016) (lf 3539287) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1958059) (lf 13690830876) (lf 1958059) (lf 1958059)) (node (lf 61028331806735) (lf 1044951121959649300) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1071960074803331084) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969714099905612644488) (lf 13087604776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 134702322458773) (lf 136350717116456) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1071979318001647654) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 792727003643379754) (lf 136905641320661) (lf 136905641320661)))))) (node (node (node (node (node (lf 155653) (lf 134705544077493) (lf 936842191719497770) (lf 155653)) (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (node (lf 1098981675319459988) (lf 7822239236948668891180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002017000365523092) (lf 950357389318963242) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 40134926016521) (lf 3293443) (lf 8560081975002093977638) (lf 40134926016521)) (node (lf 99517413499013) (lf 9150404794865009737744) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341535) (lf 109964048269376) (lf 17114341535) (lf 17114341535)) (node (lf 1728667) (lf 134154580099188) (lf 1728667) (lf 1728667))) (node (node (lf 918828891447050372) (lf 3326251) (lf 9003074085033454960744) (lf 918828891447050372)) (node (lf 10994736873683535806474) (lf 9150404799263056248856) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147973) (lf 1071979315988381704) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 7674647250169005228040) (lf 7315693637) (lf 7315693637))) (node (node (lf 82814444134824463330082835) (lf 3539291) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1958031) (lf 16643981340) (lf 1958031) (lf 1958031)) (node (lf 100949364644899552838074382) (lf 116009483894820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742797) (lf 9003074034455920082956) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 1335435) (lf 16577781943) (lf 936846589766008882) (lf 1335435)) (node (lf 1279072873654468620) (lf 13087801408) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 31339772715033) (lf 136350985551916) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023635) (lf 1004400585250062384) (lf 2023635) (lf 2023635))) (node (node (lf 92919001325701) (lf 3244303) (lf 1071960076816597034) (lf 92919001325701)) (node (lf 15503532199) (lf 9371846788543219826704) (lf 15503532199) (lf 15503532199)) (node (lf 12953559201) (lf 8265060189303468556360) (lf 12953559201) (lf 12953559201)) (node (lf 778319) (lf 1099005866588143720) (lf 778319) (lf 778319))) (node (node (lf 10671480971) (lf 3277113) (lf 10671480971) (lf 10671480971)) (node (lf 59926672416805) (lf 9371864807339775852568) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 116011094343692) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 9371783745845017919518) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223439) (lf 130856850292846) (lf 6510223439) (lf 6510223439)) (node (lf 7449927759) (lf 765699907515662356) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 9463472261) (lf 2056315) (lf 1044942876427747396) (lf 9463472261)) (node (lf 106113677910161) (lf 15033172035) (lf 106113677910161) (lf 106113677910161)) (node (lf 32439015923739) (lf 116560312827956) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 116010422566962) (lf 8120901705) (lf 8120901705))) (node (node (lf 5033271307) (lf 3424537) (lf 8781695110963702595632) (lf 5033271307)) (node (lf 57727112241161) (lf 954846689523630104) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 139651802185806) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 720654014831771656) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3342661) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915728511117) (lf 819749693805658140) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1004399483456716814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032745) (lf 87970325921804) (lf 8121032745) (lf 8121032745))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 133602810945683) (lf 94569274638376) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858284177) (lf 1004417077119418404) (lf 114912858284177) (lf 114912858284177)) (node (lf 7449944113) (lf 846774596413046804) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 10134560903) (lf 8523817057) (lf 846773497975144484) (lf 10134560903)) (node (lf 1351843) (lf 9663905808) (lf 1351843) (lf 1351843)) (node (lf 103916399665325) (lf 136351656640566) (lf 103916399665325) (lf 103916399665325)) (node (lf 680011) (lf 127557509644344) (lf 680011) (lf 680011))) (node (node (lf 42334217707533) (lf 3195173) (lf 1062977062656868408) (lf 42334217707533)) (node (lf 128104447402121) (lf 6641602569237720039448) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 1004393985495842824) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 1062937482117349384) (lf 1990887) (lf 1990887))) (node (node (lf 88520417976457) (lf 3539279) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040468651) (lf 900825483422728220) (lf 16040468651) (lf 16040468651)) (node (lf 121509793800333) (lf 950352989795991572) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330428896601853558792) (lf 107214597963804) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64324987297813) (lf 9150485872852442087464) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 116011094556710) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 1044925284241702948) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 548883) (lf 9150688575524852891828) (lf 1098971778305130538) (lf 548883)) (node (lf 3959644179) (lf 12215148598) (lf 3959644179) (lf 3959644179)) (node (lf 11437512781245968695318) (lf 105564659515436) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 680007) (lf 950367284923760682) (lf 680007) (lf 680007))) (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 882808892198256678) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 102264245534736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1532063) (lf 112163071557696) (lf 1532063) (lf 1532063)) (node (lf 9224371956932425629850) (lf 1062972120760156228) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 17043571204103) (lf 3309873) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611234443) (lf 7379562404179991855128) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 116009215295500) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1062924286098341896) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 3288702993) (lf 9371702681051725103134) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 122606956314666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429720636300764741676) (lf 792721504877281294) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 7158066364012550996100) (lf 8121131113) (lf 107762877497400) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 1144024269602144328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542169) (lf 7527091336166825705524) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826967) (lf 122608164405296) (lf 1826967) (lf 1826967))) (node (node (lf 110512261177481) (lf 3440913) (lf 103365904629808) (lf 110512261177481)) (node (lf 15503515783) (lf 9371864802941729341456) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 123158724870216) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023))) (node (node (lf 113810124955783) (lf 3506491) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915728511147) (lf 123155503644696) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291179273090748661770) (lf 1062965519932293132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 7674485122781442850828) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 3178869) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446778294416) (lf 9150449838557864919070) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448841) (lf 950352990869733412) (lf 5436448841) (lf 5436448841)) (node (lf 17114718443) (lf 882793497827508244) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 10000375941) (lf 17114816755) (lf 1098992669026058320) (lf 10000375941)) (node (lf 123705863905425) (lf 17046986878) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685107379) (lf 139650057355316) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 1004410480989077554) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403029131) (lf 3391773) (lf 936846584397103154) (lf 10403029131)) (node (lf 31338833158153) (lf 7379409281792660979736) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 136354475212896) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 7231790284410349322248) (lf 876647) (lf 876647))) (node (node (lf 82209907429028706310520840) (lf 3457353) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 130304812884133) (lf 1116991671687872540) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 116011094360078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 1062937482385784844) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3691241495) (lf 1597475) (lf 3691241495) (lf 3691241495)) (node (lf 8929061900174174208146) (lf 98967321215016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 1062972118612672548) (lf 123709085556881) (lf 123709085556881)) (node (lf 893033) (lf 1098959680723943444) (lf 893033) (lf 893033)))) (node (node (node (lf 13355835527) (lf 8523620417) (lf 7674647265562168016932) (lf 13355835527)) (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 105565801365676) (lf 9150449853951027707962) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007643) (lf 130856044576824) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017453136196747268) (lf 3326245) (lf 1062963873886077008) (lf 81000834017453136196747268)) (node (lf 128104984289417) (lf 8264916047727113371672) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 1004399483054063624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315))) (node (node (lf 114909770817677) (lf 3473749) (lf 114909770817677) (lf 114909770817677)) (node (lf 1450127) (lf 1008911876090232860) (lf 1450127) (lf 1450127)) (node (lf 8117504253868195217548) (lf 950357387842568212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 1044912086343680012) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573028832560971784) (lf 1335324) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702859460787) (lf 9150503887250951602216) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 950373881725190182) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 765703206855852070) (lf 66528306045013) (lf 66528306045013))))) (node (node (node (node (lf 1204357) (lf 8121147447) (lf 882802294725836848) (lf 1204357)) (node (lf 12550627475) (lf 13087752250) (lf 12550627475) (lf 12550627475)) (node (lf 1107986125593821334) (lf 9150503889449974857772) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974871) (lf 1044951123436044330) (lf 974871) (lf 974871))) (node (node (lf 84122371432583) (lf 3293449) (lf 1071960076548161574) (lf 84122371432583)) (node (lf 56628540137479) (lf 8265006115321614434320) (lf 56628540137479) (lf 56628540137479)) (node (lf 2089143) (lf 8265096213702441074752) (lf 2089143) (lf 2089143)) (node (lf 6510321693) (lf 1062965524495695952) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961593089371192508422) (lf 3277107) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1417261) (lf 9150449835259330035736) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 950352989259120652) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1062952875280138248) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 4362477585) (lf 8264952079822667284510) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092016033906830) (lf 14161510560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307833233580) (lf 846773496498749454) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 2483101701) (lf 136905775554793) (lf 134151156957240) (lf 2483101701)) (node (lf 88521357615255) (lf 13691805772) (lf 88521357615255) (lf 88521357615255)) (node (lf 35737953443865) (lf 9150449850652492824628) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 1004417077924724784) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379454313395251101828) (lf 3424531) (lf 882808892869345328) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 9371954874934276915216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 113263388508236) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 5460866824533992112136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 864777994168942620) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 1099000914021089292) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 7231790286609372577804) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3342709) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439284424723) (lf 9371864810638310735902) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510223433) (lf 1004400584444756004) (lf 6510223433) (lf 6510223433)) (node (lf 16040911055) (lf 1071944682177413140) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221666949) (lf 16846250171) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 1008894837821472912) (lf 7526956208386795044880) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399648939) (lf 105565330604086) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711950553) (lf 1062972119552196658) (lf 16711950553) (lf 16711950553))) (node (node (lf 11476885643) (lf 3522845) (lf 114361826410552) (lf 11476885643)) (node (lf 57728186064937) (lf 6715371531134182948888) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 116009886015530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 8781316786604770230280) (lf 942147) (lf 942147))) (node (node (lf 79724190736521) (lf 3391821) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488486564) (lf 900819985864507420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1062972117136277518) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 846766899294666764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282175639) (lf 10939924496) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579221) (lf 9150404808059149271080) (lf 31339638579221) (lf 31339638579221)) (node (lf 941365585509941392) (lf 1099000915631702052) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 892977) (lf 747687708834709540) (lf 892977) (lf 892977)))) (node (node (node (lf 1122313) (lf 794689) (lf 936852087592583204) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 9150341744470226436112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581243) (lf 9371864826031473524794) (lf 1581243) (lf 1581243)) (node (lf 1810635) (lf 116011631607876) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835723) (lf 3260711) (lf 1099005865044639848) (lf 112711552835723)) (node (lf 1044928033423917192) (lf 7084360455804573614104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 122608164077576) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 7674593206973476683784) (lf 1597603) (lf 1597603))) (node (node (lf 114910844559497) (lf 3408215) (lf 114910844559497) (lf 114910844559497)) (node (lf 11476983951) (lf 954873077803057180) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898083468) (lf 950367283447365652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 936852085981970444) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520954912905) (lf 13087522846) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 9150539916047970631720) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 1062965521677123622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434528969722038816768052) (lf 936839992696242214) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 1204359) (lf 16712130791) (lf 1098975076840013872) (lf 1204359)) (node (lf 51129237020685) (lf 954870336271843392) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279136309) (lf 8265096202707324796972) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777863) (lf 1071972721200316458) (lf 1777863) (lf 1777863))) (node (node (lf 110511187370119) (lf 3244301) (lf 882808892466692138) (lf 110511187370119)) (node (lf 88859811120682653817520134) (lf 7527172381168909221904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1062977069569114216) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731956871) (lf 3408183) (lf 9731956871) (lf 9731956871)) (node (lf 24741897609229) (lf 109961363914776) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 950357387305697292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3342697) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 7822257243650597011486) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 116012436684880) (lf 5436465229) (lf 5436465229)) (node (lf 130307430383788) (lf 936852086116188174) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 4630618117) (lf 136905708437720) (lf 129754989854828) (lf 4630618117)) (node (lf 8191075032088930599054) (lf 14228676692) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94298575369917379513745432) (lf 9150503893848021368884) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 1071972721602969648) (lf 5973385241) (lf 5973385241))) (node (node (lf 1138699) (lf 3293461) (lf 1071960077219250224) (lf 1138699)) (node (lf 26940786663433) (lf 819738698689249304) (lf 26940786663433) (lf 26940786663433)) (node (lf 55530505183301) (lf 139651667968076) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 7674476113383164837896) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175854089) (lf 3195205) (lf 26939175854089) (lf 26939175854089)) (node (lf 130303739125901) (lf 819747494782369820) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 950350790370050062) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 747685508469276684) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087250813074) (lf 3219847) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 92487031319405306755432466) (lf 136350046027806) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 122608164306980) (lf 114912858317001) (lf 114912858317001)) (node (lf 909421) (lf 846767999343181844) (lf 909421) (lf 909421)))) (node (node (node (lf 1006706695) (lf 17114816759) (lf 6494019616045590200356) (lf 1006706695)) (node (lf 303139) (lf 837748699420655632) (lf 303139) (lf 303139)) (node (lf 16845856939) (lf 9371864823832450269238) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 14966816824) (lf 16711884953) (lf 16711884953))) (node (node (lf 42333143932939) (lf 3473695) (lf 134153036005432) (lf 42333143932939)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 116009215262728) (lf 6912811079) (lf 6912811079)) (node (lf 1990885) (lf 103364831543304) (lf 1990885) (lf 1990885))) (node (node (lf 88520417992841) (lf 3359055) (lf 88520417992841) (lf 88520417992841)) (node (lf 8707709976289488437388) (lf 1116992771199516700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 950349691261059092) (lf 130306960662733) (lf 130306960662733)) (node (lf 1049465172316979368) (lf 846770197829599244) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 10939990040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987412501) (lf 8265006128515753967656) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 1004399485067329574) (lf 1728595) (lf 1728595)) (node (lf 7047094321) (lf 90170691354660) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 1098981674178215972) (lf 40134925950983)) (node (lf 95119098552453) (lf 94567664025616) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953510047) (lf 136351925076026) (lf 12953510047) (lf 12953510047)) (node (lf 2056415) (lf 129756533588076) (lf 2056415) (lf 2056415))) (node (node (lf 774698310208405636) (lf 3195179) (lf 8560226106682844512324) (lf 774698310208405636)) (node (lf 32438613270539) (lf 98966247473176) (lf 32438613270539) (lf 32438613270539)) (node (lf 99135754527527676485877828) (lf 1044957718224109576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 792708304966385672) (lf 7852597349) (lf 7852597349))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16040419471) (lf 13825064988) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 1062965520469164052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 1098981672567603212) (lf 16846250155) (lf 16846250155))) (node (node (lf 972865490711134356) (lf 11544059948) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 846776247694688404) (lf 9372062974519473537064) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002018649834406084) (lf 1098994318696153126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320629) (lf 801734202898137130) (lf 136905641320629) (lf 136905641320629)))))) (node (node (node (node (node (lf 90119) (lf 1117027414004498644) (lf 1044928582776586282) (lf 90119)) (node (lf 2080612379) (lf 12080144436) (lf 2080612379) (lf 2080612379)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 116009885696042) (lf 729159) (lf 729159))) (node (node (lf 40134926082057) (lf 3318163) (lf 846774597621006374) (lf 40134926082057)) (node (lf 125906229502117) (lf 100065222246416) (lf 125906229502117) (lf 125906229502117)) (node (lf 1532087) (lf 9371846814931498893376) (lf 1532087) (lf 1532087)) (node (lf 2056395) (lf 950373883738456132) (lf 2056395) (lf 2056395))) (node (node (lf 918828891648401540) (lf 3178801) (lf 9003083092232709718120) (lf 918828891648401540)) (node (lf 90068884532266470469812234) (lf 100065759117336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035271) (lf 1098994316682887176) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 103363220275208) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 1071953479747289230) (lf 17046683676) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967751) (lf 122606553661476) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 846758103335731214) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1597579) (lf 9372063017957968363702) (lf 1044932980823097394) (lf 1597579)) (node (lf 10478164980977407000588) (lf 954873085252239432) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136297) (lf 139649520484396) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728663) (lf 116010288349232) (lf 1728663) (lf 1728663))) (node (node (lf 110511187370117) (lf 3293455) (lf 1098981674580869162) (lf 110511187370117)) (node (lf 100616656707719) (lf 7600977371862391160848) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953460897) (lf 112163608428616) (lf 12953460897) (lf 12953460897)) (node (lf 1040479) (lf 1071986467847127148) (lf 1040479) (lf 1040479))) (node (node (lf 113810124955787) (lf 3359035) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926672416781) (lf 113259898847256) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1004410478438940684) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 720654015100207116) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390276241) (lf 7379562407478526738462) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412305) (lf 134154579869812) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 792721505279934484) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 10000343173) (lf 8523833403) (lf 1062957274937262148) (lf 10000343173)) (node (lf 123705863954577) (lf 15033983072) (lf 123705863954577) (lf 123705863954577)) (node (lf 1414197357163462682) (lf 123157382692916) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 5973286937) (lf 122607492333618) (lf 5973286937) (lf 5973286937))) (node (node (lf 2885804043) (lf 3473689) (lf 9003056039848619868208) (lf 2885804043)) (node (lf 31339370061861) (lf 10200776728) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907840344261) (lf 123159530176596) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 6493893499862860808200) (lf 876645) (lf 876645))) (node (node (lf 44533509398541) (lf 3375433) (lf 44533509398541) (lf 44533509398541)) (node (lf 130304812916909) (lf 11543085084) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 950357387439915022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 103364831576076) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080579607) (lf 3473791) (lf 2080579607) (lf 2080579607)) (node (lf 6863008549520194945170) (lf 7379508369780556333096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573265) (lf 1044951123033391140) (lf 123709085573265) (lf 123709085573265)) (node (lf 909393) (lf 7674647256766074994708) (lf 909393) (lf 909393)))) (node (node (node (lf 11208302727) (lf 8523817025) (lf 8560081973902582349860) (lf 11208302727)) (node (lf 1368227) (lf 9150296708473952649232) (lf 1368227) (lf 1368227)) (node (lf 106115557138605) (lf 9372062982216054931510) (lf 106115557138605) (lf 106115557138605)) (node (lf 679963) (lf 127558314950712) (lf 679963) (lf 679963))) (node (node (lf 42334217805837) (lf 3227941) (lf 1062957276816310340) (lf 42334217805837)) (node (lf 97318121808009) (lf 6715389545532692463640) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 950352988990685192) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547))) (node (node (lf 97316510998665) (lf 3375445) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450151) (lf 918839882200645660) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 1004396185324437524) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 8781442889593360089100) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573011789929414664) (lf 105564055535644) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11363716797751741530132) (lf 109962437656616) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728707) (lf 122608164323366) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1062939682751217700) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103514964915290292) (lf 801737501433020464) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 13087719478) (lf 10671579283) (lf 10671579283)) (node (lf 11437512781245968597014) (lf 7822320301741961707564) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 679959) (lf 1004410480452206634) (lf 679959) (lf 679959))) (node (node (lf 79791760605869319544422404) (lf 3178761) (lf 936852087726800934) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 7379562399781945344016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2089147) (lf 7822347334334842257472) (lf 2089147) (lf 2089147)) (node (lf 1810525) (lf 1071972722945146948) (lf 1810525) (lf 1810525))) (node (node (lf 43432789811215) (lf 3162419) (lf 43432789811215) (lf 43432789811215)) (node (lf 15772000427) (lf 7527136356769936703512) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1004392886252634124) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1071931485487300616) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 35737416572945) (lf 8264916051025648255006) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191291231262545068174) (lf 122607358967856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 103364831592462) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1089541) (lf 8121131065) (lf 114359947362360) (lf 1089541)) (node (lf 1288081172555055126) (lf 954875282128011340) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 66524816023605) (lf 9150404814656219037748) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023623) (lf 950367285326413872) (lf 2023623) (lf 2023623))) (node (node (lf 110512261243017) (lf 3457297) (lf 936845484885475376) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 113259361976336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 136352864600136) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1099009165123027054) (lf 2089183) (lf 2089183))) (node (node (lf 13892706439) (lf 3350935) (lf 13892706439) (lf 13892706439)) (node (lf 97318390292621) (lf 136349643374616) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 1071972719187050508) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 720657313635139596) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283283) (lf 3228021) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 105563719991326) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 1004396186398179364) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 936836693356052500) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 11074117765) (lf 17114816747) (lf 1062977066146562152) (lf 11074117765)) (node (lf 123708011454617) (lf 17047249022) (lf 123708011454617) (lf 123708011454617)) (node (lf 12685107371) (lf 102266795671606) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 950373882530496562) (lf 16711885013) (lf 16711885013))) (node (node (lf 11476770955) (lf 3440925) (lf 1071960077353467954) (lf 11476770955)) (node (lf 57728185999397) (lf 9150296712871999160344) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 139653010145376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 7674512142180183867400) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605750796) (lf 3539273) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 130303739076749) (lf 12080021532) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 122608164126734) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608430249) (lf 1098966279404814348) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893331) (lf 107212047613968) (lf 10268893331) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 7084369471799921393704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 1071972720797663268) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315726417) (lf 1062952876085444628) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 11208417415) (lf 991329) (lf 103365099323428) (lf 11208417415)) (node (lf 29140078370853) (lf 7527028265980833103888) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916332548268) (lf 105565599039546) (lf 103916332548268) (lf 103916332548268)) (node (lf 104576584825608356753915930) (lf 130856849883192) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136398098436) (lf 3162407) (lf 1071971073140834384) (lf 81000834017453136398098436)) (node (lf 792726454291169416) (lf 9150359763266782461976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 950357387037261832) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559501) (lf 3490133) (lf 114910844559501) (lf 114910844559501)) (node (lf 1958065) (lf 1116998268757737500) (lf 1958065) (lf 1958065)) (node (lf 8707800064226900869260) (lf 116008409301012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 1062926485121597452) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954929301) (lf 1597468) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 112161460944936) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 1004417077253636134) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 792724804620124198) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 936845490254381104) (lf 1335429)) (node (lf 12550627467) (lf 900827140743299136) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558581) (lf 112161729380396) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038938879508502) (lf 1044957720505810986) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 92918464454791) (lf 3326217) (lf 846773498377797674) (lf 92918464454791)) (node (lf 10846928731713944436742) (lf 9150449830861283524624) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114259615) (lf 116561118134336) (lf 17114259615) (lf 17114259615)) (node (lf 6241820749) (lf 1071972723750453328) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961593097067773902854) (lf 3326259) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941055131685) (lf 105563317338136) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 1004396184787566604) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1071960074534895624) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496403) (lf 3178857) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132547092496) (lf 98966650126366) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1712209) (lf 14966816928) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 7674638246268285353998) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630585349) (lf 136905641238745) (lf 107764757299268) (lf 4630585349)) (node (lf 10805829787) (lf 13825761358) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023593) (lf 105565196386356) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 1044957720908464176) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379454317793297612932) (lf 3178773) (lf 936852088397889584) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 136349106503696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 720652915320127496) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9346855575561) (lf 3506497) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125925) (lf 900806791724777500) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 122606285078542) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 8559955859918876213260) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283269) (lf 3252619) (lf 117110136283269) (lf 117110136283269)) (node (lf 92484965266054652776169490) (lf 113260301500446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750363153) (lf 116009483042852) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718415) (lf 1098966279941685268) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 13221798021) (lf 1144052310303654074) (lf 747687701855387684) (lf 13221798021)) (node (lf 1008911880453079192) (lf 9150269686876188377104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399583387) (lf 109963377180726) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272217) (lf 1071972721737187378) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624500363) (lf 3359007) (lf 127555966140472) (lf 13624500363)) (node (lf 57727649128457) (lf 7084306412609045069848) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 1004379691844468744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 738678308946083848) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 88520417992845) (lf 3440973) (lf 88520417992845) (lf 88520417992845)) (node (lf 8707655931444491223180) (lf 918834384642424860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 1071972719321268238) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835670185) (lf 8707601870102859120652) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282159251) (lf 13087408144) (lf 12282159251) (lf 12282159251)) (node (lf 64325255864371) (lf 100066832859176) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322190992) (lf 950352991003951142) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315529777) (lf 765702107344224292) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 40133315338247) (lf 3162371) (lf 1044938478649671716) (lf 40133315338247)) (node (lf 88255274414891845003001860) (lf 92368640737296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953542815) (lf 113262180548666) (lf 12953542815) (lf 12953542815)) (node (lf 2056413) (lf 116012436914256) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 3309863) (lf 1071986466303623276) (lf 95117487743109)) (node (lf 1044931881915957384) (lf 7379508360984463310872) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933166948361) (lf 950367282642059272) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844690577) (lf 3424599) (lf 114910844690577) (lf 114910844690577)) (node (lf 16040419495) (lf 13422362652) (lf 16040419495) (lf 16040419495)) (node (lf 1695823) (lf 1004410478975811604) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1044938477039058956) (lf 16846282987) (lf 16846282987))) (node (node (lf 119307817394313) (lf 878307491728326696) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702859460773) (lf 116559507521576) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 1062972118746890278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 1044926383753330726) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1335431) (lf 16712130743) (lf 97867272749106) (lf 1335431)) (node (lf 1279038238836817932) (lf 12885426211) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953558569) (lf 9150539918246993887276) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 1071979318270083114) (lf 2023641) (lf 2023641))) (node (node (lf 110512261111943) (lf 3293453) (lf 936852087995236394) (lf 110512261111943)) (node (lf 10847144912192639614982) (lf 7600959357463881646096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543153) (lf 9372062987713613070400) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 1062977070374420584) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671497359) (lf 3424567) (lf 10671497359) (lf 10671497359)) (node (lf 59926403964965) (lf 9371846792941266337816) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 1004400582834143244) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3178861) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460905) (lf 8264979101420431556638) (lf 12953460905) (lf 12953460905)) (node (lf 44535523155985) (lf 122609506451536) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1044938477173276686) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483200005) (lf 1121531563521933528) (lf 130854501482606) (lf 2483200005)) (node (lf 88521357598865) (lf 1144030866671910996) (lf 88521357598865) (lf 88521357598865)) (node (lf 94300641405253634983526424) (lf 112162266251316) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510288969) (lf 1071979318672736304) (lf 6510288969) (lf 6510288969))) (node (node (lf 1006739467) (lf 3326229) (lf 1098981674983522352) (lf 1006739467)) (node (lf 57727649128487) (lf 864774695634042904) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 116562057658446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 8559919828922833928200) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 44531361898505) (lf 3227973) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915728511141) (lf 864783491727163420) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1004393985898496014) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 765699906978791436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816619602099) (lf 139648580960286) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573325) (lf 950367284521107492) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449976913) (lf 846770198366470164) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 2617319431) (lf 17114816751) (lf 846770199440212004) (lf 2617319431)) (node (lf 319523) (lf 864770297587531792) (lf 319523) (lf 319523)) (node (lf 9224218816401005428890) (lf 113261912113206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 116011630624824) (lf 761931) (lf 761931))) (node (node (lf 15944059559941) (lf 3490079) (lf 1062957271447273528) (lf 15944059559941)) (node (lf 128104447402149) (lf 9150341748868272947224) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528711) (lf 950349690455752712) (lf 4899528711) (lf 4899528711)) (node (lf 1876163) (lf 882793497022201864) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015049) (lf 3408207) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879669927) (lf 12214255644) (lf 11879669927) (lf 11879669927)) (node (lf 121510062301325) (lf 1004392886789505044) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020816129196200) (lf 8707628891700623392780) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1253401) (lf 10201096216) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 9150449844055423057960) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 950357389050527782) (lf 696403) (lf 696403)) (node (lf 663601) (lf 103365100175396) (lf 663601) (lf 663601)))) (node (node (node (lf 40133852209157) (lf 3227907) (lf 846770199574429734) (lf 40133852209157)) (node (lf 125905692598437) (lf 98965710602256) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341559) (lf 139650460008506) (lf 17114341559) (lf 17114341559)) (node (lf 1826971) (lf 129757338894444) (lf 1826971) (lf 1826971))) (node (node (lf 918813498284261508) (lf 3244331) (lf 8707800059272789360708) (lf 918813498284261508)) (node (lf 58827831861259) (lf 9371756720948718764056) (lf 58827831861259) (lf 58827831861259)) (node (lf 99135164195684672269221896) (lf 1062965519663857672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 846773496096096264) (lf 7047258181) (lf 7047258181))) (node (node (lf 7674638256168252833928) (lf 3391835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1368207) (lf 1117009263874179100) (lf 1368207) (lf 1368207)) (node (lf 100948774286038799349235726) (lf 1062972117538930708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 8707745985290935238668) (lf 15772246187) (lf 15772246187))) (node (node (lf 972861642219094152) (lf 13087637548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098981675319574692) (lf 139649252048936) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8117540287063797563540) (lf 1099000915765919782) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 93469226237994) (lf 136905641205973) (lf 136905641205973)))))) (node (node (node (node (node (lf 155655) (lf 1117027414004498612) (lf 1062942981286101034) (lf 155655)) (node (lf 3959660571) (lf 13087703092) (lf 3959660571) (lf 3959660571)) (node (lf 31339772796967) (lf 100067101294636) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 122606955462698) (lf 974937) (lf 974937))) (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 103365233541158) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 9371765723749927010320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12550856863) (lf 7822338327135587500096) (lf 12550856863) (lf 12550856863)) (node (lf 1663131) (lf 1044951125180874820) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3211569) (lf 9003083094431732973676) (lf 1171471)) (node (lf 10994736881380117200906) (lf 9371765728147973521432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147913) (lf 1004380791624548364) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 936823494652919816) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 7379454321087469649950) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 122606687879206) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693613) (lf 738678309348737038) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1335443) (lf 2039929) (lf 1062947379332612146) (lf 1335443)) (node (lf 1279072873654419468) (lf 13423108168) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 66524279136281) (lf 7084369478396991160372) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827015) (lf 122607358115888) (lf 1827015) (lf 1827015))) (node (node (lf 92919001391241) (lf 3375377) (lf 8707800044979138199594) (lf 92919001391241)) (node (lf 12282290311) (lf 9150503874056812068880) (lf 12282290311) (lf 12282290311)) (node (lf 106115557105825) (lf 113263120072776) (lf 106115557105825) (lf 106115557105825)) (node (lf 778271) (lf 1071986468652433516) (lf 778271) (lf 778271))) (node (node (lf 13892706443) (lf 3391803) (lf 13892706443) (lf 13892706443)) (node (lf 59926403915789) (lf 9150539907251877609496) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 1044951121422778380) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 6493893502061884063756) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840616371454885892) (lf 3342703) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766673) (lf 7600923336363444011038) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465169) (lf 950350791846445092) (lf 5436465169) (lf 5436465169)) (node (lf 13503584176538450182222) (lf 87970862792724) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 11074084997) (lf 8255332411) (lf 1098986071956291652) (lf 11074084997)) (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414197357163397146) (lf 136351522422836) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8120901657) (lf 116011094655026) (lf 8120901657) (lf 8120901657))) (node (node (lf 5033517067) (lf 3522841) (lf 8781713125362212110384) (lf 5033517067)) (node (lf 26940786647049) (lf 6198817661073102192664) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 136353669906516) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 846754804398145544) (lf 942181) (lf 942181))) (node (node (lf 44533509398537) (lf 3408201) (lf 44533509398537) (lf 44533509398537)) (node (lf 130304007577741) (lf 819754091852234780) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 116008006647822) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751456828358694338600) (lf 882793497290637324) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3691192343) (lf 3506559) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273753084066) (lf 7822230227550390878248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085556937) (lf 1044957720103157796) (lf 123709085556937) (lf 123709085556937)) (node (lf 909361) (lf 103364025581588) (lf 909361) (lf 909361)))) (node (node (node (lf 13355786375) (lf 1040481) (lf 8707655926492527198244) (lf 13355786375)) (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 864795044787683500) (lf 139650191573046) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1007691) (lf 129756532932664) (lf 1007691) (lf 1007691))) (node (node (lf 80999653353768227677749252) (lf 3260709) (lf 1071964476071067716) (lf 80999653353768227677749252)) (node (lf 128104984289445) (lf 7527046284777389129752) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 1004396184519131144) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 738665109437841416) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 3391829) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879637135) (lf 927847081589604380) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629901) (lf 950356288330924052) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 846774595876175884) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988180) (lf 107215269134364) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103915996995749) (lf 9371846801737359360040) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990867) (lf 950367284655325222) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1071946882005975076) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1106053) (lf 1117027413064843444) (lf 96767761121328) (lf 1106053)) (node (lf 10671579275) (lf 1144021519950659638) (lf 10671579275) (lf 10671579275)) (node (lf 11437512780695877238806) (lf 109962706092076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974919) (lf 950373881993625642) (lf 974919) (lf 974919))) (node (node (lf 79791760605869320014209030) (lf 3211529) (lf 1044938478783889446) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114292383) (lf 8265069192104676802624) (lf 17114292383) (lf 17114292383)) (node (lf 6510321749) (lf 1044949469739245648) (lf 6510321749) (lf 6510321749))) (node (node (lf 43432789794823) (lf 3195187) (lf 43432789794823) (lf 43432789794823)) (node (lf 15771984011) (lf 7600923333064909127704) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 950350790235832332) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 936852085713534984) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013756563) (lf 3228003) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 9150359766565317345310) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297806) (lf 116010423418930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 846766899428884494) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 872488965) (lf 66528306077753) (lf 127554087092280) (lf 872488965)) (node (lf 1288081172555055118) (lf 954875284275494988) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (node (lf 1630359) (lf 1004410480854859824) (lf 1630359) (lf 1630359))) (node (node (lf 6198790635083801870468) (lf 3522833) (lf 1044931877552980016) (lf 6198790635083801870468)) (node (lf 1384489) (lf 116557896908816) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 9372062992111659581512) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 1099009165928333422) (lf 1826975) (lf 1826975))) (node (node (lf 13892837519) (lf 3375425) (lf 13892837519) (lf 13892837519)) (node (lf 130304007577771) (lf 9372062965723380514840) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 1071979316256817164) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 6124985642184786214924) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3277173) (lf 99516071190661) (lf 99516071190661)) (node (lf 32439284441139) (lf 109961766567966) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223437) (lf 1004399484933111844) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 1044923084413141012) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 13221601413) (lf 17114816699) (lf 1099005863165591656) (lf 13221601413)) (node (lf 123708011454609) (lf 684626310076760080) (lf 123708011454609) (lf 123708011454609)) (node (lf 12685107355) (lf 7527136373262611120182) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 1044951123972915250) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624254603) (lf 3473693) (lf 1098981675117740082) (lf 13624254603)) (node (lf 57727112224777) (lf 86871619387416) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 139654620758136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 8559955857719852957704) (lf 843843) (lf 843843))) (node (node (lf 10035389090457605750792) (lf 3342667) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130304812884109) (lf 1144013269854748700) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 1004417075643023374) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 6272631652368769122316) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671562903) (lf 864780748316999696) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 7527091329569755938856) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 1071979317867429924) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7315726385) (lf 1071960075340202004) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13356032135) (lf 991297) (lf 936838887815708708) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 7600815242275805528080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565801316524) (lf 109963645616186) (lf 105565801316524) (lf 105565801316524)) (node (lf 1827037) (lf 134154579509304) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743115) (lf 3211559) (lf 1062977068025610344) (lf 95117487743115)) (node (lf 1044931881915957412) (lf 94568200896536) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 40136939708425) (lf 116007603994632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 747672308692598792) (lf 1990851) (lf 1990851))) (node (node (lf 97317584773257) (lf 3539285) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040468623) (lf 12885426204) (lf 16040468623) (lf 16040468623)) (node (lf 8707854109071898132620) (lf 122605479067668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 1098955282677432332) (lf 16846266603) (lf 16846266603))) (node (node (lf 84122774184073) (lf 139651063988252) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322573477) (lf 8265069178910537269288) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1044951123167608870) (lf 64327135043605) (lf 64327135043605)) (node (lf 64328208916533) (lf 103365234393126) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1597573) (lf 16712130803) (lf 1044931881311469616) (lf 1597573)) (node (lf 837756402512576650) (lf 918841539252813888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772813353) (lf 9371864818334892130348) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777875) (lf 1062965521945559082) (lf 1777875) (lf 1777875))) (node (node (lf 110510650499207) (lf 3178765) (lf 8707655929791062081578) (lf 110510650499207)) (node (lf 10847144912192706764834) (lf 105562780467216) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 2089119) (lf 9150593972437638709312) (lf 2089119) (lf 2089119)) (node (lf 6241820701) (lf 1071979320820219984) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365067) (lf 3506485) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055131661) (lf 9371810764144247308312) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 950356287794053132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509587) (lf 3211625) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686313) (lf 8264961087021922041886) (lf 11879686313) (lf 11879686313)) (node (lf 44535523156041) (lf 116011631378500) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307833036972) (lf 846774596010393614) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 1409392645) (lf 1121531563521933528) (lf 114361827065936) (lf 1409392645)) (node (lf 10805829783) (lf 13826023502) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023577) (lf 9150485879449511854132) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 1062965522348212272) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454317793767399558) (lf 3227925) (lf 1044938479454978096) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 139647641436176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 6493884492663606050824) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 26939175854093) (lf 3547567) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915460059277) (lf 10603446300) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634004080183119200394) (lf 950349690858405902) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015))) (node (node (lf 810731505810817156) (lf 3449251) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 92487031319406406334308386) (lf 116558836432926) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436416017) (lf 122606552809508) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983758) (lf 846766899831537684) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 7231862348606289805445) (lf 2089087) (lf 846768000416923684) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 83572547584016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 138001394393259) (lf 9371846809433940754486) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885001) (lf 1098994319501459506) (lf 16711885001) (lf 16711885001))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 129754989428792) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 7379454317788934766616) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 1004380791356112904) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 765699906710355976) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015053) (lf 3457357) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709976289488486540) (lf 927841584031383580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1071979316391034894) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129425608) (lf 846767998806310924) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12282224791) (lf 878307490654584856) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 102265856147496) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322158224) (lf 1004396186532397094) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 860241) (lf 792723705108496420) (lf 860241) (lf 860241)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 1062952877159186468) (lf 22541666164743)) (node (lf 88255274414894044026257412) (lf 9371702673355143708688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341563) (lf 116560715481146) (lf 17114341563) (lf 17114341563)) (node (lf 1810587) (lf 127557510332520) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 3326247) (lf 1099008064067895404) (lf 112711552868493)) (node (lf 1044931881915941000) (lf 7822230218754297856024) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 950373879711924232) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 846770197561163784) (lf 1876069) (lf 1876069))) (node (node (lf 6493974569610265067656) (lf 3473751) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1400975) (lf 1117004865827602460) (lf 1400975) (lf 1400975)) (node (lf 44535523139599) (lf 950373880517230612) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 1062952875548573708) (lf 16040943819) (lf 16040943819))) (node (node (lf 720660063086346376) (lf 11275624488) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134702859460757) (lf 123156577386536) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 1071972720931880998) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087123332661300) (lf 1062940782262845478) (lf 13724918087123332661300) (lf 13724918087123332661300))))) (node (node (node (node (lf 1597575) (lf 17114783975) (lf 103366039699506) (lf 1597575)) (node (lf 10478164980977407000588) (lf 12886237248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 1098994318964588586) (lf 1777815) (lf 1777815))) (node (node (lf 84122371432581) (lf 3326221) (lf 1044938479052324906) (lf 84122371432581)) (node (lf 12282306727) (lf 9150485859658302554128) (lf 12282306727) (lf 12282306727)) (node (lf 175926222979120) (lf 139650862661696) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 1071984268823871592) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124972175) (lf 3506487) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926403964941) (lf 7822338305145354944536) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 116007872430092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 8781587002582412951560) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3244397) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879653521) (lf 9150422816960100646942) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 127557510103144) (lf 5436465225) (lf 5436465225)) (node (lf 8523735147) (lf 1062952875682791438) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 4630683653) (lf 136905708339416) (lf 134153036365940) (lf 4630683653)) (node (lf 106113677910169) (lf 15033172003) (lf 106113677910169) (lf 106113677910169)) (node (lf 94300641436780481642561560) (lf 113261777895476) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120967257) (lf 1098994319367241776) (lf 8120967257) (lf 8120967257))) (node (node (lf 1812045835) (lf 3375385) (lf 8560172052492199690288) (lf 1812045835)) (node (lf 31338833174537) (lf 900803493189877784) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 123159127523406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 8707493781512778776584) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44533509398543) (lf 3260741) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318390243469) (lf 1116985074618007580) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 950352989393338382) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 792721504743063564) (lf 1908841) (lf 1908841))) (node (node (lf 954862087049461892) (lf 3383707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617462112403) (lf 7822194198753371848744) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858316945) (lf 1004410480049553444) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449976881) (lf 846773496901402644) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 2617368583) (lf 1148555360443678942) (lf 8707628904894762926116) (lf 2617368583)) (node (lf 352291) (lf 900799095143366672) (lf 352291) (lf 352291)) (node (lf 106115557187765) (lf 116560447045686) (lf 106115557187765) (lf 106115557187765)) (node (lf 1007709) (lf 122608700391480) (lf 1007709) (lf 1007709))) (node (node (lf 24740957921293) (lf 3522847) (lf 1044949469739221048) (lf 24740957921293)) (node (lf 97318121824393) (lf 92369177608216) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912860231) (lf 1004392885984198664) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 936836692550746120) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 3440975) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450155) (lf 864793387331960860) (lf 1450155) (lf 1450155)) (node (lf 130306155323533) (lf 950350790772703252) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020815994978472) (lf 846773496364531724) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 31337759301641) (lf 13087473688) (lf 31337759301641) (lf 31337759301641)) (node (lf 64325255864357) (lf 105564391079976) (lf 64325255864357) (lf 64325255864357)) (node (lf 942163) (lf 116009617260582) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 882795697656070180) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 792724797640802342) (lf 22541666230281)) (node (lf 99517145063557) (lf 9371756716550672252944) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581215) (lf 7527172407557188288576) (lf 1581215) (lf 1581215)) (node (lf 1728715) (lf 130856045215854) (lf 1728715) (lf 1728715))) (node (node (lf 7527046280383705464964) (lf 3260715) (lf 8707908152260916215888) (lf 7527046280383705464964)) (node (lf 10994520700901422022666) (lf 7084369463003828371480) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877768) (lf 1062972116733624328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 7674638242969750470664) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 1958055) (lf 14227767324) (lf 1958055) (lf 1958055)) (node (lf 100949364644900102929465358) (lf 1071972719723921428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 8781587004781436207116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 972865490711134344) (lf 878307492533633076) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1098981675319574676) (lf 7527082324569524437036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002018649834406036) (lf 950356289807319082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205941) (lf 103365502828586) (lf 136905641205941) (lf 136905641205941)))))))
set_option maxRecDepth 524288 in
private def p34676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6048be8f210fbe0984783852108ce0cc41a58ef91e3a1d94060830311fa21fc48883b9080e465c779519b8fe6109c0d2519786fe44428a5c4671dfe452c8cb519984c601341a48286a32f45f479085891e2e1c1c256826305120a341988349069600b40288ef91d763c74766825f01821d942a085ef0606130447c89b9127146564dd8906a2fb1c74131917d05120fd4787518ba3163c724d1c8891345464e4dc88ec8b13098c02a871f051914862908f031e0e45f42c448f190fe23c24c9c6d51112264a8c8c04d051d16261e7826307a60f547668f2100a21c74147406b896601ac2c4873509d5452e389871922963c6a8c7c76506011486290918d88963c3a8c5c34b1e1d46263c891878ede1dc434551858fa63c728afc31308ce457c77f45218a423b341e78f0f0312098c1e28051036e06fc0e9864f03fe128c234518386623c3a8c0c04d1d7600442338eff04c60c947878f1d22db114c8b6517f84c61c743f1828f00260f22290d17d0a41457e8af83011d761d941a68f1ca2fb119c787834b1e3a1f4c77f45219e0e0f8478785211e41457e060831705fd14861e7826322f9119e131915f1e0e14847668467079e0f4c1f08f031e1e3c848bec71d051e004c225915aa2f723bc8bcc9bb11f5119e1b28466922706041da48bb9102244a233c8bb1e421c74779825d0a423b348af8f0704c63c3c1fa84a10512119c15782e70882112c78d8f030e4e060420383b5121e21ec4778296a2ef24344dc8920a2933be4615c7730f2522ee779915f18563c0c45d84051e1e098c1f39148a2eb12c402a871f09a145ce3748792a2df12c402a871f09a545b63b9831091773bcc6158f030a423b348af8263117617bc78b80550e3e45ac14748bb9de622ec1738f1b0e4e3c1c41782af04ba45bc8b651718c9a18028b6c6fb13561fda45dc5211d9a457c78391591e2e1c1c2f7916d1e3620bc8b887f6910b221445d517185821c9c12e89ab22df21dc4768296a2db457c6158f0304c61c4c144916b87ce3c3a8b4c9b911f1459e3b98794985709742908ecd22be3c1c0c087df080e0ee44868877135630ac8ac8f170e0e17bc8b1c82d0fe530ae783840704ba1f7c2908ecd03020ee4487887b11de0abc1738f1b0e4e0a5a290d15f04c601442908f1d0e320a2c14782e7079e0fb41fc8f1b1e063c8437d8c2aa2c323bc2b9c9bb121d1486028915f1e0e098c2b983cf07da0fe47818f210fbe1c04615828b0e263c6c41787f1135621dc476890d0a42453e1b28ef2a29b0984003805907721014156452184c20b04203852098571f7c13091671e0d15ce2b98ebb00a2457c7838263051e0a1c36d86f70e261c7416c8f1b1e423bcc6158ef9229a0f547818f0f031244340df81b703a6193c0ff84a708dd4536790882f055e453407d81691dbd4536393802101923b2488388ed10ee26ac0df85eb0fed30ae8af826300a20a1c2b98ebb073e14322b9c78100a2457c13180d90ae63be48b0828f050e453c36d87130e3e1c7416c8f170ada3c3c2a0914d1e423c1c78d882f18763bcc781840722c630aa8b3c2af05b20b9c7798f1b080e20bc3f889ab10ee23b448685218a42459600383b8a2c72074209861f107915ce18f857322c30fcc787457381b21e04028915f1e0e098c14786db0e3e1c7478b8f210a823c3c2b68bff07aa3c0c0c4844b079515b62b986730ad9457e19e8f0e934326843c5489d930a22728aec89b127b26d449e499d933a1e2a8adc7e30795456613180550e3e0a2a8abc5ef15d145564da88e4a2a71c1401e8276a2a31df406a8310a29f453c7668f0707a60f847878f031e42114c38e87e30796004c147514f80a20a3c36d871d1e0e3c841ea8f0f1e06453622981890795452e3e78f1c931f21fc4c786d4a293112c1e283c700261b6c14747978f2e1b643cd510784be017c14c5105914e440e4df88d4a1ff1c443ab4a9d8c2a23644db897495372a742db85ab15352a7687f8a9b0b362a7287fc5b10b4e3282569c435084210dc5694f23884a10e457f4f199e32441c3dd91029e33441c8824ebd8b561d0487f4aa59e323c8c2a08ebc95372a942cf8a9aa28f01743938298a20f1f2c3e09106a28b1f8c3878804929726a44a5475f8d5219442e686ba8ebb1d7c36b875ca2871aa42f186490c65450635486530d791436066832d01f5140e28685030c65438e7178e2d0c6542c685887db0faa438a858d0af0f9a42c2429d13d0f6d214642988510de91486393829a8a37148430d851aa27f12c42fc871b09a944f63bb87750d1544ee32c81fca27319640ff5137937a259a89ac6970be644ce10f913192d244be4db88cca25b14942a245358a6a164a895c6ad0c66216c3455129849a2cca893c6510d52170489186730d71449635584e10a5a16ec2c645918d5217042708590a247138435485c10b19448635485c70d3a1ae288fc1e9223b23544df88be938f196c0ff445791ba26344e34455840e1112100c4550622115c34541f78402187c0fb445588aa034c188511b8e1e1d5a88cc3930b6203840a651178d4e08148895115882a30ce1d7840a985b12b42d985af09792c0e5818c2d18a210646194b0396262c0c20a8af8985b10ac20f8c2ca227072c11651119e3e3c743df8efea21f032c067868aa21b06241e4510b84b609ca884c04b01f9) (ReplayFast.packedGroup 6 0x3c3c78381a71dd63b7c77f82c52366243a76fd18d1dbe3c3a8a7c0d30d15041678381a71dd60acc8a741018202004408251b58dc21e4a8c8c65b03f9154638587051e2e3c740298551227d243e0d38eeb04b609c41378709121e3c8276fd1911dbd46c63f2883a9dbf46c476f51b3834e3bac12d83eb07d23c847668709007a09d28d8c4a708d545ce36d9172a35f3c1c0d38eeb07ba0f7c76691a51e414646787832b1df20d0c75d80c1034e3bac01c83451e3a1d9438283131e0e096c1b28ef30566464413951a584d246928d6c71b100d22663b38898a3533c7c76488fb8ece468a361c05f04b623ec14c86c30d9609c48b591a291f7096c47688ef137226ec47088fb04e21b148d151a583120fc48ad51a3818a0c0a44cc7291131464647089b911f20c0a8c5c69b0bfd461632b8755107945b62568541098145ae8b488e0928326144a05165a32623828b0c5550ace1a2a8afc04b036d44463b2878a9e3713940154a79895a17bc25f49b384d2069c775831306420c541918ebb1df23c74066916c921f069c775802d008200f478b8ecd0bf206240df44d58e2a069c775802d008200f401c8f171d9a3aec25885f909a9222605e813701cd21ee47c88ed06020bfc365800505312106325863290733bfc1628f068d9f1c3c3ad452180a617e40df446787a23c1a037c06f05590bf644489b2852720e430e884084031db43c941a78402119c77f91a3034d085610a82130055080678d84671de63be412f81a7055e3c1c17a871305260bf47818407052e23bc43d88fb121e3c3c3678f1b1df2097c100852104c64524766818107721b443ef83031e4203041fa91911d751b3e78d8ef92352030478783491d750bf60d3846705ea1c4c13182fd0d9e3c3c1f3828f0706013453c489984be23b447c8299000a0c0a17ec2fd0d9f3c7c23387c71dfd0bf678d8ef904be1b3c8af889905fa45aa44ccf1b1df2097c367918a90ff26ec44c46cf834e0a4c78d8ef31df20abc47d887b11de441c8d242939e0e3c6c7798ef904be1b2c36787291e3e44448b28405080e0a4c781916b11fa21fc43e8f0f0692458475d817f0312030400680371d9945ae78d8ef904be08048d65165a222119c78d8ef91dfe45940608ebb069a46128b2c1a71de61ca478f86cb1e363be412f8201055e0c0c47d887b11de0a5402f91a4a2233bcc3948f1f034e4444026827f070629e2888c6cd034e119c17a87131e363bcc77c825f055e1484131828f22d63c3c1f391491e063b348b28181000a44428d6c303018a46928b5c4671e0e098c0d382f50e260a3c779840722d63c0a8d5d1a51e3d459678d8ef31df2097c10081a7055e148436586cd060623ec47e887b10fe3c1c4778911080e459414a51a99e363be412f918b84020c0c3b2918aa34f23f44789106a34b0e0c7645161834e09e4131844b078944461dc9161052921d643a800c9e37119c1bc8f1b2221460e09b83949e37069c78d8281230630aa78dd18308ce098c78d8713051e013453c837b1856444253ccebb040214842338eff1d9205e409b8a789e37069c2338eff1e360bd41ba87c31e3d468e16e87d91e350ede12e8407076d154e02f855305314686482839490f321e4006479b8e321e4a2b0c25d0532017c1bb8ec88403119c77f82010e323c7478783191df21b641898263064a3aec066844d0621154e39483791e3d0806787831308ce3bfc8a48ecd0aa600b401b803f1d763c5c2b08f1d0632080477c45618aca1e6a100c46704c633dc67c80cd0206159410045538626452476684671dfe098c2b08f1d064a0c6475d8ef9009a0334147810307ce3c0c1fa8f211e0e0334233826319ee33e48d085ef0aa5468629c8f1d0e020334290846704c633dc67c88812336154e78b82018ac6154c10087792221158618991491d9a148413185611d76013414783f507ce3c847818f0723421e6c29c85651e2e1c1c440919aa34317ac2f78f17233f12c426ac56509a9466e25687070bde13028a4c26300a20fcc14745618626119c77f8317229115462b085510d15460618984ad2335069e29084671dfe098c0d3831322b23c5c256919f05160a24016804d00a23aec7668317064a3be478e8f0f23021dcc1fa8f031e423c1c8cdc7990e0e17bc8cd519f834e0c4c8ac8f17095a14842338eff0dee1c6438e8f1d1e420c9418c8ebb1df23c3c0269199019a0fcc1f38ecd1e063c1c08185ef007e466e29c8881098124364dc890c918f07a4445c88b118d221644289b0a32f24444da88fc834f069c787517d896213528a5c06f0c652f06395875a977f1cac3ac49af927e21de4d289ae834f45f479084671dfe098c67b914b07e63b3478381a7009a0d2414591590e263c5c78d85ef05a620bc5df91711781069e8a58f0707ce3c0c1f98ecd22fa3c842908ebb006e465c8ac8f17095a1c1c2f78881098214e40d385411e3a1c648b341a79d76465c8ac8f1722fa3c84383914b07e63b3401b84ad0bde14841f38f031e0e220426081810fbe119c77f8ef9233621dc45a8905135606940d387f301c210e421b8394a33703048a583f31d9a0f9c781818122fa3c843ef82611e0e148447c890d06060ee43b384071e3e0dfc779488183021f7c1308939127e21dc440890d117226bc8cd83b8a33b109c3f95197a2960fcc76683e71e06)) (q (ReplayFast.packedGroup 6 0x207a8f0c6a923c1491632d9244a39b09a48e6519b807e466a47dc25f11f5456e134915aa2ff0fbc8bf45358d5614d2147c263051d0a36131828c899b12c426644d38962134a0c8c5e903210a2613182888517098c145428784c60a1a156c26505591afe35486be8d7b1aa435e46bb8d521aea35cc6a90d71180e2f186028bfb178c2fe46018bc6180229bc4b50a6d133e25884ce89a312c4268458d8d561632360c6a90d8113ae25984ea8623099c188458f8d56163a2c5c6ab0b15164e355859290bf1ab442f4eeb834e3baa1e5c26907950f3613483cc879309a41e443c584d20f121e3c269078d4436134910ca4d3074c4e3423b8d5e08ea92cc65124b146561339194a2a3099c8a851218ca24482933c22b0cd215f2932c52d0add498e02180ae9dbf05c405b440d838e103240fc81f1dbd49861f083e320d9497e90088d6a4bb07ec0ff81ab24114636357918ca4b7141c3194e3f8bde38fa92cc6a90d3a171c35d5257903220fa4a3c94712a54956389875aa4a7074c0fe52519e2e13ea927d1c903c54936296924b8d3a16f42b452498b960942923c6a7038a08b28f3c697033a472a4a4c26323cd24d64db894891bb237449a849e926f48f424f48d3926e234a783c92f093d24464da8910924f3c1c4935245903a20fa921c84508a949064ad89448be717742f9523f81c2088a91ec8cb126122ae4a489b7115548ee26c84fea473256c45352118d3248423afc24b0ebd3be634b8ef8a46f196c41d5235907e1cbc319523383463be2918c819107548be25c84faa45b068c110522587fa48941ff4883801a2614441522b838a079a914c07f03d1489e2ee81930be94896028828aa44702a40fb51138d4e444a910c8cb115125b64c6896c915f24dc457495b937e256a90fc72b0f6d07ae02180fa83c707ac30481e2a3fb1aa412091fca43b177431c81a30fda1a5c2fa45fb8bc617ea90dc0e10b3a053239dc5e30e75486630f8631107547d631d91f4822f073c357823d047607fc0fd81170352482290bc19d044117fe2f185fea25f471c0f348c38d320384461912f043d06b60da81ad005548563a084fea427081c0cd8220a423038410f520f83461a5c3f68ef8a41b1aa48fe520b815244e2904c09f012600aa903c209240b102c901c4451237246c900c9bd124d47fe2ee84b90be124664df8918a3fb195435e51fb89b225c64df89710c2947e61d6840a938b27144b0c9a912c147de04081e8a3eb06740f351f381c23d2a619c813083630ca22ac3af08a917fe0d985fea3e3047c89251ef8e621d6a8f6d10f005547ae40e883aa3d302040f251e78e260a228f2c63d0b6a1aca8c5c5e32315237e49b88dea3c740a481f83df1fb9478634e85cb0d7524764db891ca3bf26dc46151dd9036205c37a51db8c2a22fc4df8970935b26d44d651ab838e476a46ad1ab11a9476e32086a10412470c11651d9909a212c37a51d7809606dc0108102a2e3178c8b851d58bc61a7c2ff51d38bc617fa2fdc4c30bf547463868792a39f178c2fd51cd83120f128e5c2070441472611091c7919623028e2c205038a23e411651c3a23a079a05cc1c51e3d02de05b800f0171470639591bf8e1a1d6a8dec7ab0f621bd28ddc7fb0ffe1bd28dcc19d1df3177477c51b7875e237422a898d125546ce32d81faa35f106420551ab937e261a8d4c65b1d91463610781170475259e21589669e0718ec2ee8f02926b263449a49678bba18ec0e2819f03ce22fc46089bf137a23544b3822d0cc217d289fc135043d3c86270851e9e3f1a9c104822c9e3b140478bc967128f26f44a34969936e25a2783c9bd13813c0e2fa81e71dff259c4de88c09df317d4779c969136e23341104edf8e56217a764c1d303f53aee2f187fd227a1bd24d9c98d11b9232e4de88ca921f081488b88f9844223b646a89bf1191239640c8899900221ee326883a84e70104139473b8d3e130c2fe47398e761ce4319406f84ca1cec03748398096040a2b0c0cd01f5154e48688e08aa31c343ac44d5865e30aa233c3130f25113638a8792860f055c07d4105860e069c7758839020a0c1e2a98f03034e3bac12d83071de60d941b8837f06fa3bfc77c8f1f1d920c5447d88fd136a239448743078aa63c0c0d38eeb089a3be41838f1d063a119a183cf0f089a3be40d38eeb04b6158422084d5062a3bfc1b5836d1d923c7c06287670e52469c18344d59e1e1584228844f0882113477c85531e06069c775825b113221ec1eb83d913723b3479088e10aa2135413945618aa63c0c0d38eeb0ac2119e2338899889a3be40d38eeb11f21b0c4708ec913720e0c44c8f1e8ac3113477c81a71dd60c4c18a8eff094211aa226c1a71dd6099c1af83791dfe3c7c394856111da26e447089b306420c8c75d8f0f1e3a11348ca49b38aa63c0c0d38eeb121f119c47cc1a71dd6096c1378271005a010401e80390e0a1c2478b8ecd1d763c747908565227d154e0d38eeb04b63c1c76f8eff058a46348d789b3121e23844dc88ed11f23bcc8d48ef906ee154c76451a991f23bcc8c691af1366243c47089b91e0e069c7758edf1dfe0b1444c86c3235523e68c691af1366243c47089b911f2069c775825b06e20dfc1be91a91df126ce76f8eff13663c3a8cac773019a0cec1884cf9a32a238a2a8c1a71dd633dc67c8550921f) (ReplayFast.packedGroup 6 0x81431d819d0d2e49e42fa896512de440c469913f04554d3e605847d18494d36102863b033a1a5c329881d10761f9c2fa89652206491a998c63725214a365778247049e471431d819d0d2e29ec5c88c07040a071440a911711ae236446591df043e0794070928d182a44846075329919608828e2c48118492e3688e9116801b250c0064aeb809a03ea121d331183e2bbc8e28c0b04862bac23d8b8c95d7302c4338c2509062e42121d1c515d62d14610819d0d2e302c6038b91038e090c53d85b90d1e26244c5913723be17d40f287e701024ca432b8c0ea38b4714998479b8ee61e6a998d3311841471660f8b4515d62bbc60591c508fa4d229a5c1750ad5471660591c508ee4d266128867184147166038c21038a47149698c08a38b067434b88d711b2440c89b91df130e17d42f981e523ea49c43f384b700e6108c5e185b3238a303a9a3d2b30b014d1633986b8a68710640f35229887248a29a0c919117d498e0329262a67f12d4345533d8106053a347c68f0d654cee3a88292a673440c96953378e561c3c37a5335a3b2217a999d10322254cc64368c22a65f013414747538e9a1d4c37a532d8e2a4cae3b686f4a65330844368867184648c461252d1821a4b442bf53278eaa20fa992c10d0455306e49e84bc95d72bac574864118352bae31d863515d54c8e4a188ea8f5f1ebc3d486f4a6431c5c268531f8972068c4d2531583464942107c85f0f3a4c542c041258056083c092823aa63b0814116531b89d618ca98cc5f1251e152a98bc695225a4a3c2f8531592c6237c11753139192440c4ad92d5a5aa08aa988d21b0f7e1522987d103045d4a362ee86a70396444c46b928d11b14c36387911b0dc6201a985c71b09994c260e880b2a60f032407d53058e5e446a981c1d303fd4c06270858aa5ff081411052fd813207448c852fb8a4a24b297cc04f099d4bde31881faa5eb013c38d84d2a5e7043411752f189b249ca094c4d30e2e15ba091c123025200aa977c82f20614bb646a86b2a5d7029c0fb52e99032217a973c0a703fd4b9611a868aa5c7186c31781fc8a5714ac00652e18ea21bd296fc71f22f94b76056913aa28b0fec8a28402a5b718c40ff52d9839e07fa96bc9890d654b56308857ca5a7082488952d18cd208aa967c76d0f29451e3249146a59b019417752cb9196087a964c69d22814b1e0e3842723e93c7625c86951e3a17ca962c1c5021a0794961d1df137513fe26c810d09fe26ea93cd2790be913fe49a84fea583194435e52bf8d0a15c295ec957119d4aee3aa875109a14ae603080b0a56f02c400d81b6a56b217c3ce82310afe4ace4b088daa563157c07f52278fce489a957c04b01f53bfe77f81e2a55b14bc37a52ab8c2a252c27f52a9808a02c2953c021036d4a262808f179e2e17c20eac1d5251126ee46c895f13754a9630884fca54713842c652a18a6215aa0f4c1c7084e07a294fc4d90af94a7602484cea5371c5441e52998a5e1a2a94bc0c902054a5632986b8a5270714102822aa52312e42f98543251f255c4b552518d2a12e492885f2928f13ec4a38542a42b136490a49c39166270c42c528da26e22cc27785f2a5171cfc41e5289877e0642943c71b09a1203e296858a9013203c36d8808a50b194c36052838cd215f2919c699033a47d425c9232a503220c36a527f8ca21ae293ec71109a149ee3dc857aa4f33bfc0f252778d36192435c527580aa1c7c14752738a4a15ea938c69324d549be8e791d3036a1342936c62d107d499e02984d0a4bb14b42c652339dfe17ca8f2c8751241471632b87550a3a46e6316883ca3470814923518f8a9a1a2a8c0c69d0d7145b63d2857a8a371d5428d51538e2213328a6c87d1135451e34d86bca26b011402485fca253019c3194f238992473a75dc5430af6256c4a849bf87aa46024dec7f91d7526ee35192669373193c92e49b78d2e48ca4dac6a7238926a634b91b891030f5444049a784ca45324d2c5dd2269259e353896693371a848f242738e1609ca4c8c25d23452636381916c930b10d4791491384c2244a4c1c2c3228d260612f918e92ff096c8a94977848244a2117c6a7045d0a5612e8294877309841dc43bb84c20eea1dac26107690a6612e8298853b097414e429784ba0a5a181c25f06050bfe12f82fe860b097c182430184be0c0225ec4ad097912fe25684be898312b4260427184b609c213bc25b04ed15f6351857c8beb17742fa45f18bba17c2115c6a7045508c6353823090b31a9442c45838d46160a2c0c6a30b0115ee351857a8aff1a8c2bf427584b609d2137c25b04dd25d64c6897691a32634468487d936a21f245bc9b5116d22464da889090f326ec43c493b937624ea471c9bb11c5255e4d48956915b26a445648b3936e22ca0c1c9b7030525ce4de8972910f26f44434953937a254a496c9bf12e924964df89248a5724b4295497d925a269a4bdc92d1335250e4968942914b26144524893930a224a491c9a5124522e64d288b890eb26e443a46d593221b52336c9830cd925e64bf866c92ef2604336497592f619b24b9c97d0cd918564bb8614929f25e430a48b392ea1852458c9730c2914ae4a7852a830722cc0c148879162060a006c887001921f643e800c8537097414d422d8d4e08b2935c6410d671a8435945fb8c961a7c2fd481f8d5a))) (q (q (ReplayFast.packedGroup 6 0x9c4470919306eb50241ba8d10a8131c9c14c805f06f6341aa03ccd51cfa1d8a9f5c1631b4537d635586ad0ef20dd43db837b0e461cac74e87cf1aa6487c6fa4e9d9be2487c6a84e7d8d561ab473e8e810f9e1de43db872b1cf134f61b88de493471c144d14d338ece0c0a692c15327d5268e4d18e9c99ab1f1c3b1478b84de09c43848d330dfe34a43858d25006600f466a878b1a111d8e715835f079e0cb47158dc711c245a41898763281234f4361836d06d6355a69ed4071a7950261b68e1ca80f0c4c06283030eca4fa41a393e68ec7371c470916923260c4c3b1876711f60c0c00293fd1a7b0dac1b28d3ca80b501471e837f0706376c3618d42a80b1d9c47d83031a8600141be9403a7fa376aa00c8e123260ddc1b883791a86376c71e8e8b80be4ff26e3c25b062609cc1378271006600f437f87090e0a371c4d183471a4a3354684878b1a65268e67f8d7d1d563a2c3c5c5f927b11d8e1cd83130d561aa468a83471c321c143b1827111d6268c3c585390f7a1754708521f80be0a626e3ce9d068e34a2196d3f1065a371c90f8dcf28020db46d75401a7fe372e3e98dcaa7ff1cac35586ad0eda1eda90fc3131b5a487c3e38daea43f0d9490f87291b514ff639482989b8f4fc46e38d0d27fa1f646d753fd9b8e0d1c3e58dcaa7f71e3437a53f9819204c29fbc6a90d5e095c6c253f5893a36da90fc36506da0dac6d48dcf1a72441c8bd88fa865b4fc4686833b065a372c6d7830d27ea1aac35687bf243e373a9fac32d1b5e0cec6e587cf1b8d29be35586a914de168c53853ef8cfa19ec9f753f184f24fc443393f38d522fda86fc80121bd4fc63568bfc8d1f18d434753ef877a11729f6c827087d4fae030813094db1aac3548a7114de166453653e99a320db469753e79d4e0dfc6fa53e5807209ba9f1d16b0605399635486af0266095c6d14e359c6a399471382c91b6d4f8632d883ea7bf0f7483d4e35a7be38d41668daea7bf0b141698dc6a6d3195c32d80b483df07bc9b453dd8a1645d29d2c08b23c3250c44a50cb81820c0a48dc419123528be32a824b23c128b65178a2d005541be32a824d03f541ae318837f10bd3f263f183c89f733ee47e4906f07ae432a7e2c04302a64e927dccfb91f8a0f748354fb987a20f4c7dc4ca18b5e3282651c59b0b3e328a650c5a30b6632829edc76d0f214f6628787110092134a86fc65b0366475486f8600a7af17d48989210a58b18dc962529b8e1a4a6a870cf5f20c60c9c85c43b78fbe0eda86fc81d03a620f40fe90ad80921c4428784d09e13438485687cf21bd3bd63b98719066a1e52081c333009a040a776cef520e2416415f8eec9deb3c2415982cb1de93c2678482b521112f163a08bc4a7ab427c83a8315216d4f4e839831b1ee54f46201818907994f3e2f78bf2a76f4f3c9db8f5b063a3d4a9dbc31f276d4f3e7bb9077063642829e6c011004206e29e5c00f003606e29e4c2b7057a418a9e3c55f0ba94f160f980aea787011c9e0c71905154efe96988d58c6a23529dec0e102a14eee2de86b8a7731c7414453b7864e41729dac04d050d4d3e9a788d6a7672304465821ca5af232c96b53b1863a3ec29d7c2e5050d44be0e38641225d4eb601081be8cc31c6414442278d320394112421d843a198411353ab8afe197435953a9817600aa9d3c04f274b032407e53a3819a03f29d0c0510c054e7e02880550bf9198e331857aa73b236c4b088d90d4e043426c88b30cc615f2965d2cb11ad4e6646b80e10d324b2a9cbc4d91165079e32381e6a21b192434d93970fc644349cc53958c921a6c8e7939523a54e6e1c58f3ea733201c38d85fca72f474c8e78189272b014c0db473b8c961cea9c9c5b101c23d829c8c6e10ead4e3e025804f0bf9046e4b086148143046408d802a812b028404a802aa6b301349ac538d8c3e18bc28e538ba4be11129c4d32309790f9690e81a3075e0f929c3cb05075e2c229c2c893133144be0cd8693225e484a9c1c5870ba94e0602180fca6e314942bf529190c22aca48fd371123e4b4a8b6c5ab0a4a13648b6527b8b56149493d9290a6eb1a749ba537f81c23cb28e1c19d0c7608148e15203875e480c9b8537d8b8a1afa9bdc861156d47ee35191faa6f324d441584faa6ef19442e686c0a5571a8c26c92aaa6eb172c35f53738c8e02040f45371839630ca9a3c5370d15247e4d9891ea6334d1c11552c58d2a12e498c51c38396470c889491789b24b121f2c91707c94dae9b5937326e242529b9c31506423d6a9b8c31b1ebd4dae831936b20b94dbe18a832321414db618e90b8a6d70c5c7a95369830a076a9b3c05126cb1c741474ba390c22e8a999d33312c9491e0e291c3248d4d8e34a852524a21f2c94849c38f4a13644e152c581024b12566c1cb038e2b32288c6950be9141628885050c654d86397872d0c654d769ae858ca6bf16ac78e535d8706162a9adc1c523854d6638c834d051d4d5e0e381e6a6ab12e42f953538fda29f24b6c3a306b5245e4b689169e4b1fb4594491b838e0ebc40a92431236102a761cf251d8605047c5534383364d0a9a7c8cb04452346468892a91ab235434741c180fe078a0ddc1c1002606ea121c243183d4a3600880b084872bbc6058b4504864a34123934f17222184946824f14f6308c89f87e726a3194c8f5513f838a) (ReplayFast.packedGroup 6 0x416138810501b216a41cc890b27e20d424d1cbfd10ce2fda485c5a90732041418983cf1216268c6d7940127c9268e1e7849b06ee0de43e38dcf1aae4f9467c9182921716a41cc833506f2242c71e87bb1c71242e3e987c71d4d2426337861907da0fbc8e945a98b520c4c1e78909073617446c2836b06be0d9469a8d8b0d86361a484c5a904e2041406c8313079e0d441bc83771d0236ec6a68d3d27ca4594745486590ce327a3c5c7090fbe1fc22e8c6a90d5e095a049c6a90c561abc30c825504ae024c0fe45a984f22f7c13886a90d5e365412b839b06e7396c24e8e2a8533056c904830b01ad09c62328463053209c41f3832d8c521ab431586af09320df42094271853209c41b58daf07061f1c6e7429984e2119419682991b0a1aa4357839b04ad0a660828271065a118c2328313079e1ab43578daf0532328400180371aba4fd41fb83e9072a374c6d989090fbe24441dc840509310cb6232827907ea4fcc5ef86190c5221c441d8bf885330a641388465020a0c4c35486af1a7236bc66f80bd19424fd41ca890710fe361412a825702e202a40538dc317b22f6c2d480e8853309c4082831300e60cb405e81350532223c449887f121603a41b98daf27ea0e521b9c53908ca0414354862b0d5e19bc30c8283050a0d2c1fa83f303fa474c12a917d1b4215046cc432d84e21194354862b0d5e186469c83f303fa095469a429980e609c4232810501b21ab435486af00b604d404381dd04aa05dc6c2827914d229c44358a7684e3119408280d906260f3c135803927ca23a4449878b06e609c414c83550f020cb466b8d42853309c41b9878b079e0c4c08293e511d2224c44e803908ca1aac35486af068a0a64060839b04ae34d402d8135011603a427685390ba20e5c5368d9c85330c4c35586a91c32350405e805b026a03a404585390a7e13b42e78e1084e30dac1b98313020a09ac06c835510ca09c414c4865879e4f944709169232621921b9c78b079e0c4c08293e511d2224c47091930072119419589a306f238f466a8ddb19ae0dcc6a14cd78d521abc02d8135010e077412a8d8c99ab01749fe49a38fa60cb23c5c9a30fa61e2a650c6a90d5e3282651c6a90d5e03a4650c133026e095c69a478b820a119401c83cf06264f94474889d1346328c65088e123261aac31386290d5218ac30c8ceb1c0233543c585390a7e150471990e30a1617440b88d8c8f171aa4357878b01d1335600280bd1a860dec1b994031c7932861958ce71942362a651c31327ca23848b487652195268e232832d134638e467f8da119431aa4357816f04ad268e082832d0ec603041e7831327ca23a444e803908ca189c31486a90c561abc30c834519d6268c07485391b1a095412b809f015205c4719853d2642438a4d1c6a90d5e1e2e09982571b191d8e3b18339068a38023b1ce3906563862196c3cf062604149f2826b01b20e1c1388299065a0d521bac2571b410cb647091930f8e37d4753429986720a643e38e1c85334ffc3ec8e1484e3041406c826b070e0be41aa80c1079e0c4c9f288e9113a23848b491930072118c23286ad0d521abc24c84050f8e0c0c3b086cb052e09c40998e6504ae0dfc6c342718d561ab407485390f221b5c38687b70fb23a82082c313079e4fc4196810506ea0a641a1834f066e09c4470919322d221943e98cff1c32335c6a986c311f64f9a138c25b04e609bc138803d0dfe1c244d142998626328468c878b11c2464c3b182991a291d8e68c82f90ec532861958dc71a2a23848b48a6f870e0c4c6504375820a0cb418983cf006609bc470916906ea29bc68c832b1a2a32869f488fb06d6341a537c375079e0cb4189803304de23848b49193020a0d0c19b8865a80a38021bac3cf065a0c4c019826f11c6241c4709193020a11949f886ad0d520dd44328a6f072a2fbe4398869199929be35586a90d5e04cc09d82571a6a03241c1837d0262368c6c3805927f921961c3876386aa1f1c69793ff0fb234a21bac33705330ce46fa87c71a5d041619693f106260f3c3b1838719aa0414019826f11c2238c8c99169120e0a64432835b1a5e4ffc1ba8d2890cb0c4c3b18cd5020a0f3c196803304de23848c988e3120e4fc48b48299067639f2180c05d05350bc635686a910ca21c4666429980e60e1c12d831306a60d446718d0306024ffc17882990eda4ffc35586ad0d521edc3918e9d13061f6c6f6855f1b0e05ac2ea4299a7fe01cc35586270d52186467d829901ee05540ac851f1b3a32846518bee853329bc14c4cfb8266051c14cc6af0d56032409880590eda1ab435487b70e460a646f6855f27050c0635586ad0d521abc6fc805d052a0a6420286cb0602110424c849b072a04cc0a38cfa9a070dfc7404ce39c3a4ffc70a898306fe375a082ccd50ec60e1c19693f1079e501c1a983510626041470e8d0327d60c4c66b8d570d8637e402186ab0d52338c75087db19f74f1c74b4ce380ca0b8c05985131d2e04fc5374cd78d561abc69241058d561abc9ff81051c2a33ec66b8d251aa1335e9ff86c306fe37c2082cd4f19ce041466b86c306fe338a082c6a90fb604142af81592705353e35586af06fe50246a78d2581923492a04c6ab0d52157c0b385d49a9f1f6c7088d4f0d8637b2a03ccd5065a0c4c1e79407067634bc9ff8d290dfe)) (q (ReplayFast.packedGroup 6 0x1c6c4d4462985be18a26bac69d277507be03181ee820703340814d6f808e4eba139c6532461096e12d8272931b00ec4c64a2d8c9228b26b4c3f926cd35960e9906e9ac309348a348418bc621026aec5251d75355e20183fb0fc620126a9c23d039e07fc8c692089aa31794259865b103218ca6a7d0d71ed215048684d4d8c3a104a6a4c9fd0f1228ca6a1c4b1096a492a6a0c6490d36473a69ec4b509661714090858c9a7312c425986e50dba19442e685170a3202ac3ac4d35874e34be23284a89a531a7435e4d258f4a4c62690c4b10dde1b7432785fd239e06cc4034d1d90aa1a2a68cc2e5051534569c691389a234f4c84e4d0d88b21a2a67dc637136d208635685e50966208467d4d0985ce4892683c2e70af133e6103897e9943328443986f519f2288a681c64d0bf933fe32d85e50966207467dc1d30c6533e64338481149933ce0e791b291ab23541164ceb833a26d2673c27907460bda671c657264d337e0d18697121d328e32d92309943291437a4bd990da291250bca170972286a537d3db0f221dbc42f4a6d89b21a6432284b9033a17cc928896512b649ea516c69b0bf926a62fc84d293071d2c970497f8c7626a222bc13b08ad242e23991949213013c38b919e90d70a7c209479590ce31f23b1c37f05e919f63bf86f48cf709744c14679854201c22a9c553077518a60b292628c33099c18886eb0055174602693c08af31c4c22ec04d05150efe8b593e486eb1f7c1dd43738e260ba419bc04705150cb61718ce286571b843ca42a785d60eaa001c00307320a9c35686a917dd0a9e35686a90533219464c41d590c62e1208cc6ab0d52144c0af85d6820b03cc01540938a2602ca001c1050006024c1578e2b1cb60b4c16882b91cf233cc6718de4812711e40018d9514da000c1b981050006024c19586ad0d5e0cb424c82990c5218ac30c841304ca0a9c0ea81fd035204620eac62b0c52104c15382650cfa07cc0ea81199446046214cc1050c5618641348411077e33ac48483ef07da2f640fe886b27b20a6472f82b91bd10cb60018e2a853317bc50d8298865738ac72d82d31cf10a6614c85d08617108c8e142f18e620ab2049c0030d521abc04982551b290a7603280610709024e33d80030cfa0c2422e83c104d24fbc08282af0c521aa431586af0c320a741f783ed03f607f412b809302b60a640b186e506ae0ab41c293ff107a0bc214ec67b000619f4184845d27de041415786290c56186471a835319f21c3439882ad00ca07f41f88bda823319f433c86a90c561abc30c825504ae0a640fe81af00560c2c08c80ef01ad0a6633e867902c60a62001c46308ca04141e786ad0d5e1264202800306560cf41a1834507360dac1b2832d27ee1c1414e8dd70566381a196c6a90d5e0dd214ec3130eca0a7401c80c127c609da14ec38714de4fa46888d0711fa1ca402f88f10539000e23186af0d5a119424c810506260f3c19685790ec636bc68c834f066e38e47008705121633e4202837d06fe10446a18e3d0006388a485c5791a320cdc700834f1c720cb46d784630d5e1ab42328499020a0c4c1e78a2d1c820df41bf83f71a8638f46b4897f11f51d8e2bc84630d5e1ab42328499020a0c4c1e78763058a242c516837d06e20dfc7038e711a42352473683f7069e23ec6b78e6912ff23f48aa897e92170414162832d08c61abc356846509320c4c1e78ceb0e1210141be837106fe10447038e451a9239b4001c7df11f623f48aa891104ee000c1dc47638af20cb4686834f1b9515e619684630d5e1ab42328499080a041418986a919ce15e4516837d06e20dfc2088e350ec632846db8dd31a7236b46e782d107ee031447d8cdf1aba240401b889d194614e48568d851b7e095c29e890a9943041418983cf00720b147228e711a9239b470383f711f632846b7476386260f3c6d78e231c821d8c6a18e3d00720fdc47d8d69194323f40c09155122209dc36383b88af30cb423186af0d5a119424c8105079e101415783130d561aa471a8cf906fa0dc41bf8411055233ec6508cff1a72373c6d98db71b5a03143ef82d111f6337c47e89011222227445289a70772044c00185791946370c29c85130b9d33fe01c8709058a09dc7038d491cda23848b488fa99f736bc7008d431c7a00e438488fb22d609da67ccceb1c4e36bc1598dda99d733ac6d482c51bc133ae15c82b11b6d339e06c832d08c61abc35684650932041431486190f020d541b88a2d0fce20ec1784a2d8c5218ac20983eb17b23902196c4630d5e1ab42328499080a0c4c1e7867d0cf218a4315866f0c32098c141833106960f9c1fa83f30692104c196819123a60dfc15380d7005612c42b88ce71c7235a47208d19145a38ba673c66f0c32474c6738eab0f7e3aba673c66f0cf215c433e80d70c5606446738d651c3234547068a2d8bde15045164ce799f2339c68e8d091a5e33ac6834cf99ca63a9c6be8d5319d71f7c0c088fb232e0ee2673c0c10eca0c0c47e890112222274673803b0a82328a673ce4b1aea1f7c0c083b899c71cc403282ac99af1d94181486b9ade0ae46b042f18d5a1aa466b82f1199e21ac6654cd78d5a1aa464f8c9910c6326a5edc83b0eb12f6673882b91bf929b635486af04a929a66dd8e2b05623792485c1711b8516a609a845780b6021a138c45710b1) (q (ReplayFast.packedGroup 6 0x4b470a4dcb83a620746e55443882a127a9d5c74f0e92476299ec95b22064b421c6c38d2679181646d93ab12c218142c05441930620fa791c7fd0c9a3c8a33cc09d0cf11a1e12286869b5b18dc6d64dbf82a636fa4dfc03b137d34960e58d24a7af1a5c9eb53638b3e4d8a9cec5a127394c5631b9314a51318dc94452338c7648ca98fc637263d49e631d927894db166c536460f8c1e2162a1fc7550a3950f61f7943b8fc62032936c61b24d94f9e4398867153115fe08693e70afd138e3a484e30a2d50e64398c94a86f10ac20c8c52a86b076c98d54338e3a2032a18c73b196150be1928f52a85b206c41f542b93060bdaa14c051051d509e3a4883e9f2b1c5440644c9a6ca13241474f2b9e5605047ca4a7394e602045f154258bd2179c1e4542390ce312aa10c86716612cbe4338b2ea83f219c661541d90ce333a70ac52d1c2932062d98c80a3ab19348ea528392b6440c0868c27846208bc308928295e7309c579841b15fd38760268e1ca67f179499f541b8b6616e4546541983a621aaa0bc09924a537c61348df09b9f026c89d42a18542373a265c4cb0bf9149e2939280a82b24ec4cb52d1821a4b4430885808b7714b42dd9300a827149496ac10d25a94eae46d910312c2261c9d54c818b4632028f6c62503a247b2a08c39b18154b6e30e92daa81f1e945b345f5833a17d20bec0d902f9503600a8027036d502e8e986030c9645d263fc5b30b5e31fa8bec71722f9502618e8ffea80f00cc3828274a80b01440df540381ea05da38dc0530e35500638f84d2a50f17f494391d2832306a40c840578cb206c402b417d82ee05f408385950af94fde1418350a7eb0aec66a53f3a2063c7a9f8c4d90b2e13f29f7c7412567149495953eb8e2e1c548e753e9809606e29f3c96311be08aa9f1c2790612118c1a9525d8b7e497292fd25f088d4f7e030802aa7a70be41c253d1838a072c58253c781c212e44d253c596fe2dd425c8b7884272abc55084b9155106461098190825304a42b553c18cba088a9ddc0a3035e07da97cc55925f14ebe34c80e504454416882822ea71b1b740155383900613262648602a6db1bfc13b536787761b1c13b52f384124bca9afc0df04454d5626c84fa8be312e42f892f0898f4e3c07e4057898e44d49c7939f00ad4bc62cb92f08d7716f435d534389923502987d30f125d46b62fe91ad23a54c4e08685252626088a578c8d312c510de210842d086e2bc28c6c421086e2c122f8d18d0be14c86457896e8be318e434a85f0a5ff142417a4e1d8666387287dd0fb25ef1c5c26652e183a64b72917c5ab245d25662d880e312b24892966c7891e951df632892028a6f1df429b52c3a31a17c2959c4d9128d21fe43f8086a54701cc931527d8c46217a93dc78914f5462e324918aa4c7194427085c10a313c6e2598f1a92b305344578958984f10c42138c26a4a3229c0a7524b914e053291fc649271e3a02914c4d9258521fe43f888ea44b16c407187890a914416882814c90470e5c605460b8d4e1494086859d104608ac305897311ad480e2e086b8a33f1c343ab429f853e37822bdc60f0af5465e20187151aad23d644188f4a32b02ac28f518d92c225aa8b2c52512b624b43059272a1c71b7c3788806a197013470c50b1a0da43241eb8fc6a0df1ce41564e5f8dae397a412c6e50dde20946eb4d1d8dde1bac25a8d1ca0634d843ab4f2186e20bba78ec05525bd046e8b684d902353c5e26784cd22ea012438882f69e1310c42138c2e9d7701441464eaf8a261d72755c25f04c21122753c27908053a869e883fc9d3b1b6436d88549d2f06241e54e818c92462c9438a2c9cfb142c89a84d090831e241c580e31ec5139627288409cf31dcc188454b84c6099c1a845478a8e19742a54e7184f20d42736c2f705da1cc488d4e5b9cb610e42138bd092db09e44b64bc58e862f12734c50924f939963b987909cbf1b843c84e5b95b610945804e538fc22152725c4e5013a1472722c10d0af9390603080ae9c6b38d48184e3d8db21ba44024e398e3a0cfc22e4e359f620784771441188220f32719c1c5264938be36d86e90f21389e272851e9c471c641474e1d819a03fa70cc71d0519385627485928e4b1c944c74e118242163a706c781258937f66fe82f69c0f3c9457d4e0199ce09e46fed2cd016137e611581070b2537d62c7859309c217626f8c26307f537b61c7839314e937a632885c11e41208e292810d04564acc2be44e79046139c8a14de59d361f0c7524de184f20bb26edc3110db20a3a6ebc4b30bca18ca07ac0ef01ea00aa195c5510e1a0caa1e0c4e90b9d06461e081cd0321374e30e92f69b9f0744038467989ca19e26e5c26904ca104a6e3c6230bce0f2c2094d4d83a635340ff4dc3a16642f42f78fbe9b7f018402180b28123177434a8972811f3c5c27d4001811e000404844bb8b561e1425d85429b77074c9734db788060fec3f183cc8a6b049c29a4db393e227cc0154daf8242170c95146878b8a1aec30d861f0b1a1a1c11d4dad8d2a4d526d4d0b11e11368e10492029b431a6491f4d9d838e4d0a6ccc6472451365631b935e9b1b18dc78e42a782e60a9a6c5c3172195361e02293c4876f0f541db4d7d87c24f7a6a8c31526d907a632381e88bc31a4c97f41838bc2060a443c5e1110d26a63568d508e37) (ReplayFast.packedGroup 6 0x20bc81f52efa2921c4c38c92eeaa070c4c18f9505201645243899502a5df4144977904caa0f40eca82c31f1ffd40cea8290331062413aa82c82d105640baa81cffd154f20bc8024a61954e039453054c5a98a54061898796a9ff0c4c08054c58626406408093baa7830fd49b25019a0320c9418f8ff8a033401c18b9018a7773cfc7a583191e79486e05389c69153043410280df071205340d4c8a71152486c46593c0824b073c9dd94c503fe07ec2e98099035204929a2c6510b824d149804c2792ba235c61353278cae207499353238e1612fc991825aa9ef53dc6d653a180aa4e828e1c41f238533ae34b8ceaa9fb207432d92450d9e20ea0bec4d90a4a05f489654b983962054a5c54fb908a30c26ecce251c42101c6ec4e9f8f7e1f3c74f54f9833a17caa7bc96512b64bc2a7ac24f228153ce34b85f4a9e306d4a7353d7833a18ec9eb52038d36192490154ef90024752a76c69d0b7a15aaa75c697033a087aa74c8192309539e7348292a9cb06b48e954e3a2064c7208bc65b022d5386125947ea9bf07dc6e9851327c1363614992370e7e3632a6ec8010bfd536e38794d9a6c21d6aa6bc07323214c4e10280e10b3a4c4aa6ac6591191534e03982791cd953463fc87fd2379533e05381fca99b0714219911e8b7716ec1c19124a997195c41f53a78a5a4494270856b02a61462883c6570a3d3aee2ac93a69aa71c7475d462f8dfa354a313d19322d2441c36589908a0f189c30d862f0c424d8417585070eb537a62928de90af953263868790a2ef0f548bb54c7903a196c922883b0e1e50eaa62c0ad2271530e0e681a9236553069b58351181552fe4368c9a9b1b374c96d819300e63632a5ec0cb01f952dea5b8b94a9771d7417581f6a9734e7411554b797761fb45db54b59e7e04d476c515da2ba03aaa59c1d12251416e18f905aa36b1b5c8da54b19c7a11329a9cab526a62aba9b7c26504ce0e128f6c1cd23d94a2e3229356a0bb207444c494b89b21a8c32285dd033a1a5c93c81e50fce22fc462897112962044945923a929f234c4a74dbb8caa092c6dd45038e5a4d8428184d30c9a1d726a8d05d26de354484a505da0c641dc18c905ca23f01fc31d911f017152be15f8edaa1e720c487954ad85960afc82b5261a11a0acc8394fc79f8e498486d43d987b20f541ef906887b341b41ec90c8a9570b9c4a450f3905a43caa54c2e70eb54a262d684b92511529e26c85a12633043498c53f38c124fcc464522d8d2e48b2035c65b1032073c3578241241a19c433a86770c664ba4035823aa94b0904a3f5177887a45dca3454a380621bec27b85ef097e5056a0a8746a9430cf46b746bb8d3a1aeaa4fd1a924d201140df4d658cb6074c40e86a926a209346b28f1b28fe4f8493491a50ce21414387936108260b8c3ad549d816607f2a4dc1bf03f952664c182eea5334a6437a549786ae0fcc1aa52578ca6495aa4ac8831201524e3298819106d237620a88dd22255246312861703f9523e89a9286a91b1a6c89a8e80a9171ffca44c70d0525521e07980f90055469e23983108d8b469c4c845538d8a1b442a982768cfb17942f3867f0d0219f2a42cfa9207e0f8481454838e22134aa40c53b09e612f2a3fc6550d8126be2f78a79135e1fcaa3ec16d020151ee48a82fd0fe14d9e47e915512224d9aa3cc73128e951de17e87f2a8eb01bc156806d0c6551ce79688851e8151c62c985d2a8df006400880b2a5230cd41b950cfa0220ac47f743e387c63edc83d83db20d10f8e1f18fc307b23f421f1c3e307ae433a597c86d165d218e9488863156d51b600c8011015d51ae0c081a4a8d31f7c1dc47098e120f8c01e82748227031447d8113114a2402a33c6ff04e95196203945aa8270acc13a4fc5a74e3f1428c5357883e4d5a950c24526ed49fe2e6927ea3ef092c90648d18c8a47da112c8d10449492e086933d24953c6e126920c9dff3bfc6d6465992b6440c10294128b0717142c140578152196434f84c30e76172402b851903563c6c07892a0a61307ec98481f6a8c70d242bc4885830217bc3ef81a5110a1fd2a30c025002e03fa299c6570ca617621e2c5330b2507e61e291cd031a07e20c3c187042d517e131826505d9517634c8cb6a57b152495e8224a5af18fc34992d70bc1488e1249222a8b7464c48683010d9a0ee28f0c6fd09ee00048f084bca71b098c9c6828ca8b3011ca2bc713051951562f485e3037d514e731882d1d4551463f183c69d770fe475d467b8dfa19ec25e893b11dd50be90e81a312de234c10e50e1a1c250ba2ffc64f0bfd51363bd83109bb7433c83d83d121b5201e4068d03100d114e1f3833108a651341e580211bb541868309071057a4152870d45121c20c847bb5451864e0c8c7af542fa0ee50bc87052d59fd23e842f78fde8e731ce498d4437893610dc5815239833626d290dc95b22064b526f4d23924351a1e0c381b68cd7178c2f3880c8c271d540568de88b07047c34382450ce619dc2c6862f047508c6118822f0c22184c334866b0b0627164e28858a62314942ce810d0d320384102822b0afe235c46d8953115a4c42a27c84f10bd5136009801108a60cc418886e90795512e01786f90a82354e27b84bc936f068c798420d840e26da08bc117041a354aa24c19d248d511e08091f29bf3070c3178df8a88b))))) (q (q (q (ReplayFast.packedGroup 6 0x604314471b879e015438f84d30bd61c6c1f78fa31ff600c40f0818128d6519445a46f78f0203fc7ea82df05fa20e415782e7200a1be416c8feb0e4e3ffc76b84f7006a12dc7fe83130c5e223c805878b105e014437b87471e7a265c264c93b099118be1f983f51f46402c3178a7890730bf416f8ed701fe3f543c0831322b2400438180351072401438994ab0af20a2ca838f3d00a20fd42a08fa3201618bc8cd483985be3b5c07f8fd50626456480084f71ffa0b5c5f2478b9f463b5c7fe81f703c20f8457a462f87ea402c2f783e71ff622047fe42fd85be3b5c07f8fd50f020c4c80c8ff9277601347ff82fd28c64564143900520020fcc27b82d51f463ff40fb81e115ad0bf618980ff1faa3fe47ff82fd229217de38985318f9e4012264c03509ee12fc31785eb0a7206fc010883885fb0abc18980ff1faa1e0480c93bb009a3ffc9e0900b0e020b7c76b8fa3006214c480091752802158c2f584c9079e0f9c7fd8ffd03021f7c0f081a5116a22f4a3282fd1fd61fcc16e8aa68a6300c4157831301fe3f543c09019277601347ff93c120161c042f78531128622547fe81e111023fdc7fd84f707ce4014389932e8a6300c418980ff1faa1e0480c93bb009a3ffc9e0900b0e0229e427b90050e260a3c7fe83cf07ce07844428ffa85bf03fc7ea831306e6401416f87cf1ff10b7e07f8fd506260dcc80286f9008e1e046b78d1905ca1c7438f900b20020b7ca838f3d07ce0fcca8542df82ca409a07fc323063a3fe41938f3d0a623b5c0b280430f020c4c07f80412a22040407d855920060b7c2fb4629880e45da16fc2eb0a1e51ba07fcfdb079e09ac71a8323063a3fe41938f3d0a623b5c0b280430e0a0c4c07d80ff200a0baca3785131dc6400c4a088e928263fac1b487bd201103fe3c094091fb60c7407f8fa307ee41441f48ffb079e09ac71a8705059a20bc13a88e710ee1e2a07fcfdb079e09ac71a831d0a623b5c1938f3d06463fe438287810626064c31488e111d2464c4a080ff2a1e0b3416f84ed063a14c476b87050f021e243e684bd2006142ca8842df85be41128cec0b11f13006407d42df85be3fac3938165008603ec064921f1f1144e620283cca08b05940219027a8de03ea07fc705063a0c8c7fc83271e7a14c476b826b1c6a3f6c1e7862911d225040b280430f020bac07f8ee32612196ca5d4ee3863a14c476b870504d61e04276850f0a263b8c801853b097903fe0218313016e51b4276850f01fe3b8c29c84bc8c530594021827528260abc1668feb200a0cb4032862903a602cc28a81fa9fb70c8c18e8ff90f0250241898b768bef1f34a874531863a0c9c79e83231ff21c143c0826b062601cc01990271dc638d416591391fb63e8c025919d200652042798941208a23a408080fb04ea008429883df037e15a42fb900aa33b012c0b6810101f614e42ae8021037e06dc2f5864f098207fc8e7894103a623a47e4827507a23fea89cc26b1c6a0b2c3c090271dc600cc039831d064e3cf41918ff90e0a502418983cf280e2384474919312825204801816d227212f4260862f09da17ac802919d1f46012c1fb83e901f64c1c7fd80211f1206e402d92db27620b847f5840705294ec691b875ca33b0f3c8cd900b0e1e0fac7fd818128ca3fac8b1c2e123dd44e6189904d8a720402822c13302ae05b47c4900300b64e94a4050278f020c74a259027208a4ec40f08ffc86eb06041ba50458f025024191831d064e3cf4a259027009e00cc0398ff90e0a09aca84827511c2239c43b8e35208a402c1fb9138a08b24340ee904507d23fec82685eb037205fca3283651fd541363ef9162a08b07740dd81b70bd605fc0c48ffb0fbe4674a345027863a0c9c79e804f006601cc1918ff90e0a1e04189904d1f464114a84827511d2224c8138086aa130f3c89c905107be3ff289cc04f0bf21c6c0df81bb039a44e2826c31d064e3cf41918ff90e0a41341e78fdaa09b013c0198313209a09d2a25c2cb1ff941364748893204e021c822c133009e040498385591f1204f4801502780b63e24183c0c9060d3f6e1358fda9fef0234000805b02664c1c7c44fdb9c6a07841ee819300e607dc57d4ee3aa223f7a71acfdb063a3ff2447c313277235a438e9365265e0abc0168055008e223c80c8ee329560b64a2590071f624114a84904d1c6a3fdc12f80c1095a1c9c02e808d111a464c43a8301030210148bf9026a8970c7c7d19001200a3ff47f584f72896078402e951392862254046488f855e0c4c79693bb1e963d1c75a94ab05b21c0c7a48f3b1e8613dc02e81e1011a223c49d87890979541ea838f44a0a3402c18e9050aa23411418e9000a7634ec47d1550fa00a0c748265409a81240eaa86c5eb0fe5542e7d18ffb1ffa4e162f7803b11022632771cee3063e3b5a68cc0471a314bbe374880c95831d1c9c2808c8def0c4c6b4914907e61bdc38c92ee949f2b0407180e5149d2b0652980df158154162a085ef163d4bbe18994ab005e01449778287055e0b64a0a831f209a4114a848ff70e4e01743a38997133224ec44984bd01c6022aa0ad007200a40047f5944b09ee1c9ca0a4b77894211ba530ca6101be038c5bb5503aa0654145545509a09a13dc822550581ca298aa81c0df01c62de2977c31300a2540c97795070e320a2c17390292072) (ReplayFast.packedGroup 6 0x20fa4d8c8190cae4eac41f49aba1120b2483f4997a95a3bc2304c22b130e1824359494b980e30046048b451722081c46e44cf80a6133a49fc19f1dfd24ee102863b289122564d992d2911f00940148217267d221634a9288907301fc92747f7a23a02e23c5d30f093d1c6e127937c8e0321bc61146f78d324c4a348c0811295180e1d792068bef21cc61044c9840a491a228c6072409113634886b2876b0e4c46e42fd87aa51a216fc76d089903fe2ac8e68801b03fc16f831f05fa3ce40068fdf06323f5c18980890fed0bf600682df063e0c6418982fd076a404c7a3902b009a4f048238d07208620bc228904102da13247d585f707ce40840c087df07c21c04301947b0771180e20383651fe117de8158313009a4f04823816d09923eac1f08d07208620bca508edd03ee07841498af8899301349e083f30e351146189831920260c7c7a38d070f9a410a1dac2fd05be0c7c18c80ff06261c7c02a915922920a3c9e082af079e0f9c1da8f3f201e406c7d2900d0e021f7c0c08451202a1f3480b82e905ba3b647f681e100620c0402e888d116a02340d284ed0bd65002228c05506261c7c14783cf22b20abc2ac8e6922ea4b7c9ee94c5202e13b42f58ed9026620bc3f981e10002224c4d843b580aa0c4c38f828f07ce456415793c122920c7c68c82e705b20ed426480891d6a3d0c7a48f4d1e5a3d042288f3a89934124816902320963bac7d68ff308a3101c41781e1030245da1dac31322b20b64173871f1a32015414783e7079e0abc8a487cd1f5e4094770902f1fea0784018830100ba223404385b701190bf600682df06321e041899507206a40448ac82e7207202243e6903685f70784018808c811305b42ac8100801b17dc03987cb05fa0b7c18c80ff0dee3f5c71a8fe3001a07dc0448fd306d21eec7f3408981123e840f0831f1e720c647eb80350e0612dc256805d057e0bec7f084f32a26520217dcfa103c20c4c0b682fb1fb20ed47f492d50c060f8457b43b58e1e04043f1855d100d0bee15f818107a60bea044cfa1063e3ce418c8fd7006a1c0c2568313079e02241f5870f1fb20604228893929023f840b681010a7212f427691631fa60afc17dc25f00ba101c14a88ef0ae621e417d83b488a3055c7c383671fa60afca324089863e3ce418c8fd7096e0c4c96a84c9096e4b541e78fa103c20c7c79c83191fae00d4189893f128622e444a81a5000e2ca43c58602801b03fc37b8e3505be0c647eb85f705fa0c4c5bb83e907ee3fa41e7831306323f5c18f8f3900960c1c7c3805b001a36146c18fd90fbe20e408080fb019e02242ae910f09421144235408980b600d438184b70f023f842b484f3027a520434f8943037222540ee80889073012c01a8703026605b47f084f3290224fc4a18877112a022404581dd087254340dc478b826605b404484f31fc1132601a870329021324260415784be031402d8874801b00d438184ad04be00840bf80fb02ae05b47c38fe1018a016c00694808def17dc01a87cb05fa1c0c16f831f06320c4c3c590171e9240bc02693c1209e1bdc8a483f30db6466415782d91fea20e481283d5080e22140dd91d7036e17ac29c817f0982516c49c48859fea40bc8128407209e0f5403984b71a2a353461484f3209205b408080fb0aba008437c81be9073112c74b46f7862601349e0904f205e00d403984b71f5e07dc0f083e10bde20e481283e720661bda41cc70311091e2e2fb803505fa1c0c16f831f06321e04189871322921e2c9dd8f431e5a52ac0f083cf07ea0f9ca398f4c8f170c4c3899149006a1c0c0268579265e4f0417383cf07ce403c7d2901b201a078444245f78f960bf416f831f06320c4c3c585f71db23ad46838ee08bef0c4c1b98047202e3d2481793c12942059482783f307ce3ebc2fb90248f1703fc76a80ff0f963f8c18982df06323f5c18f8f390f16144c3fbc7d11fc11e2e17590448e37040407d855d004206fc0db86f98c9e473a301c6030d3e040237bcaf922e22bda2fbc5ef007e1c0c18985319102413426044c98a7251f47f042fd85be0c6407f8fdd20220bf417282e705b23b6c81c8fef09ee00d43c4867a85fb1e0407f8fdd2a0e0c4c2bc87cb20710b7e7fe82fd20021c0c16f84ed01fe3f543c08313099217dc8058fff0a620a1c1448051008e1c4c7d18ed71a2a40141f082d703c22b422fbc313111e1c74298828b009a541a264cfff055e0bf4800870305be13b407f8fd50f020c4c29885f7111e52aca5082d92016401476b8feb105e1c9ca0a874729463cf44cb8fa3009a13222fbc0ff1faa0bf4800870305be13b42988781062640647fc93bb0bee4cba317c03f14f114c631783f3007e3e8a17ec0ff1faa0c4c38f82fd1dae0dcc68c853085fb0bf47fe4629911a023217ec0ff1faa0c4c8ac82fd1fd60b6416e85318a623fe217ec0ff1faa0154189871f051e0f3c8ac82af05be13b402e82fd1f4600c40f0808d111a0c047fd83e71ffd0c060c0946485fb03fc7ea83130e3e45247ff42df81fe3f543c0831305be3b5c17e8839055e0b9c16c90051fd63ff437c87270dee400438f805509a60a3c2f583cf0e36402c417862907da3fec20387f70602464c4d5462980aa0c4c38f828f0e36402c41784d322ea1a7c2ff8fa323aa078458c84f920061564a8383e71ff6)) (q (ReplayFast.packedGroup 6 0x11fc3548cff146e1a8c292860b090230a44f682070122235c2cc92d31419182e6b08a3a89572b5c51d84ab002e00a4012801f1b6628dc0eb8a230c1627b4329848318523ff429286a3040e02444e08a4d141a1e9440a88588c17075c511844114661a748a082471bd112ae0eb8a370956288c4ef860f0d52182c11489ca8c17009401482290882085c10485e518523474346860b13a9183e56b8229049e4ddc4e58c2913be183c4eb49cb8ca61aa44e549d793de28f45368a2a8c1f149410486a30172235c46d809112c245b4512460b838a182a255c2090452075c2208a370c1e04345198de913ae07142d3932511b625844569121095537a634e86530d5217940148025042e34744e5c81908fa2a9a307ca330ca61a743078f4713a1183e34e9141049e2752255ca1509b202042c087c7029d113646f89c911b625843d2860f0b01075e0eb89df089a3fec3548cff1419113651b81d7089a16647fd89df1bd2072c32986a90412110425589cb13da28cc88b8a2f0d3a44848c088d711b627544478a290b2a4804456810d072622a442194a7088e1114882814f0f420ecc06080dd00ea3b826f4d00523ee53842e68a0f13da19d4514911725d2236c3ce8de8a00b072c4f6931113a93d1e2e586b898532114526444d83ae11344ef4a47847a3d1a226c44d141f21a45264599803e009400b80291b6511360e789a883af1bbc37986dd0dd61b942268ca103ba2b5c0eb8a3b0ca63ff461441d78d62070c0e39005103221a40eb444d83ba27cc2268ad713da33ac51d444d8172440c4c381c5146e2914320844d146627b467586931dfe28ec91c819329de281a226c5990899075e5238a0f03ae402a80ad01312fd30a650689ed083e30a2809c7e704e52b5e2588017005228b456b8d40a01f0814806d1c92455402e40e9004a01319344008600982b200460a4d218d3634824b6c46512d930563278c14a00b1aa43298dd6a0070ba4a2c5001a8123f727fec81d0d5e075c6eb4ffb8dde3fe637986dd0dd61b946504ff7840a4e6498e4ff588ca17da7f9d39f28ad3dbe7b788311f013fc60b581009fdb25f44814feb80a20fcc1434fe98df613dc3174fe78e3a50f27f1c3291a313f863b28d8a9fbf1d9c3d34fdb925a2d127ecc7e71b193f562de86be9d6b04dc75a494592ae1512458c2070c8a12e4070819d134918561fa8e1882fb1a8c2cb84d90bba1a5425c88b112e218544a9894512c205f27d1c25d0e52264a7c3cee90576415a7a3c1cf243537a64b092f0984b107c2108aec9847136498a4c1f856642ba60cc1c7075e46ba60ac1b30c01303e0d994ee972320048c549c7815a271a308c10d07264c443088de8968b25442a4494b82023d1a380c0810c86071427f88311f0d05f69f8807302f917de2fb88610e0230922fbc5f71846252c23f8fd48bef308c2fb8b9095df1f9c98b4a7b821a52e22fbcc1f182a252c60f886918162d141028fa30bee194c34e91211aea1ae4a7a8c0f0b2a29ec5778c191faf13643d2931895df07145774fd38102043427f89bb0e7e20fc4088665a73a22cc33293249f47252c2fb8c1510d21a7478d8c0a983f17dc7d18fd318162d1434c8a7b29ea093c7eb869b250a4ddc2e285f7250a16544a58c1f181e306425c86371b1a45b43f392c29faf2d142fb94f5049e1a6c94293770b8a2bbc60f8c0f14da30627e9c86912953e8e5a28fa3038a08147e988d726393f4e4658da09f4704cc4a58fa31fa621a46058aef0bee17042ca824d29be064c5a28c19040a53549084fd3929617dc93b92851fa609347eac86918153f4e128849b04853e8e60781330a7204045a280e11f453eae08391049f47252c4348c0b15de14e42fb824d1ac2133c7a384b9183d3e8632291e88e03215c4a584810e02302a7c3c10d038a16dc91488d0899f133c94e81f69e9b07149194f498d3a3c6a604c5a109fd301e2e294e098034e7c9b249fd8d2e485a4fdc69901c208149a7911292972d146128c01238a17dc3298c150d3a44846ba86b90b2a172c60c8c0f09b21234604820713f617dc1398653103220fc4fe8c0b14f60e4c60c849709262e44603894b021a1fec3c5820f083a21344c18bc28e73452c39c408f8c6e12e42cb84d9011d30068e28f49184a14e46058c010fa61274246879708d6435a600c5f704e61a6453d8c0111ca123460f87e70a7217dc604846b040e25fc577824b26ee303c98584b9206930062fb8c0b04e6194c40c883f0e1e19ac2468497180217dc3548b912472252c57781d31b76538428294d89e93471461285390266038460583931e9217dc1398653103220fc38781011e9a1fec4fd89fd0a721e5c099810101c212348de846b1ef21eec7bb4f4d88de20343f092e906da3d7a7a4c5f704e60404400879708de3ddc7af87bb06da3de279fc19d010236b499093bc9e7b04cca234f3b840a25fa79cc015281a3a02796d2771a821c44284875a9dff08142f088ed04593bae28985d8924f20544229243124e2162771d1a508253b86a4a83029dbb0fd49dc45f78bee4d2276cd1c703c93b5e20c912e9a1334241fe4ed5808a4ada1f2c7ed08360f922fbc5f70902302a71ac693040a4bb48894d85883e34526a6d37912bd34560e38c29a3ce30868e391f496ef09249734ad7900206da553c01f0052076c6eb4a798c9a) (q (ReplayFast.packedGroup 6 0x1c2c2f782751c3e239c3878923087a202a57bc3f115a237fc1628d63007a0f7c709946711ce248c6ff8ae39c2620c6418849d087d2b46016870986ca3752290d06505971f3c70b408987e2358c1ef802d1baa09942f385e50bc6189430b8073059607840fe8ad115ee022470f87090bde23a470588930a421cc417087111bfe2be437a8bff1a260504190800115c613b43c68f1697ff37fc1358e1706460d545714af98bc6013ca4180ff09da1dfe70781470001148670f86230c2e384c41e882f15f102261ef861707e2189403981fd1ac607841658ad1007a00b46ea826b20ca385ca0388e911261484689877f1a7e016c0468087027a04ec7078dff06860b840448e1309ee382a3bfc07304ca1a0433f83810efe0d9c2f385e50bc60bdca1590548a430f7c16590651c2e501c474889307e2358c0f0802d1baa09ac06c83270b5217dc2908d3e87e30f7c2f185e92112344c01c81bf0376011402981dd19ca382c165870b04ea23a444985a91a7e2ffc83283f11c3d2ffe70583df1a2600b46ea826b0cfe19c470b8571064e15045ff852186ce0d521f8c3df0bc606ec0ee86250c2e17a40df804503fe339416580531c161c2c8448d13007209d447389230a4223a4449889d07e211ba290c49b105a10fa1f8c5a91a7e178c18983451bfe05040438001000a13cc0748e0f097242ba1efc3cf07ba0f7c1e88d631c3e380c6e38e13059a422468985e90a420fc4705905319c942260259454a0a7419470b8dc71c2613dc19390529b8f1c3c335402d852200b41e783d12186371c704844b1c0500b601684071c06179c20285e9079a112c704402d805a23848c982b3052e0a54394805f1c360e0c69f43f18bc617a402283f1037d10f6413843ca043178c8cd85ef0a7a2abc0b88e0e81db178c2f480452111030e70785e301ce03b405e80c30a82408469f90af82c22aba016c02d0566178c38587050dfe382c70b8e131212344c9f283130f2e40bc2ab8e1b0f8a383a016d413005a00cc01e8ce51ac642bc6c450c3879e0f44a128e02a183010c2f285e901924f7a857c5e30bd242260f981b8a107178c2f493e8a0ff35c40f08cf0a0e333840f08d5ea0bf359c0f08ce89ebb0c044464f55a1723d7c18f90949e9f3d3c1908325062e417a7a7cf4f1eaa0c547ae4f4f86320c8c7a74dc986420c946e450658e2a19aa830c7e308253f4631b91fe9f8f21a46674d7d9f8e35f47db83df1fa1376e64184b919290f661ec8ddaa0b3311c4378c34a0ab1c3c40550538a820102828c69d27b534363b38d0ca09f1d9c0608d0d99aa45ec181445b88b63432826cf7920f20c9c87a504b831206e2824cf9b213a42343619072a08f411c86187cb218d411e3dd87c1218134e61c58d38a08b1a5c91c467b806a19ea811c03523c1096e26c90228083010412d45a9805e16a2047c695011d245e322891685430264150504380824c8a820c63b29f140ce324948c9b8f17a46e350198e164062786c3191e191e6e19a879a86eb0f6c1ba502f8eda474275dc1591d7540b631d94f28c5f1c1c31750278d26517269ecd3d03ad341e19f8d068ba30d342e8453781aa14da791c69f1e45350e6a181d69c030e8c700495987162562812c6a322c9408e31b93629b8f18946e350218d2a4cc280dc69b247d406602084c091db23b46d0501788f20cb2805c81b0e624f825a7c6d70dc6206c3a58a7994f22032305c6930c152bf657e819d169d4016870835b0bed3ff60f0808c93431d944a089a084b71c2c9c4825a9e1b031466b4d29a0e20b0c82a44cb8d3e132a60fc5d31a52175a4d5c9ab183e418415c82c120c926ae78689ab058a0b348414f0da0aa414c1699058983f0ac415b8c1e9e173c2c3dd8f0c9f4f1b6497749b984f21d6a32fc39727c501e60748079229913260df802b03a226e2228c3af0412072c20c92390992197c2284f478d2e03740d0821e9dc309e48a24e33839622cc46c9116922f168448b4d3981be0532507d1cf07f217f2048d2f112ba254c34c85250d4612e4a7b8091043215120ebc1d708e6283a614c24f26ed283e5078a2283af075c5094a0f83ae283c50945f58c761a5c46b9137202617d2507c48d141d2f66102822e84e3205413891169477195c28e4a378e8a48ea304c69f1a0518160ce93568b4b1a4c10285a5021a181499e86088cdf093c8a341d783ae19bc52449d7849e4dd2410c693242d19be61481d7146e2f6433789ed09622084516914724ee064c4ef8247049e165432389f313aa07149888917146644845144821802e00a40dc88610dde1b744ef8a4d100a28ec3238483033a27cc410824f13aa44fc4eb882d26b520867da882d1f4d19be37786e50dba093432a8d611e36201434e866f10c227b451989f3149a208450681cb262227548198d390ead209607094ea8cdf19bc241847b104937a60e2911e853f0e94055829e847b08f40e7920a9a3b36845194c2983ae30a45114825839e2092614c86f149128f65168d691a8128ae0408a2b0cae2852515c4b1096601cc040943f142928964ef8081145127be40085fa889b043442285a70899275e1048e32939712c437786dd07f6201a4e0d3b70bed183e37586dd0f25182e976931c8b33029c054875a895712ac52241d783ae3fea255c69313d9075e0eb8a2309563c6c34e8a330956) (ReplayFast.packedGroup 6 0x2346ff83e924ea0d2c16543e9811a37fc6728141010e00c470980051b5638241c48d6303c2185c31281fd05a21884705851d204613dc2a08af51c2e0f848328e1e810f00c47098ce5000a36ac70483891ac6078430b862503fa02346ff82d10bc6188431183f51c3e20f44178b2715ba17bc13c8e0b15da3c748b781df0a3e344c2ab83251c2d00c667280051b5638241c48d6303c2185c31281fd011a37fc16882630cfe179c2f285e30ce21c4c0188d13010e0b743988adb0dea0fa41fa8e1f0bde382c78e916f22b214243c6856e87d3344c70480051b5619fc33889490b120d2c70585711c2e150456c43898bc617a402883f3037d021e6ea805d005e02346ff814105a238240f08087111a0e241ef8e0307a60c021efc5e70bd2112c1e54389811a37fc1688e09000a36ac1e783e70602380a018c0051b561c4c672808d1bfe0b4470486230c4a185c026834928c60a3c8a482dd079e0f9c6b181fd1baa104c701803103c20c0402e8407111a24845728087071210ea1cac73106fe19f21c0c2790bed0a6e0ad80d684eb178c2f486250c2e526a0efc5e30c42185c28e851f0ab23c72061c5e30bd25012046c0051b56077c0028dab011a030c76e8e088187030c67280051b5602346b48d6300620abc16c82e71baa3814709805d0e4e09d470584f71ffa22348c9829b080a101c8bf8e0284eb01740028dab1ad2358c01885e322de49d427683cf07de3ff47ae8e02811b030c0028dab0c46185c70f827507020abc16c82e71baa3814709883d0df620bc046871f22923822046ce130e4e339402e80051b56188430b8e0b0a3a00d427b8747132a26648c988930536023420c8407186e0fb47014381800a36ac0288e1f19ca1884311861722b20a2c7058e050e26384c41e851d105e0b5c21e42759c0a030c6728d63006200146d585e30c4a185c0f081fd04ea0abc16c82e71baa384c02e87270df620bca518e0b22de13b45604275818633940f080051b56178c8ac8e0b0bde2b6c15f8708818700146d582e5018609d47f58e0884eb00140ef8daa818700146d580c303bf0cf470440c39ac638140028dab05ca178c31186171a320dcc8ac871d1c26382c70f883d0bde20bc5f982c10e1102fe393921e805b1cac01640898bc6030a034c5ef0a82304201ec4f70cf5001670280051c1100b62f385e50e1a4caa004c3510bed00165688d891bfe0b141ef802d1baa178c002800900ca03b402181631ac600f403483130646040470b85390abe24247078e0b0e1609d44748941097a13b427880b305c6384a034c163005a37540218065058a178c03480891c260b8c9ec8bc30166382c1a785130082385c29d8e0e811302243ed8e0e811302fc165406981da358c01e83df058a09bc4738923005a3754032804302c613b405980b105c607745714009800a37fc16283df0bc6339403480091c260224061c4ed09ee13e470592f91c1d022601983df058a09bc4748893005a37543e180891c360e0469f40698066178c18983231c2e242405f8e0b1c1e1c2c279827511d2250444984bd011214e469f8155020100266728033058a0f7c0168dd504ca17942f4826f11d225044498009011234fc03480c90056012c6b180c303c21dfa061c5e50bd2099403480c90056012c6b18731017e385c3828ebb0702382c33e84bf0e1e17bc70f408980b604ec045400999ca00cc1ef82c504de23a4449802d1baa178c27680091ac6420c02581dd2906382c2798e0f017e385c3df8e1b0702115c69f400999ca00cc1ef82c504de23a4449802d1baa022413286250c2e064c0f081fd15f2382c2798e0f001204ec69f83811c3602fc3df8e16817f0d3c2af8ff0801313cc707816b0bca178c2f48087155e294402d84b908ca34fc529825101f2048a002cdff058a02241ef802d1baa178c6898039064209bc47088e911c6243444e8893120e0fc42908ce502820e5427680091c161c44a4184cd00a614e46b180e903c200140434009805a3754398803907be09bc47488931282227447388771172238448680890e1600240f08087000a001c07484b90349002627984ed19a6176c6b180c307ee0fa470f8e030fbe00243f9898d104e467c70b400989de13d42f684b901d2001400480bf010e51a411081df0812253a1cac1410002022c0f080071ac60fdc1f48e1f1c0651a420f83948a431cc46ff8d13064209ac2f182e327b22f0c70583550e1a1d6c2768513008214f470743f19a2600e41ef8dff058a0c8413788e71246384c4188e131bfe0b14044826b0bc617a431086230c2e07741f88ce505ee07846b183f70372387c41e8053105e382c28e843d89ee2f8a1f8c1dd1a2600b46ea82650d0619fc2f285e30bd2019421e83f11c16012401580d702b64ae4557850b028a383a1f8cd13058a0c840168dd50bc6410c2788e0f02e22abc09b83f11a7d10f60768d63033a00e41ef82c5064209bc474889d111234fc0168dd507e31f0c1c08e1a81130f7c0168dd50bc6188c30b83f11ac60224672843d15a237fc1628af71c26148470f883d105e31040ce8b4a8a430fc46b1843d15a237fc16283df005a37540448ce515ee14847094b3986aa17da57bc5e305c62f1c0ce8b38887b022467283f11ac600f41ef802d1baa179c2f18ad11bfe0b1457b82e327b20cb45e38e0b080a)))) (q (q (ReplayFast.packedGroup 6 0x178c56d8bd103c2101c67640778e260a2c0288cd91ada35fc6b8876707ce35ac3ef83651abe017420382bf1f4623dc14a40698062021c3f384b70e2601a403b828b17860144044808d0bde33646b682bf06ca357a046c6170c4a07f42f1862115d20234677808500fe30346c88aaf02ea1462046c6170c4a07f42f18ae90c4610e441d8c1c8113185c31281fd0bc638946b3905f22ad01de1a583411c5101a6043803100d2036433884b70cfe15c400285e30c4a185c04481fd00ee02347128e3720be5412046c33d01190226043803100d20fcc0ef4077811235ea034c71304c6189430b828b178601440fe806900ee35b46b382bf1abe0e2639883690cf901de06c8671096e19fc2b885e30bde2ba460881e10a82399a034c0d90ce212dc33f85710bc633f40348cd88063021c25b80d90e26001433f85e30ce20e1c18b80770ae20e241ca8cfd0a8200c41458c1100a217bc66c403199fa150406c803b000a03041ab949707ce33640188cec872b03640028317070e178c312861702820e541ab949707ce07f41f482d1087635ec2f781e115b510ee18b803b01821504074889707e345a466b43e9807603047338d6d1c861504018c5ef00610e5606c8671096e19fc2b885e305162f0c02882d11ada01a47334389800a09e4045c3170bed01de0028317010e1c1c25680c104c6178c3128617005a01dc15782dd04f2022c1c481930bde07f457481e120e2340466d87291a66090c47e841f11e20a5a1c4c2dd055e001418b80c107120fcc6bf8cd91a1a357a1c4c2dd055e001418b80c11cfe1d9c69989030712336467083ed1f461f7c6764389862e03046868de2811733bc7358d0d1bbd01de131802d000a0c5c0438077059639640438005062e098c01680770596022c1f68d708117021c131802d000a01dc18b82cb071233c40a0803b01820f3c73f8e471a6634343ef88fd1bc624444488731134e46fc276808a8713098c01683170e0e03041e7871305a20ae46808cd919c234cc1f6873111fa33b43ac89ad0fbe209c3f842cb87e60d2c6b68cd905a22f0a03bc317007612b406085e30c4a185c0c985ef03fa0b2c1f3834b15d22f0c03b82d10866090c66d407784be33bc7218e6b00ee0604a4a8d328597064c30b862503fa178c72c8cf120fe0b4456d4087800a098c1b982e90626021c165802d07120e5429c853d07d239d21cac0c1233624e48b48d331cfd0e2616580870e0e12b41c4853d06e60c4c17487e7000a030412f83950ece34cc47e8d711cea0fb42898e47237e1f7c391898e87d3144c72f91be87bf00ac1be80d6872b098c01682e90c46185c74a883b1d5d0e261658373010e0ba401d80050182098c01683130e0e12b4389825f1ae239fc1f687671c8e0c0c3ef88fd127a263c25e872309da1d6a165c08706e60ba40efc005011b39ec044c54106261c1c3f3803b0c46185c4d084bd09da20ec3ae408785d20dcc25b80d90cfe178c338833d07e60f9c1a584650ae202240438e431ca235ac6ee8e210a8217bc15c8be8810f188c31280890826036433884b70cfe15c417480870bde35b46b38d7b0a82357c15c8407179d022638982630729021e06c8671096e19fc2b8837306260ba401d80050182178c0438be9190e00c41c78d66810f0ba42f186230c4a14f42a08e371d26399c2898087082637cc15c840717a1021e174871323dd00c6383919b127222048b48cd71ccd00162f180051b563824018808706e6400c9ec834906960fd41f983e71c16344c70b8e1f1c0a358c70187072709021e0028dab1c1200c41658e1f03be021c70580891a2600ec70986fd1c0a02341c483f307ce358c70185ef110240846c4408d800a36ac70482cb1c3e384c702882f011a37fc16986170c4620f40448d13010e382c33f86710e32385c2b883250a822fac13e8c12871300146d58e0900620b2c70f8e131c0a20bc30b8623107a022468980871c16011c33f8671051e0d2c70b857107be150470183d518750b2e2f385e30c46185c38e83f50711077e0028dab0bce178c31186170596077c70f83e18e3a0e2641f880a83bf021c70580311b1203b46b185ef0fce0b2c70985e30c46185c702883d03bd0b2e0188e09011a37fc0448d131b1203b46b180871c1600ec70986fd000a36ac2f186230c2e0fd41f38e1f1c0a20f470185ef05a620bc4408bf3233609e40718c1c8113384c0438e0b0dfa00146d58031008e38241a493c11c3e0b2c1f983e7011238146b18e03026617bc01f8530859700146d58031008e38241a493c11c3e021c7058e130bc6188c30b90891ac6381441e85ef03bf0f844178c40811300146d58031008e38241a493c11c3e384c0438e0b0dfa178c1e783f307ce38146b18e03105e17bc01f87df155e26bc0b384f11c1d021e70980051b5600c40238e09011a37fc13185e30c46189430b916f0e3e142c707808906924304997828b278234fc1f382db0156387c41e813f010d02262f180051b5645bc018850b1c1e1c7c78e8e13008e38240468dff0cfe188c31286710c2e344c2b78145069649d414593c107ce0b6c0558e1f107a021e7028e03082637544178407150500c67028ce51c1200146d586250c2e0e246b181fd03c200c470980870596344c026834903be02249e08af507c2387a165c0870062384c0028dab1c12) (ReplayFast.packedGroup 6 0x39547238d3311fa455472180891b620b2c1fa8e5704ca1cc416e8713006219f4724834b22b10b2e3e18e4e80ef0d5c2fb400b80ee002c13583ad062e030417c838701b20f3c6b68401011223848c991691a6635fc1ef8d5f04ca0c1203bc00b00720c5c060825f079e060403b82cb1a6623f44809155122209bc13b82af05920ac436386c90772220c20280591bbe0bc473142cb80ee002c1658e6b067a0e0c6a3433d867a0e561588dde867b0c5c1e786c31bbd0b2e1658077801600e413583ad062e03041e785e70bca178c31186170112100447088e9232645a444e8d3300ee099466b83030ec20dfc7528715100a1bd4398883e860b1cdc59c808d8bce1794996407781820c5c6998cd706061b2c1828df71be61c5403b8137070634ea03bc317018203a429c93da80170f3c046800b1ab6060403b8da7080e0fa445d83b90da21b346c5917b060901de0058d5b006e02341d6840100ee0c5c06083cf0bc60dfc6e68d3311fa240444888b7113a0cf466e814105a2078400080e928d613b429c84b9261636f219ec037062e03046998901113a360c13287e708860be406c86830cfe17942f185e900ca0df406b8d37005604dc444804901d236f429c853d1b8205c4557821312fe029452b400b80160e5419e837f1cfd0cf60058395079e0fd41dd837f026e0c5c06085e31afe3ab401b87df067a0c0c47e8901135a227407485391e3a3a3438385ef0fe90cf63b2833d1d490eee005839506fa0dfc6aa43b79cee1f3c73d4395811a0eb431186250826002c1e783950572101c1db83bb07d222eca34800703020a546bd88ef22f23f821f4c8f311fe0f7e18286cb1b150eee1db84070572098c03b8443062e0be41c380d9079e1a0c33f85e50bc617a431083bb07be0fd41ab8b431786300c4bf827f07062b9406b82a100550f7e2038d811d5206047f088fd122223c41dc86cd06090ede2038263075a0c5c1e785e70bca1c641db83bb0eda1bd4391830511de15cc8bc8d8b0da20ee40c08d7107ea36021ddce7f07ea3ab21dbc2630fce0ffc1a583b7005a0dcc6bf94911a02078457243b78fce188c30b883d180a20bca294395862e021c6f1839505f2178c3ea87cf1bd637bc0188de70a1245ba005c08d062e030469988fd11e2002c1db8de3067a1efc6f943b78572101c3948296860b0ae4203829685fb0a143ce826305f21884311873d05fa0d2c33e400b81820c5c69989010f3a002c1428283060a1cc417e834b0f861efc74d430584c6030417c825f01b21a0c33f85e70bca178c2f486f50cfa1e341a5917d1ae239cc01b8181095a220c02c83de8017002c06083171a66240447e876705f22f0c8ac82d305a20c141b98cf119ea0fd40348d04860b030412f83cf1af239dc743803703020fd41828ea280170b7413c82db2922002c1fa82fd8f8639da005c317018234cc1db88fd0ece097c3118617107a309400587c31d45002e48887df05fa002c0c08d790df61c921dbc5e304861f0c6cf408d862e030412f83cf011a36d416587671a6623f44808d6d1cb200dc0c083f51cde0e041828e5d22b20d2c1bac7bf1ccd0c163ef8911095a1c1c441898f0e46269a165c37f1cd5077e340927c811b36d403b8441075a0c5c06086230c4a39642098ddf011a335c19e8e66811b396418b80c111fa240447888a51b22128c046849903be39ac9fa8cef0f861efc7318e6706960dca0efc2630bce17948de8111850a17da046c2290472351c09b805f022101de18b80c100ee077c6da8d6d1cb20fd40468e6e83bf01dc18b80c1079e00e40ef81811ad9077e2a99367060901ee14185f680ef0c5c06083cf00ee077c4708089059601ec1ba8913080e0dfc04343959be60cf61a585f685970f3c18b80c100ee077c47080891ae2356c1fa807b1b020edc1bf8d5e83bf45a417f407780ee0c5c06083cf1afe39fc0c081df1b9a02244709169121a0c1436883ba83bf0c5c06083f51d5a02361ba807b917623fc17f4077862e030417c80d9079e19fc2f186711a6623f48b491551222241424e807b00ee35c40448d5b07ea360401883b71ae6357c78e916f27b2142416e82cb0add022601c82c504dd01de4889155062e030412f83cf006e06041ba89130776101420386c70da609dc43e805900ee0abc17880879bc637ec1fa8da680ef460c03b8d3706fa369a03dc317018234cc3e188fd122245541e7807b1af239dc751803703020fd41dd8dc50d8e0b14885407b86ea1f0c6bc407780ee0b7413c827f1bc64f046fd407797860bc41418de30c2a37ea034c713010e00c403482e705ba09e403b91491c5101de71285e30c46189430b81fd1c52359c82f83e70bde37642098b0080d300c404387e7000a0304389825f0c46185c03483130516014403d80770e562f6a03dc6170c4a07f4383803b095a0f3c2f18ce91c4a38a46b381e107ce17bc56d8e2103022204a35862f116a01ec43a40778c2e18943898313051601440fe8707007612dc25680c101b20f3c33f85e30ce201dc2f7808907ce396483f8ac301be03946c98aaf26962c7a044c6170c4a1c4c145805103fa178c3118365082602246ef90711bba396ca3587df28ee22f2044c25f011233bc7358e4300ba1d9c39487df03024a02044c25f01120afc6808ced0ece1ca43ef8181080e264c48a82fc8113)) (q (ReplayFast.packedGroup 6 0x3182137c49316ba09bc24b8b3684df213c5b083af108608242228895125509ae425884d0d021ab40e9865b248a26c44c1936129f9086e77e82c3216d02fe32d91ea806f0ebc864403180621efc3ea8e9480633a943e48e928003000401887c71cfd000601b8001000a02fc3e980310f8e3a9201bc037000200141898dc904361c34615421b806e00c41908dcd0f863712073c05f11e9022e1928e7a80d301a474d40419af63aa42f78e88806f010401b803101163792034cea9105e399a020c069006f01040188001000a03641e7867f0bce18943388617011602242b8821b0662114c1fa837303fa00dc1928bc305ba039c3df8d7e81cf188c312841304d633d47248e5d01ce379a135c5e30a82304457385ef0696078468240378c2e18940fe80d90112178c6bd8cfd1d1239447548e67006e17bc0f0946b15b622d416e83011be5086e04580311cf608663df8e7e81cf07842038ae481170004043c79b000901060008005010e022c04a8040817f0ce42fb404180820ac415c8db48117010415c803106ea39aa043c04105720c94733831300820aec15882b9055e36d49e18cee808301041578001000a179c6af808b04d602fc189832522b2378c0438df31bce114c3b987191bba26fc6ef40bf808202fc6f980310f7e37da05fc08b0002001404ac3350bed022e0208da7058a377a044c67f0bc619c478e916f0a1215ba03bc2670bce17943b987190de901a60188e9e808300041b8800480730af405f403180020de4002400b8bce179499b400785de26ac5e1400180d20004003800b079e00c41f38039008201dc134802d07ce02243ec8dc4811309a401683e7062e03041c383cf0bce17a404482c511c223a48c99169113a0bfc18184410d961da43b583cd080a0a5c7fa808b067a0bbc5ef408b8bb60e4c073821b043211144958975067a334203bc00100620f9c18b82f9070e036459c4041862e356c04488e122d201047f08d7a808309a40204031800209a4003831705f20e1c06c803100ee010601687d91af100c602080d900d200c40008269000e0be41c383ef011609e41ab802d0c2e188c41e85e31d06025473b8e73105e0b4c9e740958bc63c748b785570a120eda034c001012a09bc134800705f20e1c06c808b00d20d5a137c3e71b69025618b85f704d60004134800705f20e1c06c835500d300b43ec8e6280830c5c17c80408063000418b82f9070e036401883e700d22ce201cc039006e356a034c00100620fac1f38269000e0c5c06082f901b20f3c33f85e70bca178c31186710c2e1db4016883d04de00dc1658e911b82398474c827705924db441788e911d622744a0897b1b3602540a08cf705363a1438b806900921bd4094872309da1d1a14dd19b0bde03845be40959d2200dc06c86830cfe17942f185e901d214e40348e850bde3fa45578bf319ee0a6c04a40698bc6188430b8068859709a401683170182178c3108617028a1f6c6e28e63011223a444e80e90a7214f40348e8684ef1bfc37d8dd084df35dc3ed8d7880d345f497b80490a3d00c618b82f9070e036403b80311ce901061c380d9001100c6000800704d200b43ed8e768003001c0058d6b1c8e00dc18b80c105f200046d8806911d22274018888901d6039c6a28539026605140a08e4d19da161c2e985130fb2393a018c317006e0be406080011b6201a4474889d0bc6188430b8031008239340a280e90a7214fc728917d25ee0054024802d0a3d01a61e780891c85010601882f901820c5c00080d9008201a438b93da80d30be41c38b3880830c5c17c838701b2155c59c403184320be40608317000236c401b80d9079e19fc2f385e30ce23924385827711c2239c4748923113a250444980311cae390c162826f12fe01a402080e909da04cc0a281371c9a35142c385d30ae21c54402849d27d901a629c854100d109be80c898d0a7201a6728871527b500c62568d8f006e178c2f7919b01c214f45578e4d02e205846768d45058e055c0ca85a88003178c311861707ea390c72b80011c9201a42f7883d1c9e0b4c4178bf304f23072000c0370bc63c748b7853909da00c4074889b112209bc67682d103c20002137c5e327b2142c72787db1c9900c60a281411c9a142c676400780160c5c06083cf0bc61894165826f00620f9c1fa8e551ad637747218e570ece34cc01b8729057223f468686c511e222dc6768d4527fa001c6c784a302b608e412881dd034a17bc724916f27b24b7417e8bc28063002c01887c71ca900c613782cb07de0c5c06082f90bc6378c73f8e831cb20ae41828d0d1cee33c401893d91ce50d2e73785ef1cb909be165800b062e0be41c380d9079e0d2c137800886970c5c0608e551bba36c469982b1077d09be18b80c1079e179c2f4826f1b9a36d46d38d3305721ca447e88f1052e101422583cc84df0c5c01c834b11c202241ca826e86970c5c06085e70bd2464c8b48d331cd637dc1628d8b05fe1b2c2209139052d0b2e00582cb062e03041e7834b07720f7c1f58ead1cde0eec6e843df862e030473f8e591b720eee699916b01110ee61f783e71d050d2e00582cb04ca0be42f385e50bc61f641a583e71cee1cc416e8713006219f437a8e731e3a1e348ac434b80161f9c1658403067b179c2f4844b08210c163e18e7e85970c5c06082f9079e) (q (ReplayFast.packedGroup 6 0x241623b88f491ff1e34186835691eb219c66448f38ab20d6a380c5a10e0123ae5c681e891cf30cc9a081e69187043494192508d8b1b145fc48bda1de41d41938f7491770adc77748b986b60d449f58e64916b22944018e7d1cd922968ba8a0e913b1a6c324930d085a15da44dc645010a28da44bc5370d15225600a801d0cb6195c0584893945a22462ac927691130134a2b48819e623f3418f8fbc862b0c54839487784924baa42ec1630951216e18b909e862b427418a90b490733f747ff83152021162e25984b50b16075a3dcc7b90bed20c630d91b890172d545a98b57011e2d623fac0cd234d1fce34a8fd0804f005401381b91be11fc610281c5184253aa3f2d0bd1ef60c5c85247c9a1563efc1e990a88f733d543dc87c9062e3dda3e4d0a10f730c9418c8f5a88a3066c228477fa02e104a3b5c0cd0c311da60d18697226648723acc5ab0972151a2f6cf4f0bd91d1e60091ce8bdb17b43a3832720b51d1e7a8831d1eb11cde056875505ed1c9e4228209271602e2392c021002603ea391c01127591c26104925f25a51c1638e932e8dff0e1c0a3813b1e55062e00d818b26351bf62218687268d1bee23085f68da72064a6546d1887224ea366c1c50c82182a0fdc1fb039a36da365c081170d1b2641985048d8f3ec47d987b91f5d1b163a08be48d43451c0df453d8d8a14f48f191a50d4114f629e86c5a052407c1e883d507a640fc7ee8d531f511a868148fdd07ba3ea229ec6a1290a456c009853c8d43014474b86db051919ee4308bf88c7f16e471a409f8492027c0fb463d83a2373a317c68510ba164a30fc69f0c9a473a300c8ed222d134626886008c2b0f1ca2887e5246d18360ce88c323e9181e3298d748bdb3d3c833909706363d8a2f0c7390825177e49b935e8bb706ec82583fc8b1f2cec21a8b5a8afb188c89e91dc8aef3504933918a8ae709046794553a26236b229ec3ef1c3114c6381803b097914862908ad515a62b72290c521179a109c5ee4521883e2b4c5e944f98e320d0468c8557068245bc8ac82e70a3d13de0068f4b200e0c6c7f244f18c9a18ca277c7132951133632b8518897f200c8e943558b8a3842003c355000d12ee81d87bb2079115e0cd842f1071114e07b856e889742a43e390cc8663354c198444380224a9a21ec2f901b20c6ca0894c0887752fc64b43e98c9a10b43fe88368673106401b43018f6a4d1217fc431033e1fb47e5426b8c3e0ce490c419584d606542408b6e84d7125c1f482ff032a0c0421d8481087a288c50f884f18da210c135830518a510f6180819505fe0fa421d8481109e31b44218c9b1b46104221dc675175a3c6c5dc4301832a0c042408bac885b1c4438791ce8603120410286930d420fa442e82ff032a212c4278685108619d46368a1f14460c14629826b193618fc9078c950602064c2f092d71dfe23242ca860d220624b45ec8577020e163c64844059dae2e621f4c481080a0bfc1f48195109e31b40cd8bad08a210462498c52880b0fa417f8195109e120c2348495109e31b442583c718a650dc01b4401892a314a1f4c2ff032a2c541f48483159d0fa64278b09108611f41828b0487cf372c50543df896226a40f68d02877f21b463143bb90da2eea1dcc2070d324094464921283cf10c40f3439590da31ea1a5c24903a6482a17fc195090230d2137c63d0b66182a0ccc86d188d0656137819510e631120cac26f05fe29f433a8195048a45041a5419584de0bfc53e884f18622d344218675172a1a9c1038a05140247dc93f8afb187233ac05c8c4311ae236c93b88cb2402254c4b085950b9617142238c3d187e1a6429292f109b21e8c8e5822312e615f425d8767032a066405e85df021e4a0217fc26f10e631141a5826f169a213c6188207092e2e542498c2f222e235c4658da1187a236c456885b1406281c24d884b109a19d48a091210ca630e46ba85b7187e04341c68bcb13060bfa1bac1351de10d2e24d9058867b2064329827306731c3c41f43358d5a372c67f826a8603193c8d642fda4fe0942137c26f109e126c234884b09260bf4814842b270e0f1c80f42fd909e126c2348497060209bc42e84931032212c42686890d0219d4356825504a20bfc32982730d722a9c387817502d6172c0b0880d23124dbc4c18ff3200909be137884b109e124c1e3426f8602196c40c884f093611a419a826f2052124c20a883f14160ce45ea426f909e09bc24b8301066a196c40c849b08d220fc32d8819109619d417e82630e260ce47f9880d246d0ce6425884d109e124c4c18a13141a105401b42fd8cb6077440c88271096213433a86ad0672124c17e8205067a07cc0f68dd71306099450582ed070e237219ec3d92162272c20a8a0b13050ce61ec870f0cb61a0435689f913ee4764135936117aa07b420a90b0866b0c0432d84971032213c24d846910961a2434286810cea0abc214902909260bfc91b870f101a3fcc858906d03e607b4782912b056a01bc84343318b121c744034301892e09bc427849b08d2210c180886f18f6124c6318305a36e445a180cbbb085a213c5d0884b09260f1c01b8b9885ff20fc9f0865304a90bf64f889f317762b3c4c193e085970d44162d36b0bed0b0e1a98d510bed0a6e38c87151af909f613e835106a61e3c07e42979b3a181c60c427790e6) (ReplayFast.packedGroup 6 0x27163e890b48f0b126c23483931032065442f849307060db43da8f930f0a043461f8cdf18b91e165d08b950f0a2e622efc0db09be123424d834508d2271440c819510be124c1b687ab0bbe28bc12590110fb21f4c81c94c92075271640c8345032a217c03587b514ce2e545da8a2f0496068c5d8937704b62eba308c1a304b5177e53e8cdf15090d162cc848d068a271227fc5950b4e46046594345872609cc3fd865b067a01ac24d869709260d1410285df25d213fc00e80231416243c88b819311ae440c6f888cb125e11ac6d0849f146210746ba89f702620e5c9b744ff8cb619d435c8595109a1a0440c883f0e7e09cc3fd87e7067a1ab43088a0d23b2260c4d8936117aa31540e180830c6e13fc4428c5d1aea3162308c2050d4e196c88b81cb11ae236488188cb240224bc30881d71aea3472308c84d1086206432d883f04e61fec4c189b10bba368424f841d17da2f5c5f28d75088a18dc5f88409272d177e102879d0f6a272c5058a350396169c30894a714624484513434589260e4c40c865b107e0cf435689f117422e644f989cb040e4ba433a8681109a47644d8914113064d845d78b8903e2107404185df1df63c2c78283450bed272e3da81d723792716035859904e61fec40c865b107e0cf44e24335866a4ba24e2c49314ce27544e98a85237a445c9749103109a24bc4c18a751bda107424f45999032196c41f833d04e6092c8fb93770cea207c2cc875b03ee07fc1fc906b073e0bb2035c65b10321ab40e7806b294a47f433886330a0a49b2480d1d925d1137e43984de91071eac4e244df89be220c48047cd9cea39dc3e68e7a9203124c2468ab118f2311463083930f09220e24984df092e220c4e5827717722fdc48091169107137c06d84970d2e09dc157849b04ae196c40c8bb9121e064c44191b293b30e5c2fb49cb87260e3c53849c5a37648da4dfc6770475269e05f87e70dab081434b822127e63be226fc0db09be21cc24b86d50926269c6308cdf1889269e24b86d5092612345ce8b9717261e1610386c08dab124c32d8819107620fc3ff87fb0daa081413b91130f0a2406881841d1e0d137e06d88730926137c1c7865b10321a5c13b8cdf121e2fdc6228193299e220e41d883f04d61fec3c2c819148229148de885f17ee19b6426898289bf125c36a40db81b6137c3368497093609448a0867525d20db41c187b50f0a3e2c5678a57021a2c923c2c39314ad19b624b89c489bf19b426f46c1a45a48f4a21466d90e619b46758bb881b71a5c06d8785091e194c12285832542043c36091410b2a19d4974879d11062c9458d8b2125e2136431b84b912be357449a87cb09f5220e8a0867525d21e740ce89cb109331d463794f718e11e1606d88730f09211e32b88368f0b2cac336c873092a123c63c8d8518c1047e08f925c81b7036c3368653021e2ec4329810f19d62c82336c66d0dab21cc5dc466d99d6137e4398b2a821f172c8c040db938a2b3c4e288731656194c40c86ad09262a9c4398b2b0926123410286a70a72206434b85dd1612276c4ee89d927a22c144df8f1f19be14942cd890f11ae236c46f8afb0cda065c0d088cb12c2210c423884912ea269c97492b501b61e743d887ab06f2043c97892732376220c58d84df292624042e686d529920c0c3c290a6938b33ac4398bb9138a2e844e5c207202927166758873177212240ce86971732071c20f90131e0526fe5958b2506ab1ed41aa868525d126be04085a1029d26b69de92211b4126a604085ad2779269e103822285fb0bf4960499991ea26624d0c59b26e1266664a886f198d231e32380812429226e44d8085118e253247acb7f08e623d24b6c27912da244e9d18352835f1e242fb409f835e027a482c2491a6923d623f8bb7122632d44d089a7155e219c42b890511ea33144cc8d650c02317a4d3cc771342211447a8249122632d44d3937713524a146b285c5197a32a462f87a522da20544e249a990ae26624d3c867198926862408cc891eb23d45bf465981c21a6429286591689248e2e086c0922317dc3cb81010f1247ca47ac47308fe23d45948c77176e07144898cb512462abc07085b1262232f42408cc9122202e446d88ad08f2317c138879d0f8e4d140a880811951248e34c824f08f2248c46b88cb12ea484c2fb8d351885263640c897ba53629ba482c205040e2e6a0e0c42f038123d647a8905198924366fa85d491eb2dfc63b8b29198a243424188f4921b33144868913196a248c88189870b5e49c24bac207275d244e48989751e9233124bacb2912ea25ec964898d176e120c4cc498d92f625d49ba8aaf0d3a1afc2de92c922422634654497b92f625d48908ca893270a4c40b880c92f7264c4bd89750c0e11dc4ccccc710c233224c9c975048e2edc4ba869d13324a542ca8653049e2abc65e8993165126664ba8247176e2ca44ba824f155e26364c68cbc932b11349794993838a191435384d91fa5083e08684d90b42083a4c6c701198d25ee4ba824f155e091c890848118ee2ca45db8ca9199208240e285b710c23f5c6638607197925d64898cc49293066c7d04937a4420542357c6af1b9633fc08b492d924a1152491cc5f25a62eda48ac20726bd244ea1c848111e924464228cc8921b11f447a40a384fe028c17649078b26075a07cc0f927ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ca73457b800e15ec2498a4c8af724c403580070e1229345db859918be20640ca885f0f3a08140e5911711ae236446d9201123a258424687b518ee310c65e88dd08aa44543ee86670af516665db88190b322abc13993e1067a1fec62f8653222e27ec8818cb5125e35d40eb8a3913964ba442689830726127c20e8bf48e1324c4329806b000e126c4d68a4d0e1228044878b290336310a384cc5f04e61ffc3fd89ef0936445c881892f1652107c24f8c77070e28e432986a910322a9c41f89cb25d219d442191d90d7a1ae4384873104a205849e949ef8936194c500881904e6317c3ff89ee94031a3434c86bd0d72492465a49ef840a445c46b9103119624bc11180d91652107c24f838707262abc0878cb514de4ebc2fb846306b63c746a749b59032194c94d9050921f243c4da8b00935b01ac0038bb683ef196c40081b3181e30540fb8dd3146d0a5e4008296926321cc49849338362132a498c931135a2fbc40c819510be2fbc5228a410c9a53449184931935a23945f74297a43228d2035ca01000e0a5c120914700d6293214bca1309160a5c5054919949649ba14bc491092e29444348c7d1662319c1038393083e071c24f892f126224cc48c88cb23be0a5c6d088d1189632ec4f78cb094a3125c3484a0b800e282a526c8691991282e4348a0a949710b41494a478c9a2004a724a35900228d251bd0ad107926b600389ac946b303c0d98c15232242b4149485190a24a62509c869142528c632685e3103a18cc993923509d5284e5008245228e284a513c5e327d64622509c0071417125c6644a01892e2fba4eec873196d26b624d94391989269e2c681d689c717242714937a30e1e4a455c6971415036e070931e800f21a400380db199d1d7e2d68f3e8dab068c367c7a529ed1b0605392d88d5f1a8c97d46058c0a0ff233bc205040e2e7a32fc593197d140607085008aa70c9c7a245438b5a020c9de45018aa6087227dd0e920e60adc84644098fce4b1211ec54f020108ee49b8914820b0dc417640078a86001c06d823d0d22041443482070726194c11d8c6703a612445de80bf0fce1b540c981fd00e610242d889ac881332ec6ba8cc309fe230a11dca4d1496081c1c986530d82312c11d8bbd222e072c4fd88d711b6440c65d920112c224bc6ba9121093e330c27f8409196108ee32981cf048215cc8fe92d92986011433b81230475041606d810509f508f606d869110d22cc411e8ceb18ce12445de44fb90d231f2262c78f0ada15bc26292ac871b03241c2410589f6150c00380db10d20412184c5b10c6e020c3a284b9277a22ac2804105820a312c2458bbd19be121463341058d22122c2428bbd040a194c34b8c67222e235c465895326be17dc184810517f90c2688b88db115a072c1c983090b624c4488c93bd1986041c893808319610c2665d8d752242330c27f8cb1021a0e32082c30908c608140c88a4d14961a5c32f839704f21e041a880d9043e064c97e86af197603e408246af8b3a1d64661861319611a464348ab68c0b489c1fd45e18b7a203a2cdc3971ce113ee06d8a1301b621a4633848b140108f630288c11196071c0ce8653043a038465d8d752242330c27f86911961047634e83590ae215bc2e3916e822f068c57e400781b617ac4ee86cf0a8628bc125800703a636ec8d49269022e482c0c980731462269c6388bd709f631ba003c00709361262003c869000e073c5238583049628bc65d8cc317fa312c2cd811d047619dc3af8cb10e8a308a08bc24b0d5208f2003c1cf0b06092c5178d3d0cb6045c96c86e704ca1bb400387b704764dbc33b81730d7d08f62c181cf0cb6207435791a9293e08f42f481890bc11b3e43489dd01b631f45988ceb23ce2ef446691df0c0a1244633415d90761b3c41f4007948e196c08b823d25b21b7c373826304ce1bb40ae8dbf0f221d6c2f6800693bb036c2a1865313ba289c0e98a2f049636ec0ff91a9241601cc0c9886919762ff427d8cb094632ec45c484fb175d289e06d89dd1427121c4348b3119d62ef2505cef31b5927762a1865301b6043c50289dd0496301c9bb88691415283e40a86a51c65282e2f58cbb198632c412d84b903264bac5fe841d099e40aa502c86918cd277650292a110d232ec59889dd196128164348a019662470c5de46058c7618124eec1c7083e48ca2a1cbef01b7124c06d44fb8e8a365206dc0db18c612342a189dd0caa036c27d8a01156a31ec5dd8393040e445c0e588d711b6440c465920112c224bc6d0849f197244848c08d75195a165466084098c6e13649ce8e450812199c2224a018a86036c0e7824123fa19dc34e823b020e31ec55a8cb9040e3684910911889f727742a180db145e092c60391f729c24ddc33b859514021a5c5dd8cb9198232b488b85250c6e12e426c88d709f62362500c24b0caa073c11d815f25b127e631b93c68f1f1e3c9fd49dd81b6276e4398cca8a87036c59680db13e612544ed44fb92a624d427d87cb0a85276e06d8b2d13b6036c4ee49db81b6123c4ed49f78d3a16f493249f399d62eea4eecbbb2386318a4edcc63083e318c68a8c7a91133ea481a85ef207d196689287908b3b167432c478586a622241ab45df8036073498d4345868a40a226fc35321960d5a1a2c49d2021036e06d84df0bbe12341a2806b0f09) (ReplayFast.packedGroup 6 0x20325abca630fa62d547cf82e916ad17f63e990d7093a2dba0c3c5e30c9e17f48878186972721bc7e3487196de2e0c4388b8085930b2415882bd20e90b2682b82c9211d2e363958733107d0a1e2bc828705161ffc1494b7d808e098c5be8293237638625bec04704c6515c5618515237648c25b4c873297d2d6e3e987dd21d52d663898bbe96af04ec7894b558fa61f648774b4f969e0a4a5a9c2632376432a5a2c00d0bed2bb67c78f9707ae3e12570cae11e1e04fc7634ad195da3e32502ca0505ed14fe2a0853f21662b4485a45e18bc2186c6ba4b43809a01542b846038396180a30ec61b0c3a1cf499a46678482199a59dc0011a4507565c181d517012ce65b28b6316ce023c2cc47b99e3a142493b414182823ae409b8ec686af0d5c3dc486390c62ad20a0c13b02823ca2593c1411e2929e614992e91032212c53c4b1f816602dc32d94b29603194c41f42d585aa0aec8474afd85723c1257cc2d1210d2bde0408be495eb3a0c73985ef1ae12bc60408cac95db04ec76d4ae995d23c4416890d495d30b541698f0495cf0c8c8774ae5857241b2163c2c71dd20b5483a42c785920b1c7884ae39f0e0b1c1588ef0920f12cc4834ae1828e04ec7cd4ad995b242e456dc7bb21752b663e987c721e9143e287856c958f01845634ad38a262b0a568c50922e9228e28988a28127010c0b38092959b1c641a08d18959700ec8ae84bc958f057c0594ac38e560ba492a48a382e617620bec63702f92286a078b708ecf1d9c45188a111e245e49fe8303055e2b0618983aa924719444914667839e199a365c6cb1596020c56346cb80fe1b2a288c63b0a212a3e32b91ea92f729740868b668a672064299897a94e317dc528c78916f1293606f80e51551292e1fa83f3281528e63bd8854946f001c34c8c8a9157350426184b7190616dc0408645126a477c4554a358f6e1cac17a4a318f123dda006c00d2075154e81d85531fb9284e021919c94170c4c03586490d3649dc8a3810f02d605d44994a05808637f2500c0e51eed27c6189846c93df402ca7e4933862624ca4edc7891641274e7928b2c937f1bdc64649ad8f12322a4d5c00701be039454749a1a0f23de418d90a2926743849b593eb22cd14f63cb87890a7923e647c9292926345b4578822084db178c136477f83a6207498194c70efe4912487ca970a02320a2a1c3910a8523763d289a0916b064c0ce91d511e922ae9528fa0915306742804187830e1a2a272cefd026a3e4a1e0c5e309ca0f04319483784f20bba2f8c5f11a9a4bc23d3c6970d3232d23c5d137096e170a360c19d1155199e4df91fc8c573b5481945ff8102020c57044438c921a6c9c780fd0886406a14ccbef053114c62a0853084d718c413545c38d2e41022ccc8f516d115ee327893281ff013c07f41258d8204922bbc5a71fad14f629c8f3c8a071b5c28144d1a8be50aa265c62b23d902462cb809087cf170c9d343df9d8652d409d8eb4876b1a6c324835b06a60334263426da21e131a003c86f000d01ae93a8a3c806f19240874007806e001c0358998806f0f9c03583df04da451c01b82410cee092c93b85950d36192424d8c63156a2eec4fd8cb91aea0ed482c85ff099601ac1ef8c63222e440c497849f083a126c1da905904da27ec65c912100d60f7c631911711b622b46608bf9115204342fb814f072e534a265c06b07262ad201bc49b04da451c01b813304a201ac24b8fc6806f01ac1f3826d228e49dc34d86490bc60f7c354849b18f6318c55a82450b9617340ba8acd17763c7c46b88cb006e229465c86992396064c516918b250e22d400780130eba076c83789ab17f100de234910d160600dc82c43e7891a0f9a216c8032685054604085a102a110a6216875687d306d426543e780d63f1a1efc06b09263f1a1d2c8d712ba4b42152c4b3096a241a136c06b13b507e61d29402815307dc32d83c728a207e48e686db01524754268406b90d224c42bd83df054a0f9c24987f921be01ac1f482050d36126c625848508d215dc1988bfd0a7a0e3c214824b20da42ac3c58ab704da0d7c1b68365021a426486c908711f61d9c3948fed0f4d15de498857b07be0a941f3848503a620743299419234a494ca0b92e10aee40ca1f3c3df017e0a9603589310af60f7c1528869092620041f482050d36126c6258b31033610ac8a3927705fa09442e58cb11976191434c900c854b15ec498806b07ce0f7a0ecc1d9054a104a2bbc6530d5235d451843e9892616621f3c81d0ca6126c8c58d4100a6451c93b883704a2172c73443df926215ec03583e90aee199c502869b29ba20640ca914107be09cc42f83e729a1199e33382050d365374384890f11ba21a41c98ab6921f21a462547098d3647da333c2050d36537440c819522820f7c139885f23ee1c2446e86668e130e4c4e994d08ccf280ca6845778aee16664348bbc8aef09cc40c869b29ba065442f914107be27c4a6843e9926215ec03586670b321a6c1f48a050936445c46c91df10d20bf46258b3103361c221f4cad70d36194c24d8819032a45041f482fd10be09440878f390aed1c26598928b1961199e2cc857b12622b5c34d865300d6126c8a382fd04a2043c79c8869177a20640ca83e910be15dea6885768b3315ec498806b1002462c0da8d410ca6126c8a3927704a2)) (q (ReplayFast.packedGroup 6 0x43e42eb870f0b261cbc98292e312022fa257cc17305ce1eec1b6831c8eef1ddc1b18f1495b7095c24b8298958f018c89449c596b62712169cb55178e42e20b9c17317ea2fca15ed08f05a6421a0b9c173057a1c8e84087d321210af60b9872317860ae615e82b921a91c8e39182b9173d1c8e0b98ac70e4642e44e28ad315b527164e290b8906b20cc41a8af885630ac48314af9a4b62c7a563c173158e2b9210dc21b057a0aec7884ae5a1022be47784ac782e61eb63d682bb15f91eb677e82bf21551c8e0b982b115ca418a158c2b3056242aa142cae3179a418a0b9c17309020a120b9cbe513460a1439187ad02e60e642ea47d1808e2b4c28985d701662b1c70a45d59a320dcc287c71d052505ce2ea8723050a268c5ff87ad02e62f941ac853f0a1e144c32d85d70a5a2d641b183610b251eb63e88c010f76300c1b187ad063e0e642fb4c05911223d25ffcbe5134617541428bff180a228c149871d07323462602c285140312945004c03a126436415f8f14940328044d14c01a1223c4c15f90d697ff23ec451853e94033fbca5790288fa33d5c7b482bf1d7118be2c985d68bab0a1425287d089773f747f782b320510a165ff8285180617544c082990e4618bc438428593020a645ff8263075621c44258195050a125c4e584ba90e30db4974462f8cea4afa2eac299130220643918c010baa2f44438862f10bf0e6c2fb462f800e26b450045d58bb217543da84e10c5e217a601c39b22b130061b687e08fa340dc3e8903a932f05d44cb4bff8e462d161af83588f5b41f484c82bf1ded1c8e1af872302d21eb41d38b448f5b1c8c0b281690f5a0cfc4cb8bf28f5b1eb4391c72307320a641b684970977095c25d4bf984ae265a391c7231a0e2f8e1b68be297eb12044d147238bee1c8c1d5427784ee314a5f9cbdf10e62fda5f7c7131781143e29f88fb016e144c2874be9a8422caa5f2cbe5283a332a5f2c86110da33325f1ca7b16a52da683f8e5896b318b4397815c96a743bc3dd90f0920f1d445a986ef096a272c4834b538e961d441b6890095870afc7884a7b8f821f2c87a49c1a4c2434a3dcc7b91e1d265e7f78edb056a3f724c8cab510da2ac24c0cb69199621bc64c4977943e21cc520462f86d618ba47dc8fb132e421a47dc8fb056a52b483648fb9dd20acc78248f1a12641e415a8f148fc31f8487687bb21d51f863e287d121e91c8e25290008a7f14fc39190d5056641d23dcd073056a423218ed079063a428a2a7cf0f1d7204e476344f58a9e3c5215bc4f50f7204e47ce82b71f1d1ee67a982b71ee917f62fe90ee8f5b05a45a247779dd23c4c18e8ef687a30f4483483d31f6d0f461e883dd1f851c8e391853e85f70bec875472385820adc83643279f3e3ca41938f8e8bfb41d418e909e8a9f3bdc47d8ec689e3178c278453fa11e415c166908686b30d644e044f59eae04e47c844c1894a003217dd09d063a41ca14ad057063a41f20c3c5fd21722f1c3f082950d3a0bec32986bd1aea46048908d43179e17f47148e2b16ae2b643958713030e20641bc91d906ae443c0c5c54f0d16062c11a848d042d061e2fe8bcf15b21c4c3f0829522422f048558ac31dfa1cac34e82fb0ca61af46ba810f230238a485c8e2b0f6e214c37487790eee1dd4101909506ae013407f910f01f642cc1898279006a061c406883b103a2dd45318b7b16ba2d345c284f50102105453d89771589061e381869d0a7217ac44984c10d0e24e48fe818722d211044c042fb8fc20a5489085fd21722b645e3872b17c90a562fe90b9178e17f485c87e1179e2d5c56c82fb0a7e0a54808816b138914fe5e785fd21723d7c29f8b78852b1cac02680fd004a0a543da87230eaa09cc3d58b52852b013407e80c9020642543b280cf004a52f43958a71062638a4715829510a6271435a90108e47174c54d90b4852b3e4c84a86530e261cac8918ac317823bf415782dd00b642ac840899111fa1eb447886f523ba0a545ce883b080e3f9c85442fb979e1c4c56c872b0bfa42e43f08a7106262f743ab8b5909da1ee415782dd05d209ec13c90b32156420477e81950e462f8c17d4723a1721c0c7af83570a7e2b2c1bd80bd1f250bee02e8e291c56040c07e90950192443c7c9869b0c4e1c8c44682fa97cb446c85e8b83105a42aa5f1c5cd13892f765c18bdb90c22e124eec86916291f862fe90b9178e2b6439581d50fc220642fe90b909021ed43d581d70fa242d45ed8b9b06f2125c1ab89dd16a648da5edc7b5090220643aa85cf0bae0de424b8b9b06ae277407b816b246e35a49754bd1970221cc5b747e18bfa42e45e387e115b217f485c8b410fa242d45cd8ad31dfa42ac15f8bd08fc32b6439581d50eaa1d440ea85fd1c5242e47158b5715b20a644f687d1216a12a41bc847f05860d5c026816b04a6175c2ec865b0f5a16142ae86f523ba20ec31987e109952f6685b90ab05822f461bf908093bb0954808487193ba322a17dc2fb1f7d07560ea848110e12f3e5cd8ad8979b0ad477e4bc78f9642da272c4e51ebd2f0e85b82c121552efe16d876287af04f47c941f587ae3efa0f8c1f503e218ca5abc26304ce0b0a2fecb5715b217f4254837906ae05ac5ad4b5796ae298c1c88b4096af2b641bc838316ae0b0a5cfc7d321ad2e763fc887a97370de41614b97a28e) (ReplayFast.packedGroup 6 0x3112190cf5f0f8e3de218ec1f31da904de3e4813715d90bce12e8299024e0bcc1eb812705650bce006805f04ba049c16a82b30a2615342eb91bf0e5e0ddc2c942d5801a1c34732805e857b051409b8f9a85633d5c7b484071ecd024e0b8809284bb049c176812702ca268a0adcdb91c520c846914127801a1c3426a805f80be00340938acd02fe017c0068127159a011c16a82e909520e14030815b0166144c159417f89821392093c12709020b52093c12702fe086c17a89a282ff0b541ce81271346300c3e082b0824f0b5429f84a9024e0e140b082b2824f0af4157853f00be00340938313069a145418e87c70879049e16a853f09760af43aa82af001a017c38c82630bee45cc3cb87930dd60bcc15985d70aae15d41c28479025a049c23985150716420484a90bb1dfa3d7c859825d0e52335402e80c1005e12b447788f710f225f40bf8fdf00560f34433805104fe1f2462242f385e61e5a15ec53f057a268a29fc2d500be0b9c5004515956e141e4338ab0863b420484a90bb1dfa413c7af42d58976003402f871904c6141c16a8047070a0a6414e86ad03be20649748a6f0cea1a143448937069a0c7417490030a2a057c2c5856b27564f64a6e80b4863b206418e8141808e050228ad2e9008e098c17480b30fa2162c4d840c9869a032495842d5801a017c38c84bb05324ba433a81df0d5a1a2449b876f0a0e0b5410d8bf304f2065216ac2991096098c16a874b19410b5615e8bf28437086c16a90808a0f12ec02f800d05320d0438c86ad03be4ba433a8689126d13d659d8e2889cb42ec3e090b689831f1c3ec90f085ab086c16a44bb86ea2f9221ecb271ef10f5e0b884a885ab0b54778431b9e623dc42f78f7a857b1eb457242b985720af2158d0d51586423a0a9c2cb01ee0f5a02fc31b05620b2c02f838502a60bb21ebc8390bed0dd6240898086370ac4165805f001a0e1406482ed27020bce2af82b385661f143ee90ba856742d43e390ec8563017c1cf836b05660a9402f839d001a0bcc4bb890705610bce02f82c9873a0a62159c2b300bd0ad63b8890c85670e744c042b190320bcc08a883f112a18720b7c55f0a65045638a948880bf017c08a8bf4823341d47ba831b213d045608c81150f8e0ac208cc11911f605bc25d41198a7e003447d82b3022a12ec08c87c513810a9e0dd8c0482331c3428382a70a2604641eb91bf0e5a07c2159cde31b720acc72c4093a19e3f7202fcbf300be0b2c1c280c9001a29a40b282850e1a010c14e80930b16054c6df8e410a2a25dc14c90c1005607349b089010aa10ac61589080850b0b2484093c9216d05961428ae32101017e1b58bf300be3e447c782b31f31017e0b2805e854f1c34283837482cb001c5e8405f8a7e017c08ad09320f20acc86c405f801a059409983ab0e1a1f1402f850706ea270202fc00d068e0a9c02f82b5026a3d4a02fc00d068e0a9c394805f062604cc77b84f5018a1d9c481897d087a13042ba811504522fe2260cc8f021a0a6424b8ba8887b219c7ef810d0532125c5d643759146144c2a6862e854f0dd47ab4165952e0a9c47890792146059421e8f78854f2a5c1cd85f70f8a1304153899689831ee40b28d1087af144c76f431d84f229e2019c85d05290036006837f00650c1e9f08252858f2ba485b90ab05ae3bf214ac2c720c63bf416790b6806700cc56c427595c20f5c77e4187863a153a0b9c7bb1e2905069b4883e8277003c7c4403386ca003601987230066003413a40ff82821392006c03302e6003414a8033179d0036006803302e613042548187000e2d5c15782ed05ea1c4c3a58755060e14e456c89c501fe05ac2ae85d705a61aac2c3847f04a615f4189813b217242547c990b30eca189c381899c8afb2bac9978025019615f491b8d692376524489e4307801a05cc260803305da013417a84a9030e001c1578103257627140b58306898300341eec48117c90c1e07e81010bb2032418984ed08fe094c0ee830702771f4c8508f131f3e04ec31391a0860f3bf402e909521663e4c01a86270c510b4e066833315d50a5617482d2801b0034019827586ae0de456c400d806605cc0068ad905a60ba45cd400d930200cc13a8ad9138a05ac14a80f70bee0de4006429582e600cc169875515b227142e787b5053109d64c08033030e001c0b98ad905a627143aa85d70d5616142c382ed009a2a5c183825904ae196c0e781fd052a48dc31983f904e90f5e1eb90b483eb42a40fa9062860f2b44808429590320a620f0c1e11e0900ce0198be283c3101c780403382e600cc0f0909106c61eec84941e185ce424414a89d8806705cc01982e7168900ce0b989d902e60bac0f08f1305ce41dc01990d7055e0c4c2608307009e012c8728fcd0e160f74a0988e123260dbc66a90f4898307842608169207513060f08f9f062605cc1758f1305ce41dc01990d7055e1e1c26087768f0f0d8c066850d21ea4abc0278e8b1f9a439447783dd0e16238ca09477783c22b6c81d41e182e607844ec431d863a3dcc09a8f9a863b050c09e8f2883c305cc17381e106b21eec1b1904c83c305cc17387bb03c20d841b7831c83c305cc17382eb0f761ddc3c3878906260abc57c826706c603343f082a520f243640b680ff047a00cc95790e71f9e07841ee940711d2250425e919b09da))) (q (q (ReplayFast.packedGroup 6 0x34017837f02fd0036006803386ca00ba006c00d009200bc39885510e1a0994019837f054a240414c4033801a012401787310aa21c34019826508f20bc4196801f00b2240402e82750a2901760178265001a1c3439880490aa211e4178801f00b2240419680330a2a03fc2af82b50f210166178801f0e621544386875b0cae09943b6802d27fe4774a3a404980b2017c4c082a5005e0b8c170800d0e1a1cc401982650eaa240412e804901fd01660178371090200bc17082dd05962f9401782e305c200cc00687550a2a012613a855f0bb100ce02c8033005e0da40b68169206e1f1481e403380920164019805f054a0dd4017805f001a174424092e917e60dc402e829500ca010c0b1936902a6263202ec2650e621c349d5875a8067003402480590ba200bc02e829917ca268c3cb855f0aca00cc398870d0eb611e480b806f09990176006804900b2174401780f70532268c72f8479055a019414a805d016901660178365001a00bc02f805900da0dc416582a5009209944c08bf301762064155873102820b1a036c29900b3017c1528049005e0994006837108f21204165871900b201b45f289a3017a019419681410f1a477205ec179058e17248f7406d85960a2c00782f102fd0166006802f06e20b2c38c804908f201bc23984810952092402f813301d21b843748761078a0ab4007801b00b20194036828b051a0f340bc83130006173c5f289a30cae0b1c284812710660c84225826102ae3e4c84a90bb216642f405e8303022612b438387df11fa1e8c4c741578f8e3c5416890d8824f0f0428293cb09e903a6006802f06e20b241654049873e017c1528049005e003413282a306ea02ee08a890080930a64024805f016b12a40b582b280bf0dfc0174049805e01241b882ca809300bc02482dd02fd012616e8bbe805f02d4024800d031e00bc4bb898117e603a405d805f02ca0eac1a383410f6a1ec4438836f056e075c42584fb0f1e14ca02fc04906da012400680e9031e260405a805f02de055a02fc049001a00bc8e0818f01d202ec1c1805f0a2603fa074c0e9024e059605a818f130220640178bf3001a01243b682850436050400f87b116f903a60068049205e0e6c024800d005e47043b694c90b92063c02e80b513021cac3b687b507060de40eb817916fa0b2a017c18f001a01243b68981005e03a41a382d481d3003405a818f130200bc074816f0092055e1c1818f017602d424b8257063903a6017818f13020034024876d01d203dc16a40e98676260202ec76d299203dc817402f805e0dac017818f13020034024805d073e02ec0c382eb05260e5c16f405d809202d40c78981005e00344bb805c81772a5c4398ab080bb0e7c3da8397120e175c16f8164805f0af4017818f00be017405a849704ae0d1454b405d805e02d40c7817902f6029c24b8254805f00bc02e80b5031e260402487b503e9017605a818f130201243aa87b50bad00be02e8171005e0ae202ec2f5005f04cc05a818f130220644bb82af0d5a0034024876d0e1a1caca64902f005a1d5429c855b0b7e15342ab831303ae260c8ec8497091a0de42cd84930d160b2c801827704f605dc5ce825503ba196c2ef8615042e06fc15880bb00ba41f47c88ef121163eec84285a9005e12b40c08157111901760f0802f00ba21fc074431da06e0cbc808430799d623d2179c725042d0bbe6f891ba85931c643c841f58da6175a0c7c4810169059640c8846816b0a640fa818f059202d425482f502e205920fac18f059202d4024800d053212a40fa816305e507d60c782c9016a003402483790eda1cac3db81210e1a0b2c17481790b7e1e420c7c2c917ca02d400680490eda0a6408a84a9070611fc1bc818f059607d417a82930f261e4428a859b00be2d3c2ad85570f6e449418e8807102e0c1a0fac2e901fe14520c7c00d17ca02d408a82c900921db40c782ef069a1e4a0c7c00d009202d416482f3031e157c775418f801a01243b6872b0f6e02d45f282c905320bcc174875527fe010c254847306f211fc1c182af067615549ae861b0c5a1884033883b016207cc817831301e6394c8b08217031e07d43ee8fb920910cee08a879085e71d8c176834d205d0b2616480b483eb42047c99063212a07d436140b5816a0af61c18048857340e43ec901082cb05943ee87d7216d059685a87d921d102d64d18165024e02d40244165801a01243b6870d0e56470432c87b6824f0db4024405f80be0af425d40b585722f62049c4b3096a269a02fc43d1e510126093848100be00343cd805f06ee049c179800d00be1dcc13382a500922604974884b2931012615282f3024e077c356800d00be1dcc1338bf313020a14a64816510324ba438691d1275619d434291d906761cbc2c984c101261cbc0bd856b03e2012428180630169130658f80490bae15aa25dcf93027242d2179c35f00bd049e006805f0f360bcc09382ef024e0bcc14289a2887b3d7c09f8f72865f04fc7c642f380be0034197877317ca0b5608a879284bb4f9c5498869156504de00c928c824f017c006879b001a1c3402f877304ce097414c812712160bcc1bb84a9054a0b545f287550e96260c09b8171056504de02f8377054a00343b9826717ca477425482b30a9a175c2c9861b107646ec3f1831d0a2a0c8409b83d7a846) (ReplayFast.packedGroup 6 0x1a748fe86550d72165416f816f0676001c1a3832f021a0814003846906ca08bc1a282bd19090d9605f881d03a60fac209886b13dd0d1e6358c9d132a2eaa19dc16f000e1a740a88f4923ee2a5c0a886551aea3d2416a816f065e081400382df0d3a054432a86b90b2a3d24890810d0352302c2318c9b0676320c1a2c4d9193e3494629433b82a219546ba81d70d3a44843549245017e20740e98dcb089e1c3c33593610e7241844284231800e2eb20b7c2df02a219546ba81d70d3a1ae42ca8f4923ee4484197816f06762db452e89e516c62d9c4bd881904622d7c104820f109621340ca849324ae53745a8873f130616640e58b3d0c6e020c60442318912213c1188b508677054434e91f714c6054432a8d7516f61a740a886550d7216540b7832f07263d246ba81d705be0cec17b881911864484234925704e61fec4f58b7516c2020c1048b410cda083a19dc48d02dd08c60e5820f0cd24ad20b7c32f0d3a054432a86b90b2a35d47a491f7224205bc5b18b6712f62dc445084d90b02258c46f8230865f1a740a891fd1e920b22196c6a70396204c54e92d285bf0b7c003869d02a23d248fb8a97065e0cb416f80070d3a054432a8d751e92448464880070caa1ae42ca810d19060c74208432f85be001c0a8869d23fa3d245d641a9821a081406f81a91a710cb616f81511e92001c190c861193d0c7626c86430d4e072c409866513750b7e43781511e922dba0a8c2df02a24dd41278307958a0bfe0038b1485bf0544087865326ea093c16f82f797060bae0038c9a85bf05449ba824f048a043c32985cb24ee266416482df1e760b864378b6e85bf2664437882d028a2dba16acb7b000e3242164cbad000e2cda163cc390e0230fa109c213165909560869283114e26ba0a8c69d02a2194c35e84a304a90af62268c6e84ab1a740a886530d7a094424b82548573001c53142b7800e2dd215ac6a3056d095615a825508d21a740a886530d7a094435c85951aea448413d8487000e324464f8c8318a630d435187a509b2191415bc1c7102a367445f895b0cc625c212ac255056b2b1400382b393ba2c5a12ac69d02a2194c35e825104f6001c34e86530d7216546ba9121152e324464f8c830f4a1364322808104aa3254a77880120ba064c44c829318a622ac408873f038e257c33192aa84ab001c54b8c8301020a1412a8c531816071c23180b504350a16003881d090e20ec63687e719f109ee5b7816f90d22e120a8c69d04f605442de84a30d7d05460a88b2d02de054452b416f84f60a540a8828504f623d415982b5037611f44048afb1c0e05bc0d18fca856b09ec1598483050a23d434b81512242117c2328b1b164a2b3c58485f70b42245494188c885670544109c86116610546142827b02a2120c10982b314ca0a5418342b384f60a54142827b11ea06741098151090644846568cc1122e2eea109c27b04260a562519146842709ec1428151042623d424191210bba191c5568aa114ce1a8c26c82051e7624ec0e289fd1052253a109c29511ea448410981bb10120bfc61f42138d2e117c2328ca70b6e084a14ac8f5033a120c89082b3052a11940dd880908fa3ed43f682b4852b0a542fb42b391ea120c89082b30376202423e82ff056b2e54784893a8567067424d846504860a5606f821d119a233c49a88ad0b4e231c69c810d175d054614a815119810ac610281c50435054614a828504f644840a88ab5228e091c6568bbb199e08140e2857682a30a5455a828504f623d414a912102a20ac423a8c7b199e311c48d847b18c50ac60ce82b082a323d40ce84650bee037c10e88cf115a32b41c5815085630ac44b788d313fa0874102867701be11845c742b1833a40b4a5b891719590a561428295055b218466142138bee329c63a838b0102084a14ac29526f50a8e6758a66852b09ec1518701052a23d48a38247055721845de42958b4202040ce8295119a27f410e820701be11fc37d870117450a8e890886119610a560ce8647126a477c4b4923b03c620bc8164285958a0a145c1428d8e8a3b3a142c27b050a2f745318b7b09061c0459b4285a2422dd213dc26504f61ed42f0427b84f644841428251228e266458a828d152e06746488c83122e2eb2146cb63157a29745b68b670e022cca142c27b162a09ec64d826504f6448454b8c91190616dc463894d11164dcc200427b800e09de4378b8284cb2e4c64f8b9310c2326a12acb15152e320c629808104a9018e324913500c602c2130cc7518ee1e944244067908a111a031c06300ce450a12ac1c701be095212ec0e118d1095631d819d1db2087211dc63b033a079210dc63b13fa067476c421381be08ea0fac69b29b90786544800714b506fe5d280071669063e546800714bd05be784816e830f06ec17f417f93e62cb20bdc4cf04263df20bbcc9f192a320c64886cf191505be57d841b160905b65798b0282cb07744c2842318a1055e36c939082a7172c54b4145962a24ec5d641439a820bdc17685090e6243fa0a0c19d276647d2093c8130819044e6599259194d017e120805e81d304fc0a28eb0817b050c79340b5840e31b2037c9850a4101b621c80df0fe1017e32a92d880bb017403f80831631017654f808514a901665398adc809317fc5f3403388ee2f92017c63123210036017837d0066)) (q (ReplayFast.packedGroup 6 0x22b42e184b724c6145c03980610eaa05246c3853b1e6d05de0d485b100be129c1a1869918520a1400e834f08c211940bb86f7247230fa0bbcbb50f4a2e840bb8b94869f04043cb88410bed0d0e02f8c2914c601d402f834522821a349428595124606a41428342848b29c412285f686872cdc5bd81c50a4a04343d283430afd0d1e08a9050868b128c02f43438412256437d8b60835305bc142805f003a06a43be91270d1a1a6c08388f5033a2ec419dc20511f106a602f816f18520a1403a8653003a2aa46598bb109fe04340d492930bee11342308c70865f038c7be432196f2316461e891b18e10c0e4b5866912890af60ce937f02020d3c1a18fb10fa63e92142c47f00bd09167a580e314c507d60af891482ff1e2495e4177908a0ee202fc27b000e017c64f415f9192072ca71411b8b9a5382052c80106060af202fc01d04f628dc003807500be11a40528c8b186a057c0bb82ad23ee5384603869b0b9a046a0bbc00713ba066c1228c9524ee17342e280070592320c64882051261057e0038c8b059212140af4141937e2aba052c05f091611a202fc01d04f6001c03a80a5028207d402f81770496301c9bb8c8b02372eb464a80070bba1a946418c53192218dc40a81cb023505de13d80a50282017c00e81e10462057e1028007152e1804629405f80ea0074a52866700be05fc0af812f0ba505064ee807504f605040038177050a325415ec80105790a16003927f0d3632520bbc27b02ee091667582c882ef09ec00e81410b064a84122914713ba001c64a8007033a05da0f0c007191505064ee801d04f6001c03a81e102820a1464a82bd8ca6007434d8918850b007403a827b03c205040ce82850579078600387e71002078464a414184f6001c03a8141192a0c0e93b8d4105bf14241494141814a09ec03a82bd05be001c0a082930eaa0bae5ef842318a50b7e07082248283001c0a081c718a50af613d825d800e007464541e1a05a25bc469819d000e25fc10e82071356302c231825d03c10a16003890e814b01d432986a9103a20fc41d83eb07ee0a1415681d324a6104c17183650a26029435c867110690a164ee807504f60a1440e865310761f9c82e8007192a001c79d8bac850b01d4329827b13ba41740038285192906860d08ab9082a2aea156d1f70ce2092c9bb86530d52491405f81d31b76536a0d2cb7b16ea4f143d281a4844702fc0e9822307ee535a0bfd4a500be05fc2b94295a616454c14942258d222a5a111c81d107e20ec39f87e71109068620f842b168d061e4228b6082ff0fdc289829280eb08940c38bdd02fe19bc47a8c2900ea06841118b2d180e333c6568c470daa3302111c1a1044a00745ee818702fe19bc3d388f5185201d422f84650bba333c5968cad18f617dc60384b9040e2114072822f19810686112818717ba05fc33788f5049e30a403a819d044607740dd8ccf195a06842e285ab1f59088e1128bdd030e05fc33788f5185201d422f84650bee32b4111820718f5089600e8075197105fe03a817f1569061e5ee8007193601d65ee801d00ea0894614866f11ea1e9c430818729c2301c2ca82ad0c7232ec6588525097213643a09315128e312c3c48ff4830f218400e8bdd00ea089433788f5185232ec6588b31052a20240c38c4a852b117c2328c7d0bee081c111422f8b2e1abc4a8912c844b05fc9bd4223897206742e19131044d050e736814283432cb40d08cc6834b13646ae41a1988e067c66086cf195905fe13282950342099400e8b830f4e23d40bf824d199e32e4a3f80e1034a311c0d18223177611d423d8c7b18c6081c11292428447038437b8205263e33042e08cac834b007465c80e1049a04cc23281010bee12849cd417f84ca06845c188f5003a1e9c0bf88f50f4e2cb465c8c47033a18ec070821d119a477c4b48d9d205a17cc63184b7034a11eca5b41a5833a140465686f705624a8c660417f8bba099400e845f08ca2cb46678cb902fe31ec2fb8975048e211410388b1119232b435789231981068613288f517b6068407081a510c2312c3b48205040e2ef423a8c7c834b09940d28bdb0342093400e84650a7a17da0d2c1a117b603844cc81a5285e07c64308c4a834b2f6c4cc8639034203841328133003a117c23281010bee21845988c7d033a081c77c8789105a1e5c7b641a1803a218465d416f803a2de20a8c7410c86038434c84b90a0248bc3f987590a8a06840cb84db09ba1fac3f487830a4d03760f9948e80eb2e4c190401d8d3a05448fb8f49003a05bc0038a96803b05440b780071e9219546ba8c9105d60af40b7800702a219546ba869d0d7216549068f4922420b7c40c832f040a06a4605833b041e065492b827307ea0d141028819041e06541e7884d10961a0494188c903ae19540ee86a900ea007437384eb02ba07c41cb84d080eb0cf439f88430d0206a408682050d5247649b08c27045e070c90088db294e11142238eab12c21e8494f865d095e14a41118221060603740c088fd116e21f40d280750c6e30221a2c00718d90cee0b78007224205447a48c8285d7123415e42df82a23d2416f82eb02dd0af60b7800705be054432a8d750d3a47f47a491f722420cec15e8a6715222a6454a81e10f4a21141388a8106ca11a215ec16f000e054432a8d751e92324489081511e92) (q (ReplayFast.packedGroup 6 0x1f9c0808a6316ea2d845bf82230fe608249998b5c8203123402f40db89460244114805f04a2018492b87490e9e017c40c923713d627b4052d1bb0f562402048cb3700eb125c02f406185c20bda02fc01d00ea017c0308091068a4a148a388f5014a040465d80db0b8a312c3088cc281b7024400e805f00c20d1405281011976451c47a8149040a2adc06d8c4a82930a140308bbc8203029402f8075068a451c47a8091250a1654030828508ca04042e28149177a091425c8637198617dc59880e502fd052600e8061197504060308ab701220d1402f914711ea029408084b909da03840c3410180be119422f80a5003a02441a291470f4e01d447a8061050a2ecc555817d18e6305c59189151aca232499c8c5a814b017c03080a5003a02441a28061050a32ec5de8ab70dee330c4918cb0814b30a46584091970a01860a481a500be01d40bb914711ea04040308245040a4a142ca80a502be194c0bd85c5035e17dc2308091187e2c9463a81a30efe21146d68c5d125a2592048c7a504b602440d194fa835f12e407287890a8e25444aa895b12d245b46d681a3187d05fe5778d8c82f7295c53e877f03462a146d6896512de24944699243044e1bec545406180ea05dc94280610292057c0d280a500be451c47a8101040a2a842e285950d32194c00e8ca7187214943d281a302f617dc23082612472249c58d877f18a905ee34c80e502fd040602f807502ee451c47a9285029202940d28061050a2ebc08085c5172a18445da4177829205ec02f824f049a02940d2869902be05dc52b417b80be093c080c15f050a299a052c1a502be0524030807500be117c23280a511ea17741a292850b2a06bc1028243048a04042e284b90bba1a642fb80e502f636343f38789258905ee592822f161104060a481a500be01d405288f5035e0074030815f08be11942ee834504860914080879714ae17dc526927b02f5091610286c0845f21141174243840a4a142ca86990bee039455085c50d4a329c63787890a4a21147ed41af80ea0d14942859500be029447a806108ca06940af8149050a2ebc0d78acf0bee36343c480e5081106be25c85c312ca256c53385c522da2ed20d2c15f029201d402f801d034a0a8c0d78aa90cde23d4675866f11ea18dc2ee824f250a194c590877f08e6090a0d7c149054606940af807500be007422f80a511ea177431b81af250a33ac5908d6504871a945548c5918e2171440a81cb108a270c65941af849a093c6758a5282bf052403a805f048a057c07085ad035e08146d088cd12d2090c1a2914711ea22a43f98fd9263e2bea121c14902be06bc1028da1119e255c12285ad01c204cc030807500be126c00e8465014a23d425c88a9030e151c12689db048506be122815f0b5a0524070813300c20a1403a805f0ca60d148a388f5097222a40d78acf172a36343bf87e717324b143c487bb0bee249c2308ba0835f01d402f801d08ca0a543cb8101035e3df20afc245029201d402f8653003a0d148a388f502fa0a8c1568205164230f43bf815f24590ab60a482a3048a017c03a8345228e23d40be801d0f4e117c2328b2118e217dc6b2891502bf057c62c42a3850a00745d842458292018403a805f0ca609148a388f5034a0a8c102860118aa47ac3f3913f163646a41fb877e854701841428bae848b0524030828500be093425381a5175e08146d088c922062c6c05c813300be00741a7846118dd0696030801d1949061e8a3807500be00742328295129505f6142801d01020ac45d8414980c20a1403a805f003a05240c3824516ea2de48a0868d228e23d4942859514c62b1459b85c5055a2dec0d28b5d14e220540e583a702f90916122801d00ea017c0308149030e2de48a0868d228e23d4942859514c617145bd81a50f4a29c4a7b8465033e2d32122c06116e9061e0a4805f049e298a0a4c16f0292017c03a8345228e23d4942859500c20a1400e8b75158a2cdc9e284cf1b1a1f9c3f98965124a09142308465030e2d846b28b4d041211141d78b5c848b04cc08087970bee29c4197414982de01d402f834522821a348a388f502660184142801d16ea2cdc04081c5022611842328b61169a1c9c0cf893f07aa49e2089c1010f2e0912030c2a3124601d48a392850292044c030805f1852194c52b8aad0f4a06a453e877f150a249c2398a8a8547044c030805f1852093452b41498226017c6148a6282270524030828500ea017c00e83451246044c15182050dee18045928c5d090a3592151c285068a248c0a48075003a017c0308113228e4a146148653159e2ed43d281a9172a1dfc5cc892717421184250834e8227451c3d392850b2a248c2768bb11642044c10294df0f4a064c99483a48353537c1fb82931076144c96d414980c21a94142807500be00745bc8149250a451c8a089230b2a23d43468b3716f61774292810d0f4a4dc44ae896112a648942fb8461030e2d8410489788293017c1268ac480c3052402f834300c2451c47a81a903ba30a400e82a303760af2151c05f00c206a41a18c29003a1194488406180c2052602f8343035230a434c828514ce05240bbd23914f90526142807500be029415188f480c3017c1a181a9185201d4329801d01c205dc3be9127268a13842e0869b020e0d1c7e288f5033a087446688cf12d2) (ReplayFast.packedGroup 6 0x138a013c067004d03e603380f88443205c5ce421b80ce0ffa0fdc067080507d603383fc836f019c1fd41af80ce11b20d6c06708dd06a60338468834b019c6f84187a8aa1bf20c1c4c9036d05fe033896c82fb3b240fd417b80ce3b820bbc0671a1105be1c88308823b019c302401d803a04720afc5e90bbd054640d92348293019c8cb414580ce355a0a1c4f91e3905060038148824704bc0eb812281e3019c141840300960d4205ac86718cd028664f80071709019e02f815100ce31e422f814080cf017c05a829900be02d45f2805f02a2050c595814518c211942fb8b8108fe2ee414b8cc50d2e07d4558824900be05440a18b2b29860a5c66285dd0cb6051463080b5199a11942fb8b8108fe2ee40e58815040e2914520809f074205bc0508cab0c6e019c0788b7702be4baa078c05f02a232ac05a89a30e8a03c2033c4410d4a017c17c915106f2019c49488b309ae136432f40f18cb603c431881d104d605dc41f40f180be054465594c30cb6291452091b303fe064c1fb83f300e6482491b82931b2a206c3ad8cb7291603c42f6414580be05440a18b2b016a05145f2414380be02d45f2805f02a22e0423285f7016a33344228a45148205ec630847f177233ac9698271028623d446b879d0f4a22644658cbf0c5a25d429a8cb723aa51140d6417b80be05445c0881d08f62ee4675889911e905de1788bc1070905c61d9818282df0924911920b02bf0fdc90c4151816a017c14c80b500be2f9423f8151016a0a5c0a288f50c6a219c5c28bbd18ce072c77f860b032616e42d98ab7244632c20a8c0b500be2f9423285f708be02d40af8867170a2cc463e8bbd0d26050c0a888c91196440c4c492d324d6319c2d991eb0cae32c20afc4650bee117c05a8867170a2cc463e869302860544465898924d616e42d985af0b462adc6588cbb23e2507a0a8c20712ea088445a8cba828b074c05f83f7094646ca0a1c7e7100233e447a411f8ffe4cea05ac0b5000e126c02f8bd0816b120402f8c9900be25dc51194bf103202d49f0811f0e5652fc40c88830169047ea5f8819016a196c24b86ad246e0a5c97481df0ffe26c48ec92350386320c2d98b6f0592325410288d4822750e464940b58902017c0a180b50226325c588811f17522dac02f8ceb20ba324a0a1c0b5023e52fc58a8b6f059241746758c94823f125405ac05f19322c540a8811f05d6314c5b781c711ca32540a28143091e02d20a8c11300be10ea08fc4930902047c02f8c98823f120408f848d18d9047ea5f811f162a239402f815f11ca017ca748c5328722f440e38151040e086c46488cd1196440c4b4898925a6170c34784f31749047ea5f8b1511ca017c08f815f8fce2f44103897f2871047e472805f246253a4a1c8bd10c36054446589890d1e506c640811f18fd054610388208283050464c4113904e044a0a1d1f5238e20820a0c007170104060d981008227120402f898082031a7c9c140618e8a023a02fc05f09020182052c00715922edc5d38a6d037d018602f8061020101d60038c35192a068c0a040618286017c03a8061049647dc08d867505ee495c9748273067a2f041fb92ea80c301d432a814300c2001c02f801d0d520544114820502be206492b88e504e60cf43fd81e1014a05bc5578113143628646d087af1192077c974890122061a146fc923482df09cc3f38205000e2a5c0038da1119a25a43f98c82814b0cf413987490602001c0eb816f139e02920b7c6f705a9057e102800719122a546d088c9220612342498c6b25a631420a8c07500c2001c02f815104e60fdc2b98bac82a3050c030800700be125c5d5407582a2018403a8143000e017c0af8b1520263cea0afc00719d62c4a0a8c14300c2001c02f82f711ca32520a1c061104e05444cc914724ee165434d801d149601d4003815f049649fc2e2817502e2050c58a8c8305aa2f7c32381c50872226a0afc061104e05444cc91470d36192493b80750452017c00e8251036628b425f8e7d24a6057c1028007152e314c6d088c9220612349698c6c82a305bc030800702be0544603811b29c2165431c85eb05aa036c64187bb012105460af807500c2017c1028007143a288454b86f71b4216c416a88cd119e24d44b4895702a20c04641416f80c201d40038ceb162901d6030800700ea2eb20afc25d00c1050600382d529ee320a089cbb7000e0502030c05f0902017c0308101891a11a206dcc951bb6320c648869527dd024625c863709b217c2030c0db228e05bc02f809126ee01848a09257250a19d439f85c525d21e745bf8b7516f618dc26c92f1248248ba030c16f01b6451c03088f50d2a00742328a710f2e02449bb805f17062dd49e286390b561d0408092b316f504062d5871b0b8a19d40af90fd103e43fa048c01d0122119406d811302dd02465b7810101b6024402f801d04ee194c8a09257250a19d4974817703521ed42e94177a28219d497492850ca6451c3da8c1f0eaa2d845bf8a63158a53345a0415f8e8216ac87d8ebc8293163c20e8421167d036e048805f003a036c127824b0292495c472810108d6057c329898d07362dbc5628b6116ba02e420f9103125e127c3e9838f16821d5478b93c521b9057e249805e8293036c127806081b7128c06d8091045205bc02f82510caa018440c88e5246e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa41da810111710b8e25984b10a2d027604e8e26852f017c08482718746097612684a883eb491425181d326063b241718ee282ff042413c81fb03ea0bac954817f209507061a8878f270105fe0848279074609742fd8e2f02fd042623c8109072a2d0453a8bd5038209341238adf17120814240847317fa2f5c33d9117068e113446b8bcb17e2232c1df860711ea20945f641c197ee0f9c4d1410988f211cc1ca8109048e09341ea8481052e0e64138830b00fe07045cc8bbd17420e440e384231236081c77d8b95016e0efc8908342838301fc02f81c5234623648ef823b11ea0efc18e81c1185e108c1c890aa8617299c5458a85068a0c2c1e0427184460ecc19781c5040a468c19d836d11b2211463191df089a108c13888d119821e749a28cac852f091c126821314ae2c245828acf16624b4c226884504e2236c592879d115a181c9a28b210a862c6a084c3950212053e23f825282170e94129410988f2120428a8be5072a08fc1ea847300ae31e46668c61177228fc5218207108a0e44352911704e2113446b88d911b61e743cf87c5197e232c90088ad08aa311414b88f50bba1a5c7a3817112e6148c0848083195616ec65b8df501c23eaa084c14f277a042c084852a87cf11dc02b43d588f20e541d78247049a12041cc8ac514c62e1459b8b5d00fe108c1c884731df62d8405b80b9089a37a45bd920311e90f16303898c878323d41dfc80111320a4c40d8f2c8777206c32b942687674dec55a439f894200321cac39907260e541be8461073d0e561ca847907650ee61d58b8087670ebc1be806708c2015c6308c4518f2105c240847f199a0d3c5dc43af970212041d5c86717090e9e23e8bdc874b120c5f2439f97ee015c5a0439b89022f721cac05f06f90e4e02f84a886fb0e6425443759772016c59b436d838a366488e822c86d330e4658891b18a90d968fd88be869f211440a8602868f246c2288b8a8383066c3fb81c0868b2adc5428a57123629f218eca8b161230c4626819b038222fc881911706390d0e47a860d17610cee6678c671662071c6cc88bf22064b4c23f8bbc865f2c246268c7b00fe23ac18ec47f17410a0e141801100be192434d83e9022d0c1663c8ccd18c2311448d8b2a857b19ec5fd42b1a456447494942ab83121a82150c55711e50a16086831c84df2bdc53a422385562eea08bc4c711710406a5e8a26816b2f145e48745186d015e436805710ce120466740578902015a054cc3d08a22c8202bc79500b6015c23c832f01520a5c30a8207284602d496983050202235c4228ab71196368465d40a9865e11e40549423016a1144a1040a9865e11e402d86b11002226415e8221102217dc12e827927a21ac405a942113464b4c21188d9235624740c982850815015e02b81170729015e08b82a10152015c02d869f06023c8c11186ad032a4ba4447879d0b4a284463a85b90f5e1b343fc8ca31611088e08b8794833307144a4411789020a84054805700b61a4ca118479016a4b4c0e5830522063bfc42289870326266ca1840a980ce1ac4006409fa0ba0d0a02bc0570d62120428a40578d62027c08b805b060202a40cc8057072a2f941dd847d077e247c0e5826f195902a608b809f0492016c2bd8481284611e4054879502030c0415882490d6202d41d781cb203a3bfc20b819310ee268a04fc05b022e193c3588c0f020206cc04f8990822f088c08b84810d26508c91c94208447045c02d86b10446264447285148447016c35882bd0bee0cec1a1886d0d3e2cb436685a30b6633041118cac8687000c2f1864d1e4620042fd8293044248649b089b904b90cee82e817d88fa2f9208bc3011742045c0be847d0561045e02d8301022e239415840578bf6438c02b42238c96130c1f341c9898617ec11185c90ff213120b8c1c902e1065e0cb888680b7120423c82a100b623d431a863f01690a861808481056104b609682a085d7011c02281fa80b711cc02d42b190ce2ef20bec301172a1014567411786020eea04fc067013e09244828877051605f202dc4810f2a23d41a186930d62219c436832f00b6218c62481a323962324465910313124b4c34782eb0b6632bc1a580b9165d016e19788670c6a1a4c02d9423034608348e587e71192232c05f921922062624969868f150e16cc124920b18ad016e19788670c6a1a4c08b9423041a472c3f387ef11922334465910312d2262496985f30d1e16cc1a2900f05620cec217803500b64e946164345960e2a3c58e432f90ce0cba1a1c6b1057a17dc3588867065e2f943588343120a14521a1c8f50c6a1ac41a1865717d206748d186cd038a3cec46b88d90b2a1f9c89b91df1076170c0f2862d096e01cc266434390ce508436685b319610cbe1808bbc854313a41504309a3ca10fa180c47f000e125c43241a58366069217cc1b310023054607917503f50bce134826303e90bc6489835a85d7219c4368c6485c316e493542bd848a0032156c1a900190a8e0038c94850f001c6414171832e05c2142c3ad0435037632780dc8123165c04840cb81960bca13bc04d050d09ae31b922e84c317ac4e9425d80ce3a82105c0671b6d05c610581708343001c0d04127884e049a0b2c43302c905b621b816c81930564064424580ce27c2121c05f141508be0338ea6844f019c2cd42238cae) (ReplayFast.packedGroup 6 0x45e00b801f05ca02ca085c0f700be0d5c0eb84b509660ddc1bc85928213040402f86eb0dba024c2c5837b06de1e441ab410183ae12c425a94ec81ef196c0eb8017004a03ec07e8003020203dc082c6ef04823fe2080c017004a196c07e81d70d763fea07bcd7504ad03c62af9180818f49dc5c8880129e102a634e8fd4814f1f1c3e99100814742fc7e085ef2189026687085611aa101f693a874680f30d8c1b082a48093012453b4003800604cc189809900be019c230848101e2028c6668bb9170229045228c45147e290c63c8205014e2fa4422923903de2f940cd91a3038a1a6481388f511ae236439380c7119648048ef83b11956087422386450182079403e8078814f120404c805f17ca029c001834b03a6092404c8461015103c623d80a6818f03dc34f81c8815346a490d881d03a627bc77180be814f11fc240809908c2019c02f8003014633345dc8b81054229045228c4518c231e4493834f04921e9420b8be5197e268c090812d014e486c0e681f88147120404c846100be0c1204fc2052596468a04cc00306fa093c00640578c9e16249cf8e190df100ce9cf938f06b5009e3a28cac800711e4001805708e6042405482790746009c04f8100804f11cc02b81090746000c1c98247015200cc08f8653061609e40338027020a03c49e593cd0ff605fc9548045224206e4178802903821e4202bc033021202a41d1814f1a5d00ce0018827024e04240548279079e0e8c157849b03ba1cdc32d82f911ea016c2ee869704ba31846558ab1147e290c019863718f2081c697811f061608fc1ba86a70396444c46b88d91196480489b891d02e23d1c08e83ad00ae33344228815141e25cc224840b09ba031c1844057948a290440c8ca323b2083c48091bb0f5232fa019c00308ee0424054819108ea049c13c83a30e6e0be447a86970bba016c0ee8827079e0abc24d8c6119560dd45208ab1148a28fc5218ccd0c6e08140e59117102a283c46b88d909ba232c89b891d1e8e04741d6840b081e065c21f82911242028c6f0887501324ea2001c4790066042405483a30006091c6974003821202a42398057024e019c1d1800311ea051424080f10fce0ecc111913f0425000e239805700660424054827900060e8c324869b036a040414184bf044d015e08483a30152045c019c17d021202a41d18033021634ba019c127021202a413c8003074634bc11f803300ae31e46658c611772204c0e592d311ae236489b891d02f6178c32781b3045e06dc1058803075a073420792dd052240c441b417b902609e41d188f50d2e18e408e83ad081e0a4441b8de103e605ea093c0a9021227ac2398127033207540c984790209075608483a3024e06641c9824d158a091c59b847316c202a405c88d923be235c89b81c514c609e47d08b7522421d545bc8101052623d43f385108333066423e83b883332e04093847314c602a408483a316ba0664697825309060eaa0cccb6104f20e8c39b82f916ea23d42da8d2f047e4efc59b4127874e07545c1847316c20424054827907462d744098127158a191c21381c71a5e091c59b82090172491c46c8193123a47e40db4127852e075208bc24d1a5d02a608483a303ea11cc138812707260934123811714fa120423c8c31189621145ca8afb2346237c4e48653185e205442c879d185e312c46d88ad15f611343e38c3f1aea4d1405489a906d1045e23c81f502120e8c0938393048e0934329847300be045c0cc8acf17320ce45d0419982120e8c0fa8393049a09c4239820527a20cec11688d711b2477c0f3819b03323fdc240832f064244841b48c6e83cf480408483a303ea0e4c126827108e62c14584924309022cc2093c47904fa09c423981f502120e8c0f38afb185e311c53e8c31024e11fc5ca4127840e191c21392d31276236492388f523be24740c9937303d2049c5168c3900e60a4497f927683cf079c02f84a9048e2b3c5cc8bbb1742066c0e388e683cf4f4419d931d11b2477c1a1819b03323fdc0f3831c86872c14596891f16110cee52b8a8508a22a2a138c47303ea04241d18a63169a2d841388ac507360e4c1238b37038a02e446c91df123a0cec23c8b5c8677106460c88d11022338c5ba427180be09c2197d31d11b2477c55b8b31033606647fb8cb1224232ea158c19b0c8e10c4158431d99724484656425d80be097213ec29703eb042413e831d03ea0cec5c08c45156231e4595832f264e32ac1a1847b17710d0e05c911d03310cbe1978be486770cbc18e833a83eb0c7413e8109065e00345f2881d017e196c0fa433b80ae0eaa197c47d04f90c76238827c860b015c1dc42a1860a2e0213ec48108e60ebc02b8c4518c231e46669243125626cc88b847f177107be5c09045165507063b981c0836b06d408483a31a5e091c93b86490bc609e402f86a90202448421682a11a8209e41d18e01206207bc73642278bc609e40db820b0e7606348188e0082ff1fec329827900be1aa41d18ce705da20cc1b88aa7044e0d4c3c79108820b194c185811f0746017c13c81b704160f0c010801300521bd4186822706a61e3c07e40f1a796042413c83a302fe176c08280f0828b09e4105814502f600840098f2104f9045e1e394512361040634d864900be0404008811686171d2ca1642eb932620fa080c69b00be)) (q (ReplayFast.packedGroup 6 0x4e213bc5a10509095613b8002827b099c09e40c9809a03220f9c28d000506960d2802883ab168412a41838052060a0e4c2e90fa105de1798176834f019c0e44189800e126c17b84351681059634d805f145a406c740917521c200ca0a3c0051c520c6473d406f8a42050403781651625044e1438b7480e301c4015406d972a2f2c57d8a7d00da311a075c05f1afa0f640dd8189272903a66dc8e7b064638a205ec0bd034e03a40898ec4817b03ac05e413f8006208c5ef40e981d21bfc0d340e98dfe03a209ec72b03a904e6356913d25d104d60f98258822704fc09c8eb681d704f409a40bd9e56051c05e403b8076000c8cd85ef1286227c075800702250d162ad918e81c7038c1a2806718690d160038067169904d637f8f2b026a3d821a1c71305420a3c1ab43418e32119a0d0c1a1157a2d2420c8b5084031c64100433f8e064442189c56d0ad61c642978466857f0afc84041ef83de17da02ec31300b90806189820081f70c4c07d433b86264ed219bc3130ed50cce22985f6806700cc2fb407d862601f204cc3130131005e00b85f68007000c2fb432f8626284a195c313236907ae18981ea82770c4c09d432986260cda192c31308b9032e18980ca847b0c4c11e4321862650a213bc31304ed0c7618992ae80d70c4c035422f845e17da00ec01d0bed06de0db85f686370c4c49b43118f0a17da186c4df0bed0a7e14f85f6861323fc2fb40f981f217da182c31314790be6189870485e30c4c57542ef86261c92171c31323a10b861898e78858b0c4c96742af86263462152c31324e905de189817685430c4ca55429786264ee2148c31329610a3e189932e851b0c4c8d3428b86265132144c3131c4503d607a85f685070c4c1b9427d862615e213cc313260d09c61898d6e84d30c4c330425d86264562127c31322a109263c685f6848b0d342fb423f868217da116c313051d089e1a485f6843b0ccc2fb4215867e17da107c3290bed082618685f681e703cc2fb41f986260a220fbc313051507d61898310835b0c4c0d640ef81de17da0d8d277228e35048c582510362539a0f7c35706b20e5c70c41e9836620ea097c12f224d079e3528815038e476c7d041e5926622e42fb405d8eba4484195405980ba016201ecf331e5e3acc01e8f3483c71f946e1831b062e3ef42f7909a83af370c18d83251f9a43942f790f683ab1de40a24017802e521a05dc0170175072600b82ee8383005c48041b7802e1e3a0dac017148d06ce00b91dc8307005c0c141af802e26c2092c017024906a600b94d08333005c2654197802e4eaa07ac01701e9064600b898282ff005c10a417d802e1d4a0bdc017237505c600b89bc829f005c8ec4145802e1bd2015c017005504b63e08f10824f0e8409040278d8a1d0c0134121849e0e4a08fd07515ce42da08ec01f0951045e00187f48217007c0d4848d00be007c14c41098cb620f2082ce2d1c7e359a080c87b246e06ea07dc017236a1e4c376876d120103de00185530bed038e00185f7048a11dc033805f07ad02be0018796805300a4049ca1f000e27aa03cc0fd06b100be13382630a960b12014c029003f000c00f4029801a280c37882630dbe09a401484a5172e0f62014c0030bee1bb41338263002a008c36f936b1aa200bc3cc4025802e510200fc473035d005e0148a4900f200a40eb84b1002e1bac01286e50dba007c7fd864924ee1a6c6ba85c50b8210a469087911466275451480fd016228943a08aa480f30404511800301263fec37586dd00f1024e05789d50126288c00185f70dde00a436e88050dd61e64519946101c635247c140af8126288c7fd805f0dde00a436e8805049e40fa049ca23000617dc7fd805f03ae005c37586dd015e171438d824f0126162c34e929706f61e64a8340af93aa288c00185f7005229247fd86eb0dba1e4c6a18d4914665184071882d1ed901e63c98d42805f275c07d40299ff634f401789df00f202bc01489ed032612c4003819d0336286c80489fe815f273400389d0805301e401781d70962005c01486e50dba007c08280af01ee279c4f0843300fe078c8ef898b02122b5c93181b913d21d6c1464109948a12ac17040f7803e005c0178105015e01e437586ef0de61b9436e800713ea01fc07b410580f200bc0eb86ab002e1794259801f020a01cc05886570eaa0b8c2ca85c1148a12ac32086b31316477c0f281c3038e18cc40e89e3000e2822082c0790dd61bbc37986e50dba27b40038a2b01ef328403c802f03ae12c400b802915ae498c0dc8a151d9616dc50b85bd1d9901e60018017004a03ec2fb86dd020a042407b839d00f10426001860e820b007c0148003004a005c239861880f30a2c03c84a709ed03de00185f7002e1b741ab85ed00ce0a3a017c0f7005e041408480030cb6075c37586e50dba017c35d83930f32248c03c85d509de4b6c9f04109820a000c2fb802f01ee075c3558cff002e1bbc0148025003e27b452289d5141a016c18080df03ee36cc7a183c9140e072c7a083d31dfd04165118101800e27b2017c105005e09347fd402f805e095a03cc5f706b201e4870402f81ee040437586dd0f22075c07b81090b82017c32d801700520094372801f021601e41ac84ef022e00bc9c6883f052618c41fc81fc805f005c36e839705264f8414783f9005d) (q (ReplayFast.packedGroup 6 0xe62f180171e3a156400f803f1cf500d600f8387002e178c78e8039011600d46918559007f1f5473a4039802e0a9410d825d003e0e1c02a85e31e3a17a431086171212155c01d800500ee1d3428f80ad037100d600b825d070e01542f18f1d0e3e098c2f385e90c2e051c0458d2b0ab20334015809d006304f4018401f802e007c71485e30c42185c0a18e7a803f178c00b8f1d0e3e188430b801f054a00d404d82af0212147a01ac01704ba1e0402a85e31e3a1c7c13185e70bd2185c0a3808b1a2e15640668e310056027409e87bd1c75007e0018781002e178c78e867f0c46185c7148215041e022400e8034802f007c03380171c52007c0338039007e0e0472c8003015603065ef8007168102ae1688cf101da364a020c0671c52348c6f18cf11cfe030415d8d0c802f007c01f811100720fb4033801709da098c10a820f047e001402083891cf6000c3118625082639cc72c8e471a46378c38180c10a82101c5658007189d01a60a082f700cb2f7c2128c528083007c01c83f900ce00fc11f82150702005c032804100d1019631086170a3a00e401f8683041e085402882630cfe17a4032802b06ce035a020c6230c2e20f47398e831cb239dc6918de30a8220bc1608bea807f007c01c83ed07f2188430b80410136147456680410c2e188400f803907f20fb404d851d05ca188c41e8067002e00fc055831f1ce63a0c72c8e77000a1504417835d17d60b046f140ab803e019c73d409b8e2605da034c01f0072399c1f68e511be6101c311862508260fe431086170a3a20f40348e9b05ca0d345e9403f803e019c01f8d22808300fc01c801f00ce01041a480978116348a020c6230c2e007c01c83f9008220f4310851d00ce00fc01d800507da005c14080ab05b6026c045813500ed022e0458e288083007c033803f0072014413185e705061c4c0fb82dd02fa00ec0028041061e01c2020c03b06ee001201fc03900a2007c033801704c6188430b803f0082051c70e80cd012e05640b380710a3a0b7413e4041802e188430b8d070a3a145c0b394fe807f00e43108617069200fc1738acd0a3900fe01c80170c42185c01f851d0a2e03b40b38e1d298900fe01c8349002e098c3108617050600b416e85191dea03241c24039807e007c31280412276185c31085190072019c00b8e2905d205d46c9403f803e00e403384ed1ce638a410a820f047e348c002803f1cf5010601c801f00ce01045668e28808300e4020871d003e019c06182af1c51030e01c801f00821c7403384ed1ce638a473d82151fc6348c002803f8a6203041f889388073007c02083ef00ce13b413181030186001408290c1007203142898d711ce6352c73d8e75007e1c0c786853b183623f2062c3b70073098c860825f048a174414182db1ae239cc73b8e471a96378c01f84ad030203140738038820b007c1c380868187040c00f800100821c7400b86210c46030c0828d2b00ee0254948832905b604d6162873c820b179c3108617020a145c09e87bf1a59041628987cf1a4d040e00f83870206030c0434103803e010430b86210a32147400083870e3a019c1318d230206051c192802d01920b741c2410380ce33c472c82d116d2189489d80030702127456a40f58fa639ea04bc2630bd2188430b85190a2e0a0c04b40c3802e040a04bc09701e9021e03384f48083007c033804115ea178c5bf40418bc62bd447a85e30545007e085801f2006179c2f186230c2e0f84061801f2006178c3118617107a2bd44cc401f8c2e188428e87130cd6030c312913b0216178c57a8b691651005e13185e30bd2188430b83690b92171c00b8135003e01349ac82f906760a3c389851d1c9609c4056802b037a0334002804111ea09640d6404180820c64082401f826a005c1b485c70cfe188433886170ae20a2413480470a3a0a843aa8087003e2602043c03b010d072673d82191c5104d603383690213171c00640f98076001204dc6230c4a104c6988d1f1a2e346c6878d27080e20bc1c58a828077348c18b8e28806b20f44c040178136030c33f8671002e15c42f185e701363e5401a8095000a0da42e385390bc6342c6cb8da51ab2030401d409b806a19fc33880170ae208fc04a800306d2171c2e4862501f2026c4c091b306d9026e2f185e90c46189430b81b907f207fc0e48109130100d633f8671002e15c413185e7036e000c1b485c70b92188430b8035026a14743a48980806b0da42e480030b8e095c33f8671002e15c411f85e7012a042c2f185e9006a3e5404d8b4d09160f2c6b88e8307b6391a04dc0070602326201ac00304ae096413186830cfe17a407c863d005608e406b40178a7213b413185e9002e0dcc04d821d000a089c1228e7b1ce61c0c19f899f127a12f401a8cf086e7000c1b485c70b920db612c810b1b250da633f86210ce2185c2b4856b0a32145c1418244835b06b46c9435b97062d742138ac486a73dd43e18f7886a30b2c00193a100aa01440f188f4862b0c543eb93d4869f0fb474b434d9cce0b046f9428b85161a2a038c6250c4217a4038434ba002000a1a4c71900a207da1a3d4ff0aa50bce1798f81105a3daa179c82b1edd0ba6a7f8d2316d2293a163d0f321aa20ac86d428d8ee607ca143cafb14fa2e541638c46850b36b4947875880c71a6c0314139909a) (ReplayFast.packedGroup 6 0x18420e8b5c80c33bec041811280b701543298819107e1ae49748ad300aa00543298819107e207c13992e90eda05ec0d486b900761ab44c6834504060e0c02f80ff0ca626348908481006609cc3f38aaf14fa063c67d8a6280ab19d44da92e8807f04b478a403b8ca609cc00a81df171a023201cc65310324a6c07d4033807600cc09080388067194c087898d007609cc02f86ad0d3649dc400927f23ee00fc2e28195048605941ab92e900661de40c34039892e194c087898d0076017c01c9005058600fc33a804186f24ba201fc653228205ac35c403986aa194c08782730fce005440c86ad0e3a00fc1bc92e903be070433a927f23ee20fc0a8830b0e7e070c02080070071010616a8b7916fe023c089403f84e61c742498653021e263401d80151032017c3568357007e1fec4e5883f25d2077c0e0874b28f219d41c2914102c21ae201fc04d06aa09cc40c86530d5a50cc86582f90dc603bc01f824b02364bac0af8182807f124c02f803f0b9a05ac02081a1205100fe13990cb0ca6043c78e849306aa1f9c40c805f250a058c28d8041107e1cfc01f404189260d54329810f000e010402a81cb038a2bfa01fcb3903422d3401f90d321a213cc7824055800e4c7417f85f5192900e601c8041263a17d41514041814a2ec201fc1bf16e6259c55f403b8ca600fc01d86b8807f05d48a0803b8cea21c201ccb2915aa2c345858061161d00be3bc876d0585008e3658ed10f763b4a00ac65300be098c1338023224226341ac82c3002a05a49bb402384ce098c329805f004600bc161803181e22632011c65300be00c4049401584ce098c00a8023131a01e2018c0290dda099c13180230dce1b7c40c8003246203ec0ae81a706b20ea418e402d94d62e1c0868be0803f07845b24017859232545b78c9102262c540ce8916800b001442b8224800b215c0028017076500160028a56802f000c00b80e30a0e007c12392c90059007e28380170ca6298c53e8a67003e49dc82e88010b2a2a146a08293222e12dc06384c30e7e23646ba8aa1126a2ab43229354803f298c3298aaf0bba18ec00f8d7522422ab455084d9141e4d34542401f94c62abc0ce86970006540c04f401790ae14540018031002e0f3c002805f14ce091c00f4031802e141c964824714cd005e00b80312592141a018c017000a000c42b8515079e017c00fd147155e06eca7f8a632a0626da00bc229000a000c129805f0ca6005c5318d75149a02bca7f801e802f08a4002825300be000c556801715424484016c0af29fe540c00fca311551005e3d28a630c8a167c26c82b508f22a12002c0051ac2141a002c00500062ac41268f49015e53fca8192cd1551001602d8a628003042c2f180171e3a1c7c13185e70c4a000401693d90a120014001801f101a20141fc8749232206dc07a8030800b005c38f85e704ba00ec1738005027a0722016c0010bc6005c38f85e70c46185c41f8804803f178c78e867f0c4219c430b8143042a15ba000c5e3002e3c7431086230c2e007c000802d107a00e4020800300aa00fc28f4055805a00e400b850b0f99010600b85e31e3a1c7c3108617054a09741f683bd008201540a382af0a3e171c1cf82ac80ab005c15282d306be021a01cc02d0bc6005c78e86210c46185c0a185570a3e00e412e800505b601dc1bc873c8073178c00b8f1d0006185c0168623107a44844c0402d8002007c2f180170bce17a43108617005a0d3c1e5803902862424043403b8c42178c30b801702860974002874d00ed00e62f4801f000200b400b80550c4a022401c821d04ba0cdc1bb86788073005c0448d070ce2185c00f85e7000200b42f193d9069e494c2848f1d0cfe051c00183331cf600c43ea849104a2366a018ce2520be0c1a016c0170a12178c78e86230c2e0ef41528589000646148c089808003007c2f180170c42189430b942507da00b49ec913b0062000c1c0800100ca050c10a80888003178c00b8f1d0702000c31293d92276098c2f38001007224240db8d1f0e9201ba01cc0170072178c78e83810a124f6402a871f04c60224079803a80cb389482f8adf160a107458a403b80761d2433e838306fe01c201dc00300de39843ea8e668073087404a80888063007ca1283ed0c4a005c2f1802d27b244ec28485e90bce0f3438f862304ba46143a682e71cb200e40028077006100162f18005028e242401d4039a0be2cb48c68473006900b600f942507da005c31186250c2e20f4016825d25ba00e472c40418c42185c2e491948073005c2f18f1d06b6266401c82f700b644846654039802e178c78e918d006a016c01c819d22422caa01ccd81105e35e201acc53084e2c52016c6230c2e20f400f942500060e0417b802d03120192016c5e3002e3c7430b801f284a0fb4310802d1c4a050c10a8066805b178c1c380011a3e24242ac8da8803f178c00b8f1d003e0e1c01a80390aae00b40208e630fb63982020c6210c2e005c2f18f1d0072155c00f8387006a022c016851f0c4620f4001806900060e04056816c805b025400285e3002e3c7413185e7036e092448493d9005a05f439880410b11022e2f180171e3a00d401c82630bce06dc31186250552104a033ce67002e02243e58e628073178c00b8f1d006a000c33f86230ce2185c01c80890ade20f401fc5c71301)))) (q (q (ReplayFast.packedGroup 6 0x4cc1328653193e01d412081cf0cce04bc4e3810705aa2f7c46e804d12c622bc0a5807325b101d60348673000e327c8908c8b01c216c4099826504620814030821f05aa233c3099123115a2f7c083804d029901a60038c9f2242322c2d891fd0efa08c403082d480cb068c1328653000e1404645869d1aea47f41188c9f007f0b5401f899518d9018e070869913f236b425c830280a703843af87d3050900a64d087c10231009e34d82650ca6009c8e79277228e017c014927f021e05d40b5917503c900a613286530d36009c8e991cf00a649dc0148d7529cd00a6003914704ca009c014823104820acc54b869b0ca6473c8e9819324ee015e25b85950ca60b5402b82df0225015e00386450102136427e883b129a20744458c53038e3e82014c69b0ca6473c8e99277228e178c02f86a9000e08a412881b1017e0694a6e8c35035607b48908f230ab20404110815105260f240d9875b07b20b9c03e8308804f1a6c003802718da00a48fe91f7152e0284164803f191612144fd8c52807f08141328653000e44846ba8c8305aa15dc0e58056805302840038265100230d4159819b004e31b401492770d36451c32986a9007e0b543be85c51aea320c54b82511916110c3158081042203845138eb31d7e17e43dd87cb154a3b043958170807f099440080070566009c6368c3524ee16543d2803f1906191426c82b500af1214629403f800e009c636869b09160bf2013c00704ca200434d865300be11040328a97004e1df46ba8c83007e0acc221862b01023ae40708c8a807f09943298d750d361df422088010ff21ff48a391fd01ba01a401f84e7103a00cc0fe875b1d2e21aa01fc4410931009e0038265100230d4220806500521fe43fe92770d36451c2f1865300be1aa401f91fd00c601d40c8814500ae0eec9b085d303a607b42bd802680eb1b8434d803f23fa099440084410ff21ff493b85e30ca61aa4031883300ea1b24278875b02be13ac1e581d9093101d6220869b23fa01a60e9849880c709949228498807f001c132844100ca1fe43fe9277228e178c354825100d201d401f876d27b61edc39a8733068a08cc8a1403f84ca1fe4220807505662a5c40080290ffa49dc8a385e30ca6017c354807703661e440a29121068a320c031823301024d8401f40778d36451c2f186a9046a461a03ac76f10a901a600382650566200461a844100ca2a5c10387f900be01a442a877500ea448451b845714f62d4c3aa8bde80eb01a413287f9088221543ba8a39000e200461a82b30336019454b92770d36194c02f8c830ba602040378ed5226a224c44081ee80df05cc7894069800e099415988010882019454b80290ff21ff493b805f00d201bc64185d3010214bc0d9814500c63c4c3dd87cb1e2a1cac788406f8ff2200434d865300be1aa4890826d0a6e0d641ab807d13b20cc2034c265088201948a382510d36178c35492e480cf457c44940658ff2200493b869b228e178c329805f0d5247dc93f810f0b8a05d40b581e522ea4e7c6818687144e0d5c51c889680c303843d2859d0fa6492a02dd121249a16f493b92f480ab40b489894ea809b0e3c1c88a96809326b40038a508073012401c8aa300fe2c7201cc0490bfe021452b4033903a2c02018c7130a1d009e6be800928763f2439d801b031a5272012c2ef0415007e16082d71dc90076a7f8002802b009c788400b9e9253fa000c481000100261e890b0800300040198273002a194c43886750d021a1442581950012450435c88010ffe2b044e5849706d60d7c0188e39047e007401c40099032212c4268024800309cc00a80010cea4ba400487fb0ffe272a004c0010cea4ba4004827300be002c00f829706f20c32020c0bd0d6a0f7a00fc653103220fc000869d006609cc34d867500be4ba43ce84810fce1cfc3aa87b50926174c54d801f16de2d34405841521a5007e0038075003d002e00480010cea4ba402f8b9a80030004004805f00162e6a000c00b000245043298481006609cc00a92e9092e00c201dd0470fb2029a01cd2e90d0a00cc00a88190ca60cf441f81af03821cbca384031909a2064a2786ad032a05ec03081508017194c40c883f04e61c7400091410ca61ae40048033002a206402f86ad00161d2c3aa81c1029e0de41ab804d221e00c40c585d2806335d407e400b801609cc38e80150012017c198829706221b8c1bc81c0801709cc38e80150002194c35c914100121204019805f10021fec1fc800b028a207c395872f07761a148b7803106ee164c2e982d30ae100c613980150e3a1fec02f86530066120400491410d7200041fc800b028a1cac24b86ad26c21cc41ab804d04a207440e6838d0055002e370884d0272070411a8ad3027a0d5c0268251033207f2000c00904e6005402f85e703be495c387800b027a19ac0178147070200045f740098072002432980308073194c1e2400980be00e402d80090076194c02a86b9228220642408033002a1ab441f80410ba615341bc845b25d202ec9b0823700c306541288335039a07b41054041802a194c40c883f032e010202dc03b0ca601548a0803910324a6c240803304e6005402f86ad107e016c425884d029e06bc0c8873126c20cc46a9823700f62c7c128925300c22f7c54b83911dfa0afc8554061800e37b415c8b41000e) (ReplayFast.packedGroup 6 0x19ca7f403d81324e3c8024031849a06ec018803d0087010c0048003045a00447d381f28087002400181f9045a004414782a511ea017c1ce8003051a075a01ec009000600c40fc822d051e0a9412688f50902049c02f80430d3a0c4c35b803d06a20d5c7d38340807b0a3c1528539045a011c0fc81bb05420b64175821307662f740ce80df0079010e057839d06ad00c625280090006017c0218049008602bc89080310006017c078855f0ca64c344858314808700c412682470012049c001805f0d5203a404c9005001e004ca7f805b2242203440486e3102e194c23c94348063091c093800300be00c404c9005008a003c021804f29fe1a7492693f900ba4a5413a935280bb000c093805f200a53fc34e80990026004416180e9048e1aa411e805d0ef61a2c22c821680bb017c8028117058500c6004800300be02bc018855f0093008c1654031815e448434e824d024e000c02f929500620b2c18a832f00ba1d5c39882ec8063000c011c77308cd0026001800900d6008c018824d037500c6001800900d6008c028805f0d4212a40c28271037619540ff40238046017c004871d0e26000c0358127009223d4a7f803080930124240802300121c7438c871300060a9403586d90dae49347a487b71e3223d4036806f83e2311a036c261033e1b1a024c4810046017c004871d0e321c4c00182a500d61b6436b8127048e093447a806d29fe493489087b7065e0122036c003001201ac47a824d048e1204011805f0e3a1c6438982a50db21b5c09381d704e200c492691210f6e012678c935300de0a1c13087ed15e100c60188c472a060bca018c2c714c226dc5c1402380620026004811500121c5405793430e1a1c5c7a48023037623d412391210d3a1b64093805f053601241ce80748093000c0368dfd140a0122011c009015e1c547a480eb001202bc38a870d2592017c1638c4680131b6c36c86d70902049c001805f00121c443878d4111ea01dc123824d037601e406c82ef29fe4484926832f0f6e01ec9a8875107920f8c5a68afb033a01fc03e802280ff001453f407d8d2e067404f407b91ea1204093822304260ecc5ee913f0fe220b40758c4680f3017c03b84a5200901de02f812700060d1c34e86bd0c2e01da004c6d90902000c093807d29fe1b5c03d805b0f6e01e41269121065e0bbc8af805f14f617f408f839d06ba11e47768fc900122f2a03dc00300be1c8403d81270006017c02794ff013214342ac82fb0fae17f203cc127000601e4390807d29fe158c2ac86be80fb000c02f807a80f3000c02f807900f722f402f8359200a0d8c53d4079a28e049c00194ff2592202203bc00300be1aa4030900080db02d403680a30716296203ac24d101203ac02f88f5048e049c00182e3058e01b45a540698a5e2d0a032c7b30bc1018e22d828a80c31b640f980d301aa116c34584811d39015e7ba885b216d014e1a983170f86428a026c6090c3e20048af404980220a341a84045a1ee41ec19190bc803f3bb4166801e807f000417b804524ee00fc64a404580020bdc0ca8b6f00be1aa4022803f0b8a16f42e08c95152e322c641889d0d361924070874104da3dd2022cc3505aa011464a800105ee2dbc90e89650346165402482c9009a4a0c54b404d8b961734645825b190501262478c6d07ca1002022c00105ee1a6c02291fd00020bdc2468c6d186a0b2448f8410808b209c61a8b6f162a066c3238431008a1254164900f009228dc2de82d4809310c4323819b201e0ac451b810d02a5011661a8b6f162a066c02f8c53221a0ce4636848f0592403c51b9249205100fe01f882704c900fe31c8c350fda2dbc246820d18d9009e14c8017800e09943298027192a005c54b810f191600fc08d85cd25420acc1188205038a012408391a311ae236446591df29d608ec06c80e5008901260038017152e0994329810f007e0124950823102360acc645929311b6258464f88dd05a9012693f86731b5d00fe00382650ca6005c54b810f1916009c64a8c830c6e12e401f8c070b8a160c1598231033a170c10281c512ca25bc4d291031116036407292930476041c022c07310be05e201fc007004e32541328653002e2a5c0878c8b0d2e028425c85ab05aa45b426c87a512be357449a87cb04d5005e0038027192a17741328653007e0acc0ce863b014201146418053191635d400b82d509b2079c2488c52808b02840038027192a00fc159813304ca448464585b1008a0b54030823100921f9c9eb8207091631b2024c2d50a4a067434b80070092013411d81c726a2314a026c0e10b6223044628953115a15243e993bc8093001c039807f17be1d54418910700ae28ea022c923025e094201fc0a104ca001c0138c9500ca04cc3298093009a00fc12091fd0ae6529433392d90d3a011460f8125025602ca01fc007009a320c2db809304ca009c64a80650266194c02f803f19160a5407084b900c605bc0c98bdf0616012409f8381045e01a43f38e0d05850126a80804929fe3df2034c22f041205ea01fc007046209943298d75007d01360498007004e3254032813304ca194c8908069191619cc2d880750462018416a861322461704270934517be3f141b7804d272501d632982410ae6199c96c94c3008a048a032c007186a01946419121191603842d881a30d2e)) (q (ReplayFast.packedGroup 6 0xc01680070036081400580230fe220b402a400f8006001c01080e5005a00140138001003a00d400d802b004624ec3688013053e003a015c003000e0014013800b0069001600291210006001c01080e1005600143288497005a124c01481cb040a04cc98885b1005e1ed42e084e10b224c040838fc50a4608ac7bf88d711b6254c45685490f7e0532002c003000e124c0148497005a08140028021091a006447692d2800b000c0038497092600a40168001003a005413b802f0f6a1d042db86430d3a01942de880f0c36135c2468019065a177474784291331000e006800510de00740008002804f0ae4019400b8d3649fc00540038006009a01ac003007d00ce0018a968063000c06d402f80060b52016c003059100ae0018a368053000c629402580063262011c003192900860018c8a803f171434e852d0152460430d858d020e0554949856b0f16235a00ec00305ed006e0018b148033000c63640178d62003200ac2b70006320a005c0030c921a6c8a38251006e22940054013800600d2008c003002d003e00180c08017192434d9277228e00e40ba80688013000c6ed400596de000e0068127001a002c0028003009e129400580050096000e002800b00060024a7f804900160024002800329fe129402f4009801e0334004800500060c7423984790049003e8908f4900160014001805f13ee0e1c1ae839d06c211fc05b807300e200b456f8a7517e207545c4400b800a003c00686a9015e1a740088003065612048908f49073a46fc005807700521f5c3b687b70b7a0172005d121065646fc05b877300620d740058079003e0af2008c00300f6016c0308022801f003405780050abe159c00180091e924a5493b814905de4fa2005c11508cd001600c84a508e60014001800b0e2607dc0088019001a091c007825d050600740f986e10eb6498c098828d0902004c13e801a8017007400a800500161e6c00182930e3a07dc00880210ef200ea00ec00d003a005400280030e3207dc009801106560d0405780190d52091c329869d22420574311918708e6085a00ec015000a095400c84a500cd005600c8003000a09741ee824d003a174413e82f129fe010c067869d0ad2171c0198014803b0f74001800504ba0c1447a801d005609740338349052201b200ec005000609741ee8305003209343cd84a511ea000c12e801d00061c7471e81f700220082015c4a5003100860f98066803b01ac0338051279a07dc36c81f2803300640058003000a09740228349001a000c02280af060a4b2447a829100dd00661af811c8017000c00c800b001900660068005000609f412a8033003a448405b8014800b00bc1ce8019015e019c1bc80030902540c002838b1ec61eec7b2401b80ce093c354821700c601040024019805e11cc006800904fe0a041ce811d049a1aa4240847f08f2000c34e912100fe01d435b80810106014c1b882f50042006400d8217008d0086239800d0902448434e80090d5211fc13180030f3601342b8916f005600840fa81b502ad00ae01581db061e40c401e81e880a7000c239839d08fe120400686a9023a0934004827f005e1a74890807f00ea1adc0408083050201f4033808500ae0084098805306fe1db451a4057873a019c001807d04fe0a04131802b063603441008053870a0b7402b80530f820162042c0190036085c18d4083826e02c400d821700c601f4033829d158e461c39987b680c70b84026806281031534127806680eb0034890869d001209fc140800324ee134c189402f88e60034004827f05020e7408e824d0d52120423f84790006032c13c82f102760bbca7f80cf03b61a74890832f0102134c01791810ad2185c18d402fa9fe1a7416986a90d6e157c2de807501060b749b0802f0709020e17a837f00750206448830480ff1a746ba85bd0a5a192409440538216014a014c10b005101f608580f880af042c02b407b8216056a03cc10b058d0056085801480ef042c08c40758216051a039c10b064d01c608588fa80df042c444406d8216078a035c10b03ad01a608581e480cf042c1ab405f8216401202ec10b1a21016e08582ca80b3042c85d404f82160b0a026c10b012d012e085834a808f099c031837700e100be085813b16ae214c3db80cb02fe01a401740398d7205ac35e4033807200cc00e9121008d00e600580028067000ca7f8481224200e40198653009500ce00182ef02761204890803900e600cc025c861009500ce8c08559224200243548255009a4fa40fd87ff009e20fc019801f0c62188c837404f82161d6c39888fa809700747a4912100b101260858552801b042c006404784de2b7a022c10b2a0d010ea3681ea803f007c776804311763b9a021c2cf1a51009e013827a807b07d4729824f229d00160028ab680631c54011400980be049c018803d2592002400194ff015e03da004c031007a4b240578653228e0024001805f0642010c1a182ea807b00f4240806e807b0024001803d008a0e740fc40458062451c404805f00620114057869d0d7e155c7a49147054d011602f80310006154c022800300120a3c018805f07b235f402582aa808b00c48a38808807b0e4c018c003006201ac004805f008a00f401184a5059500f6018869b000601ac324812700be129401e404580620934093800305de) (q (ReplayFast.packedGroup 2 0x4c00d8c07005e00c43dd80908027001c01181dd1e9a170c00989650912440c05c8018803f003c24b8003000e001401380150002007401a84930052204c0168003000e28bc00d81c50c86002c01185dd003e4b1c1b2802e801f00140138651021e001401392a10006001c00280270002007401a811b001e) (ReplayFast.packedGroup 1 0xc0038017004a00440068497000a009c0018007006a0004384800a8003000c003800f002a007c01085ab092e00b4000801d0c86001401380230012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34676 : (runProg 6 (evenMask 217) (s34676,get4 s34676 0) p34676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2988,(R Z7325 u16 16),(R u1 Z3 1)⟩,⟨(R Z617 u92 92),(R (R Z4461 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1357 u92 92),(R (R Z5441 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2205,Z6404,Z2205,Z2205⟩⟩,⟨⟨Z159,Z3324,(R Z7503 u30 30),Z159⟩,⟨Z924,Z4839,Z924,Z924⟩,⟨(R u95 (R u87 Z1607 87) 95),Z5754,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2323 109),(R Z6592 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3524,Z7843,(R Z297 u78 78)⟩,⟨(R Z1064 u23 23),Z4996,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1863,Z6018,Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R Z6830 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1193 87),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,Z6226,Z2021,Z2021⟩,⟨Z2734,Z7029,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z3044 107),(R Z7346 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4583 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1420,(R (R Z5501 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u107 Z2232 107),Z6450,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z179,Z3384,(R Z7601 u30 30),Z179⟩,⟨(R u87 Z968 87),(R (R Z4874 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u95 Z1653 95),Z5789,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6680,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z336 87),Z3581,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1107,(R (R Z5034 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1889,(R Z6064 u92 92),Z1889,Z1889⟩,⟨Z2574,Z6872,Z2574,Z2574⟩⟩,⟨⟨Z477,Z3816,Z477,Z477⟩,⟨(R u87 Z1235 87),(R (R Z5266 u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2056,(R Z6280 u16 16),Z2056,Z2056⟩,⟨(R u56 Z2790 56),(R Z7173 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3104 u92 92) u128 128),(R Z7377 u16 16),(R u1 Z45 1)⟩,⟨Z810,(R (R Z4702 u62 62) u126 126),Z810,Z810⟩,⟨Z1466,Z5640,Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z6488,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3433,Z7678,(R u1 Z200 1)⟩,⟨Z998,(R Z4913 u78 78),Z998,Z998⟩,⟨Z1756,(R (R Z5850 u62 62) u126 126),Z1756,Z1756⟩,⟨(R Z2486 u128 128),Z6728,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z365,Z3639,Z365,Z365⟩,⟨Z1134,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1134,Z1134⟩,⟨Z1962,Z6120,Z1962,Z1962⟩,⟨(R u56 Z2645 56),(R Z6921 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3882,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1286,Z5324,Z1286,Z1286⟩,⟨Z2080,Z6326,Z2080,Z2080⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7233,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u56 Z3269 56) 64),(R Z7424 u92 92),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1547,(R (R Z5700 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u45 Z2301 45),(R Z6546 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z262,Z3488,(R Z7755 u92 92),Z262⟩,⟨Z1022,Z4951,Z1022,Z1022⟩,⟨(R u107 Z1815 107),Z5974,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R Z6774 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z388,Z3684,Z388,Z388⟩,⟨(R u87 Z1177 87),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1986,Z6180,Z1986,Z1986⟩,⟨Z2681,Z6976,Z2681,Z2681⟩⟩,⟨⟨Z579,(R Z4128 u78 78),Z579,Z579⟩,⟨Z1323,Z5383,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6364 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7301 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2995 u126 126),(R Z7329 u16 16),(R u1 Z12 1)⟩,⟨(R u45 Z634 45),Z4476,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1364,(R (R Z5462 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u43 Z2214 43),(R Z6414 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z163,Z3328,(R Z7526 u92 92),Z163⟩,⟨Z931,Z4849,Z931,Z931⟩,⟨(R u95 Z1611 95),Z5765,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2327 109),Z6638,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z302,Z3547,Z302,Z302⟩,⟨(R u87 Z1070 87),(R (R Z5010 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1875,Z6036,Z1875,Z1875⟩,⟨(R u49 Z2531 49),(R Z6843 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1215,(R (R Z5206 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2041,(R Z6242 u16 16),Z2041,Z2041⟩,⟨(R u56 Z2750 56),(R Z7055 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3056,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z32 65)⟩,⟨Z724,(R (R Z4616 u62 62) u126 126),Z724,Z724⟩,⟨Z1424,Z5589,Z1424,Z1424⟩,⟨(R u107 Z2236 107),(R Z6458 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z185,Z3393,(R Z7634 u30 30),Z185⟩,⟨(R u87 Z980 87),(R (R Z4881 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5805 u62 62) u126 126),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6694,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z343 87),Z3593,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1122,(R (R Z5045 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u45 Z1905 45),Z6084,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2588 49),(R Z6892 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨Z1244,Z5272,Z1244,Z1244⟩,⟨Z2060,Z6296,Z2060,Z2060⟩,⟨Z2827,(R (R Z7179 u16 16) u30 30),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z3125 45),(R Z7383 u16 16),(R u65 Z65 65)⟩,⟨Z820,(R (R Z4724 u62 62) u126 126),Z820,Z820⟩,⟨(R Z1492 u31 31),Z5651,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u107 Z2269 107),Z6506,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3451,(R (R Z7688 u30 30) u92 92),(R u65 Z221 65)⟩,⟨Z1002,Z4927,Z1002,Z1002⟩,⟨Z1774,(R (R Z5862 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2493 49),Z6742,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3654,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1138,(R Z5117 u78 78),Z1138,Z1138⟩,⟨Z1967,(R Z6132 u92 92),Z1967,Z1967⟩,⟨Z2662,(R Z6927 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u43 Z528 43),Z3886,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1304,Z5349,Z1304,Z1304⟩,⟨Z2088,Z6334,Z2088,Z2088⟩,⟨(R u56 Z2850 56),(R Z7251 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u56 Z3273 56) 64),(R Z7435 u30 30),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4789,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5709,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2310 45),(R Z6556 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z270,Z3495,(R Z7782 u30 30),Z270⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨(R u107 Z1828 107),Z5982,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),(R Z6784 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z393,Z3710,Z393,Z393⟩,⟨(R u87 Z1181 87),(R Z5151 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1990,Z6188,Z1990,Z1990⟩,⟨(R u49 Z2699 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4156 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1339,Z5391,Z1339,Z1339⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6376,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R Z7305 u16 16),Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,(R (R Z7334 u16 16) u30 30),(R u65 Z20 65)⟩,⟨(R u109 Z660 109),(R (R Z4546 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1397 95),Z5482,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2223 43),Z6428,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z167,Z3353,(R Z7535 u30 30),Z167⟩,⟨Z936,Z4861,Z936,Z936⟩,⟨(R u95 (R u87 Z1615 87) 95),(R (R Z5772 u62 62) u126 126),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3557,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1093,Z5016,Z1093,Z1093⟩,⟨Z1880,Z6048,Z1880,Z1880⟩,⟨(R u113 Z2551 113),(R Z6851 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,⟨(R u56 Z1220 56),(R (R Z5220 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2047,(R (R Z6254 u16 16) u92 92),Z2047,Z2047⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7086 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3070 64),(R (R Z7358 u16 16) u92 92),(R u1 Z37 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z4642 u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1429,(R (R Z5606 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u107 Z2240 107),Z6470,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z189,Z3403,(R Z7648 u92 92),Z189⟩,⟨Z990,(R (R Z4896 u62 62) u126 126),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5816 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z6713,Z2435,Z2435⟩⟩,⟨⟨Z348,Z3615,Z348,Z348⟩,⟨Z1126,(R (R Z5056 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u109 Z1925 109),Z6094,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z6908 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3848,Z500,Z500⟩,⟨Z1260,(R (R Z5290 u62 62) u126 126),Z1260,Z1260⟩,⟨(R u56 Z2065 56),Z6306,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u87 Z2831 87),(R Z7184 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3150 109),(R Z7393 u16 16),(R u65 Z69 65)⟩,⟨(R Z824 u78 78),Z4736,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1496 95),Z5669,(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u107 Z2273 107),Z6518,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3456,(R (R Z7734 u30 30) u92 92),(R u65 Z231 65)⟩,⟨Z1006,Z4939,Z1006,Z1006⟩,⟨Z1780,Z5899,Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z6760,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3671,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1142,(R Z5128 u78 78),Z1142,Z1142⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨Z2669,Z6934,Z2669,Z2669⟩⟩,⟨⟨(R u107 Z547 107),Z4012,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1309,Z5357,Z1309,Z1309⟩,⟨Z2097,Z6342,Z2097,Z2097⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7263 u30 30),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3283 64),(R Z7448 u92 92),Z139⟩,⟨Z905,Z4794,Z905,Z905⟩,⟨(R u95 Z1599 95),(R (R Z5730 u62 62) u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2314 109),(R Z6564 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z277,Z3501,(R Z7788 u30 30),Z277⟩,⟨Z1038,Z4979,Z1038,Z1038⟩,⟨Z1849,(R Z5994 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R Z6797 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z397,Z3716,Z397,Z397⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z5156 u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1994,(R Z6198 u30 30),Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R Z7002 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z596,(R (R Z4246 u62 62) u126 126),Z596,Z596⟩,⟨Z1343,(R (R Z5401 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2176,Z6384,Z2176,Z2176⟩,⟨(R Z2968 u62 62),(R Z7313 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3031 107),(R Z7339 u16 16),(R u65 Z24 65)⟩,⟨Z676,Z4566,Z676,Z676⟩,⟨Z1416,(R (R Z5492 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2227 107),Z6436,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z175,Z3373,(R (R Z7588 u30 30) u92 92),Z175⟩,⟨(R Z959 u23 23),Z4867,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u95 Z1621 95),(R (R Z5781 u62 62) u126 126),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u45 Z2338 45),Z6666,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3572,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1099,Z5026,Z1099,Z1099⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z470,Z3799,Z470,Z470⟩,⟨(R u87 Z1229 87),(R (R Z5256 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2051,(R Z6268 u16 16),Z2051,Z2051⟩,⟨(R Z2785 u126 126),(R (R Z7128 u30 30) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3100 u92 92) u128 128),(R (R Z7365 u16 16) u30 30),(R u1 Z41 1)⟩,⟨(R u95 Z758 95),(R (R Z4686 u62 62) u126 126),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1433,(R (R Z5623 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2245 43),Z6480,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z193,Z3417,(R Z7656 u30 30),Z193⟩,⟨Z994,(R Z4908 u78 78),Z994,Z994⟩,⟨Z1742,(R (R Z5835 u62 62) u126 126),Z1742,Z1742⟩,⟨(R Z2482 u128 128),(R Z6722 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z357,Z3632,Z357,Z357⟩,⟨Z1130,(R Z5075 u78 78),Z1130,Z1130⟩,⟨Z1943,Z6112,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6917 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3866,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1278,(R (R Z5305 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u56 Z2069 56),(R Z6314 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2841 56),Z7196,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z88,(R Z3237 u31 31),Z7406,Z88⟩,⟨(R Z829 u78 78),(R Z4755 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 Z1506 95),(R (R Z5685 u62 62) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2277 107),(R (R Z6534 u30 30) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z247,Z3463,(R (R Z7738 u30 30) u92 92),Z247⟩,⟨Z1016,Z4944,Z1016,Z1016⟩,⟨(R u43 Z1789 43),Z5962,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),(R Z6767 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3679,Z383,Z383⟩,⟨Z1146,(R Z5132 u78 78),Z1146,Z1146⟩,⟨Z1982,(R Z6170 u16 16),Z1982,Z1982⟩,⟨(R Z2676 u120 120),Z6959,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4113 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1316,Z5373,Z1316,Z1316⟩,⟨(R Z2101 u120 120),Z6354,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7296 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z150,Z3319,(R Z7458 u30 30),Z150⟩,⟨Z920,Z4800,Z920,Z920⟩,⟨(R u95 (R u87 Z1603 87) 95),(R (R Z5745 u62 62) u126 126),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 Z2319 109),(R Z6584 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z292,Z3517,(R Z7794 u30 30),Z292⟩,⟨Z1042,Z4988,Z1042,Z1042⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z6812,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z402,Z3724,Z402,Z402⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2006,Z6214,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z7006 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z613,(R (R Z4308 u62 62) u126 126),Z613,Z613⟩,⟨Z1353,(R (R Z5415 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2201,Z6392,Z2201,Z2201⟩,⟨Z2975,(R Z7320 u16 16),Z2975,Z2975⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2992,(R Z7326 u16 16),(R u1 Z5 1)⟩,⟨Z618,(R (R Z4462 u62 62) u126 126),Z618,Z618⟩,⟨(R Z1359 u92 92),Z5448,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2206,Z6406,Z2206,Z2206⟩⟩,⟨⟨Z160,Z3325,Z7507,Z160⟩,⟨Z926,Z4846,Z926,Z926⟩,⟨(R u95 Z1608 95),(R (R Z5759 u62 62) u126 126),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2324 109),(R Z6594 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3525,Z7844,(R Z298 u78 78)⟩,⟨(R Z1065 u23 23),Z4999,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z429,Z3741,Z429,Z429⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z2022,(R Z6234 u16 16),Z2022,Z2022⟩,⟨(R u56 Z2737 56),Z7032,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z3045 107),(R Z7347 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4584 u62 62) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1421,(R (R Z5506 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2233 107),Z6452,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z181,Z3385,(R Z7602 u30 30),Z181⟩,⟨(R u87 Z969 87),Z4875,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u95 Z1654 95),Z5791,(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6682,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z340 87),Z3585,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1108,Z5035,Z1108,Z1108⟩,⟨Z1890,(R Z6066 u30 30),Z1890,Z1890⟩,⟨Z2575,Z6874,Z2575,Z2575⟩⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,⟨Z1238,Z5267,Z1238,Z1238⟩,⟨(R u56 Z2057 56),(R Z6284 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2793 56),(R Z7175 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3105,(R Z7378 u16 16),(R u65 Z62 65)⟩,⟨Z811,(R (R Z4703 u62 62) u126 126),Z811,Z811⟩,⟨Z1483,(R (R Z5641 u62 62) u126 126),Z1483,Z1483⟩,⟨(R u43 Z2250 43),(R Z6494 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3434,Z7679,(R u1 Z201 1)⟩,⟨Z999,(R Z4915 u78 78),Z999,Z999⟩,⟨Z1768,(R (R Z5852 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z6732 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3641,Z366,Z366⟩,⟨Z1135,(R Z5090 u78 78),Z1135,Z1135⟩,⟨Z1964,Z6124,Z1964,Z1964⟩,⟨(R u56 Z2646 56),(R (R Z6922 u16 16) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1290,(R (R Z5325 u62 62) u126 126),Z1290,Z1290⟩,⟨Z2082,Z6328,Z2082,Z2082⟩,⟨(R u56 Z2847 56),(R Z7239 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3270 64),(R Z7425 u30 30),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1550,(R (R Z5705 u62 62) u126 126),Z1550,Z1550⟩,⟨(R u45 Z2306 45),(R Z6550 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z263,Z3489,(R Z7759 u92 92),Z263⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨(R u107 Z1818 107),Z5976,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R Z6775 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z390,Z3688,Z390,Z390⟩,⟨(R u87 Z1178 87),(R Z5148 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1987,Z6182,Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6978,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4144 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1327,Z5387,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7302 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2996,(R Z7330 u16 16),(R u1 Z16 1)⟩,⟨(R u45 Z637 45),(R (R Z4506 u62 62) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1383 u31 31),(R (R Z5471 u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2216 43),Z6422,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z164,Z3339,(R Z7532 u30 30),Z164⟩,⟨Z932,(R (R Z4857 u62 62) u126 126),Z932,Z932⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (R Z5766 u62 62) u126 126),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 Z2328 109),Z6640,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z305,Z3550,Z305,Z305⟩,⟨(R u87 Z1071 87),Z5012,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1876,(R Z6038 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z6844 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3760,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1217 56),Z5207,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2043,(R Z6244 u16 16),Z2043,Z2043⟩,⟨(R Z2759 u62 62),(R Z7056 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3063 64),(R (R Z7355 u16 16) u92 92),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z4620,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,Z5590,Z1425,Z1425⟩,⟨(R u107 Z2237 107),(R Z6460 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z186,Z3394,(R (R Z7643 u30 30) u92 92),Z186⟩,⟨(R u87 Z981 87),Z4882,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,(R (R Z5809 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6696,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z344,Z3595,Z344,Z344⟩,⟨Z1123,(R (R Z5049 u62 62) u126 126),Z1123,Z1123⟩,⟨Z1913,Z6086,Z1913,Z1913⟩,⟨(R u113 Z2602 113),Z6895,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z3842,Z489,Z489⟩,⟨(R Z1253 u120 120),Z5274,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),Z6298,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u87 Z2828 87),(R Z7181 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3143 109),(R Z7386 u16 16),(R u65 Z66 65)⟩,⟨Z821,(R (R Z4730 u62 62) u126 126),Z821,Z821⟩,⟨(R u95 Z1493 95),(R (R Z5652 u62 62) u126 126),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u107 Z2270 107),Z6508,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3452,(R Z7691 u92 92),(R u65 Z225 65)⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨Z1775,(R (R Z5866 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z6757,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z376,Z3656,Z376,Z376⟩,⟨Z1139,(R Z5124 u78 78),Z1139,Z1139⟩,⟨Z1969,(R Z6134 u30 30),Z1969,Z1969⟩,⟨Z2663,(R Z6928 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z3966 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1305,(R (R Z5350 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2090,Z6336,Z2090,Z2090⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7255 u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3274 64),Z7438,(R u65 Z127 65)⟩,⟨Z883,Z4790,Z883,Z883⟩,⟨(R (R Z1569 u78 78) u126 126),Z5714,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2311 45),(R Z6558 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z272,Z3496,(R Z7783 u30 30),Z272⟩,⟨Z1034,Z4961,Z1034,Z1034⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z6787,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z394,Z3712,Z394,Z394⟩,⟨(R u95 (R u87 Z1182 87) 95),(R Z5152 u78 78),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1991,Z6190,Z1991,Z1991⟩,⟨(R u49 Z2700 49),(R Z6996 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1340,Z5394,Z1340,Z1340⟩,⟨Z2155,Z6378,Z2155,Z2155⟩,⟨Z2960,(R Z7307 u16 16),Z2960,Z2960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3009 43),(R Z7336 u16 16),(R u65 Z21 65)⟩,⟨(R u109 Z663 109),(R (R Z4548 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1410 u92 92),Z5485,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2224 43),Z6430,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z172,Z3357,(R Z7536 u30 30),Z172⟩,⟨Z956,Z4863,Z956,Z956⟩,⟨(R u95 (R u87 Z1616 87) 95),Z5774,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3559,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1095,Z5018,Z1095,Z1095⟩,⟨Z1882,Z6050,Z1882,Z1882⟩,⟨(R u113 Z2552 113),(R Z6852 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨(R u56 Z1221 56),Z5242,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2048,(R (R Z6258 u16 16) u30 30),Z2048,Z2048⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7109 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3080,(R (R Z7360 u16 16) u92 92),(R u1 Z38 1)⟩,⟨Z751,(R (R Z4644 u62 62) u126 126),Z751,Z751⟩,⟨Z1430,Z5614,Z1430,Z1430⟩,⟨(R u107 Z2241 107),Z6472,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z190,Z3405,(R Z7653 u30 30),Z190⟩,⟨Z991,Z4897,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5821 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6714,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z353,Z3616,Z353,Z353⟩,⟨Z1127,(R Z5063 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1930 109),Z6096,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z6910,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3849,Z501,Z501⟩,⟨Z1266,Z5291,Z1266,Z1266⟩,⟨(R u56 Z2066 56),Z6308,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u87 Z2832 87),(R Z7185 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3151 109),Z7399,(R u65 Z70 65)⟩,⟨(R Z825 u78 78),Z4743,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1497,(R (R Z5670 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2274 107),Z6520,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3458,(R (R Z7735 u30 30) u92 92),(R u65 Z237 65)⟩,⟨Z1007,Z4940,Z1007,Z1007⟩,⟨Z1781,Z5903,Z1781,Z1781⟩,⟨(R u49 Z2502 49),Z6761,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z380,Z3672,Z380,Z380⟩,⟨Z1143,(R Z5129 u78 78),Z1143,Z1143⟩,⟨Z1976,Z6156,Z1976,Z1976⟩,⟨Z2670,(R Z6937 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4042 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1310,Z5360,Z1310,Z1310⟩,⟨(R Z2098 u120 120),Z6344,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7293 u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u56 Z3284 56) 64),(R Z7455 u30 30),Z141⟩,⟨Z906,Z4796,Z906,Z906⟩,⟨(R u95 (R u87 Z1600 87) 95),Z5731,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 Z2315 109),(R Z6574 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z283,Z3503,(R Z7789 u30 30),Z283⟩,⟨(R Z1039 u92 92),Z4981,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,(R Z5996 u30 30),Z1850,Z1850⟩,⟨(R u113 Z2520 113),Z6800,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z398,Z3718,Z398,Z398⟩,⟨(R u87 Z1186 87),(R Z5159 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1995,Z6206,Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R Z7003 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z602,(R (R Z4248 u62 62) u126 126),Z602,Z602⟩,⟨Z1350,Z5405,Z1350,Z1350⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,⟨Z2970,(R Z7314 u16 16),Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3033 107),(R Z7341 u16 16),(R u65 Z25 65)⟩,⟨Z689,Z4568,Z689,Z689⟩,⟨Z1417,Z5494,Z1417,Z1417⟩,⟨(R u107 Z2228 107),Z6438,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z176,Z3375,(R Z7598 u30 30),Z176⟩,⟨Z960,Z4868,Z960,Z960⟩,⟨Z1625,(R (R Z5786 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z6674,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3574,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1101,(R (R Z5027 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1886,Z6058,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3800,Z471,Z471⟩,⟨(R u87 Z1230 87),Z5262,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2052 56),(R Z6270 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7139 u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3101 u92 92) u128 128),(R (R Z7366 u16 16) u30 30),(R u1 Z42 1)⟩,⟨Z772,(R (R Z4688 u62 62) u126 126),Z772,Z772⟩,⟨Z1434,Z5629,Z1434,Z1434⟩,⟨(R u43 Z2246 43),Z6482,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z194,Z3418,(R Z7657 u30 30),Z194⟩,⟨Z995,(R Z4909 u78 78),Z995,Z995⟩,⟨Z1743,(R (R Z5837 u62 62) u126 126),Z1743,Z1743⟩,⟨Z2483,Z6725,Z2483,Z2483⟩⟩,⟨⟨Z359,Z3633,Z359,Z359⟩,⟨Z1131,(R Z5076 u78 78),Z1131,Z1131⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R Z6918 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3868,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1279,(R (R Z5310 u62 62) u126 126),Z1279,Z1279⟩,⟨Z2076,(R Z6316 u30 30),Z2076,Z2076⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7206 u30 30),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 Z3250 95),Z7411,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1507 95),Z5686,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2278 107),(R (R Z6536 u30 30) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z256,Z3464,(R (R Z7739 u30 30) u92 92),Z256⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨(R u43 Z1792 43),(R Z5966 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2508 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z384,Z3680,Z384,Z384⟩,⟨Z1147,(R Z5135 u78 78),Z1147,Z1147⟩,⟨Z1983,Z6174,Z1983,Z1983⟩,⟨(R Z2677 u120 120),(R Z6962 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z559,(R (R Z4114 u62 62) u126 126),Z559,Z559⟩,⟨Z1317,Z5377,Z1317,Z1317⟩,⟨Z2102,Z6356,Z2102,Z2102⟩,⟨(R u56 Z2859 56),(R (R Z7297 u16 16) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z151,Z3320,(R Z7459 u30 30),Z151⟩,⟨Z921,(R (R Z4811 u62 62) u126 126),Z921,Z921⟩,⟨(R u95 Z1604 95),(R (R Z5750 u62 62) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2320 109),(R Z6586 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3519,Z7818,(R Z294 u78 78)⟩,⟨Z1050,(R (R Z4989 u62 62) u126 126),Z1050,Z1050⟩,⟨Z1858,Z6012,Z1858,Z1858⟩,⟨(R u49 Z2524 49),(R Z6819 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z403,Z3733,Z403,Z403⟩,⟨(R u87 Z1190 87),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,Z6218,Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z7007 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4362 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1354 u92 92),Z5416,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2202,Z6394,Z2202,Z2202⟩,⟨Z2976,(R Z7321 u16 16),Z2976,Z2976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2993 u126 126),(R Z7327 u16 16),(R u1 Z8 1)⟩,⟨(R u45 Z622 45),(R (R Z4463 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1360,Z5451,Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z6410 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z161,Z3326,(R Z7513 u30 30),Z161⟩,⟨Z927,(R (R Z4847 u62 62) u126 126),Z927,Z927⟩,⟨(R u95 (R u87 Z1609 87) 95),Z5760,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 Z2325 109),Z6630,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3545,Z7846,(R Z299 u78 78)⟩,⟨Z1067,(R (R Z5000 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1869,Z6022,Z1869,Z1869⟩,⟨(R u49 Z2529 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1197 87),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2028,(R Z6236 u16 16),Z2028,Z2028⟩,⟨(R u56 Z2746 56),(R Z7044 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3047,(R Z7348 u16 16),(R u65 Z30 65)⟩,⟨(R Z696 u30 30),Z4600,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1422,(R (R Z5508 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u107 Z2234 107),(R Z6454 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z182,Z3388,(R Z7603 u30 30),Z182⟩,⟨Z970,Z4876,Z970,Z970⟩,⟨(R u95 Z1659 95),(R (R Z5794 u62 62) u126 126),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6690,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z341,Z3589,Z341,Z341⟩,⟨Z1111,(R (R Z5040 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u45 Z1892 45),Z6076,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z6885 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z483,Z3823,Z483,Z483⟩,⟨Z1239,Z5268,Z1239,Z1239⟩,⟨Z2058,(R Z6286 u16 16),Z2058,Z2058⟩,⟨(R u56 Z2795 56),(R Z7176 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3121 45),(R Z7379 u16 16),(R u65 Z63 65)⟩,⟨Z812,(R (R Z4704 u62 62) u126 126),Z812,Z812⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R Z5645 u62 62) u126 126),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u43 Z2251 43),(R Z6496 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3436,Z7680,(R u1 Z206 1)⟩,⟨Z1000,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1000,Z1000⟩,⟨Z1769,(R (R Z5855 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6736,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z369,Z3652,Z369,Z369⟩,⟨Z1136,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1136,Z1136⟩,⟨Z1965,Z6126,Z1965,Z1965⟩,⟨(R u56 Z2647 56),(R (R Z6923 u16 16) u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3884,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1301,Z5343,Z1301,Z1301⟩,⟨Z2084,Z6330,Z2084,Z2084⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7242,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3271 64),Z7429,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4781,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1556,Z5706,Z1556,Z1556⟩,⟨(R u45 Z2308 45),(R Z6552 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z267,Z3491,(R Z7778 u30 30),Z267⟩,⟨Z1027,Z4954,Z1027,Z1027⟩,⟨(R u107 Z1819 107),Z5978,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6779,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z391,Z3707,Z391,Z391⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z5149 u78 78),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1988,Z6184,Z1988,Z1988⟩,⟨(R u49 Z2688 49),Z6979,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4150 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1330 u30 30),(R (R Z5388 u62 62) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6368 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7303 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2997 u126 126),(R Z7332 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z657 109),(R (R Z4508 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1385 u31 31),Z5475,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2218 43),Z6424,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z165,Z3351,(R Z7533 u30 30),Z165⟩,⟨Z933,Z4859,Z933,Z933⟩,⟨(R u95 (R u87 Z1613 87) 95),Z5768,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨Z2329,Z6642,Z2329,Z2329⟩⟩,⟨⟨Z309,Z3553,Z309,Z309⟩,⟨(R u87 Z1072 87),Z5013,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1877,Z6044,Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z6845 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1218,Z5217,Z1218,Z1218⟩,⟨Z2044,(R Z6248 u16 16),Z2044,Z2044⟩,⟨Z2770,(R (R Z7059 u16 16) u30 30),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3065 64),(R (R Z7356 u16 16) u92 92),Z35⟩,⟨(R (R Z747 u16 16) u31 31),Z4626,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1426,Z5595,Z1426,Z1426⟩,⟨(R u107 Z2238 107),Z6466,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z187,Z3395,(R Z7646 u92 92),Z187⟩,⟨Z986,(R (R Z4887 u62 62) u126 126),Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5814 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6702,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z345 87),Z3613,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1124,(R (R Z5054 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u109 Z1918 109),Z6090,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z6901 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z495,Z3845,Z495,Z495⟩,⟨Z1254,(R (R Z5275 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2062,Z6300,Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R Z7182 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3145 109),(R Z7388 u16 16),(R u65 Z67 65)⟩,⟨Z822,(R (R Z4732 u62 62) u126 126),Z822,Z822⟩,⟨(R u95 Z1494 95),(R (R Z5661 u62 62) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u107 Z2271 107),Z6510,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3454,(R Z7702 u30 30),(R u65 Z226 65)⟩,⟨Z1004,Z4934,Z1004,Z1004⟩,⟨Z1778,(R (R Z5868 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2496 49),Z6758,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3660,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1140,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1140,Z1140⟩,⟨Z1972,(R Z6136 u30 30),Z1972,Z1972⟩,⟨Z2664,(R Z6930 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z542 107),(R Z3980 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1306,Z5353,Z1306,Z1306⟩,⟨Z2093,Z6338,Z2093,Z2093⟩,⟨(R u56 Z2852 56),(R Z7261 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u56 Z3281 56) 64),(R (R Z7444 u30 30) u92 92),(R u65 Z128 65)⟩,⟨Z894,Z4791,Z894,Z894⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5715 u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R Z6560 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z273,Z3498,(R Z7784 u30 30),Z273⟩,⟨(R Z1036 u92 92),Z4963,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6788,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z395,Z3713,Z395,Z395⟩,⟨(R u95 (R u87 Z1183 87) 95),(R Z5154 u78 78),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1992,(R Z6194 u92 92),Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R Z6997 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z592,(R (R (R Z4184 u62 62) u78 78) u126 126),Z592,Z592⟩,⟨Z1341,(R (R Z5395 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2172,Z6380,Z2172,Z2172⟩,⟨Z2962,(R Z7308 u16 16),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u43 Z3018 43),(R Z7337 u16 16),(R u65 Z22 65)⟩,⟨(R u109 Z664 109),Z4556,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1414,(R (R Z5486 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u43 Z2225 43),Z6432,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z173,Z3359,(R Z7569 u30 30),Z173⟩,⟨(R Z957 u23 23),Z4865,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u95 Z1617 95),(R (R Z5777 u62 62) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 Z2334 45),Z6662,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z326 u23 23),Z3561,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1096,(R (R Z5019 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1883,Z6052,Z1883,Z1883⟩,⟨(R u113 Z2553 113),(R Z6853 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z460,Z3793,Z460,Z460⟩,⟨(R Z1222 u23 23),(R (R Z5245 u62 62) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2049,(R (R Z6260 u16 16) u30 30),Z2049,Z2049⟩,⟨(R Z2783 u120 120),Z7112,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3092,(R (R Z7363 u16 16) u30 30),(R u1 Z39 1)⟩,⟨(R u95 Z753 95),(R (R Z4666 u62 62) u126 126),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1431,(R (R Z5615 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z6476,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z191,Z3412,(R Z7654 u30 30),Z191⟩,⟨Z992,(R (R Z4901 u62 62) u126 126),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5826 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2476,(R Z6715 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z354,Z3618,Z354,Z354⟩,⟨Z1128,(R Z5064 u78 78),Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R Z6108 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6912,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z505,Z3854,Z505,Z505⟩,⟨Z1275,(R (R Z5296 u62 62) u126 126),Z1275,Z1275⟩,⟨Z2067,(R Z6310 u92 92),Z2067,Z2067⟩,⟨(R u87 Z2833 87),(R Z7186 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3153 u126 126),(R Z7401 u92 92),(R u65 Z71 65)⟩,⟨(R Z826 u78 78),Z4748,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1500,(R (R Z5678 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u107 Z2275 107),Z6522,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3460,(R (R Z7736 u30 30) u92 92),(R u65 Z239 65)⟩,⟨Z1008,Z4942,Z1008,Z1008⟩,⟨Z1782,Z5956,Z1782,Z1782⟩,⟨(R u49 Z2505 49),(R Z6764 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z381,Z3674,Z381,Z381⟩,⟨Z1144,(R Z5130 u78 78),Z1144,Z1144⟩,⟨Z1979,Z6158,Z1979,Z1979⟩,⟨Z2674,Z6942,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4044 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1311,(R (R Z5361 u62 62) u126 126),Z1311,Z1311⟩,⟨(R Z2099 u120 120),Z6350,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u56 Z2856 56),(R Z7294 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z148,Z3317,(R Z7456 u30 30),Z148⟩,⟨Z907,(R (R Z4797 u62 62) u126 126),Z907,Z907⟩,⟨(R u95 Z1601 95),(R (R Z5736 u62 62) u126 126),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2316 109),(R Z6578 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z285,Z3505,(R Z7791 u30 30),Z285⟩,⟨(R Z1040 u92 92),Z4982,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1852,Z6002,Z1852,Z1852⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z399,Z3719,Z399,Z399⟩,⟨(R u87 Z1187 87),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1996,Z6208,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z7004 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z609,Z4276,Z609,Z609⟩,⟨Z1351,(R (R Z5406 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2178,Z6388,Z2178,Z2178⟩,⟨(R Z2971 u62 62),(R Z7315 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u107 Z3035 107),(R (R Z7343 u16 16) u92 92),(R u65 Z26 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4581 u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1418,Z5496,Z1418,Z1418⟩,⟨(R u107 Z2229 107),Z6440,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z177,Z3378,(R Z7599 u30 30),Z177⟩,⟨(R Z962 u23 23),Z4869,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1643 64),Z5787,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 Z2357 109),Z6676,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u87 Z334 87),Z3575,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1102,Z5028,Z1102,Z1102⟩,⟨Z1887,Z6060,Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z6870,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3810,Z472,Z472⟩,⟨(R u87 Z1232 87),Z5263,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2053,(R Z6272 u16 16),Z2053,Z2053⟩,⟨Z2787,(R Z7140 u30 30),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3102 u92 92),(R (R Z7367 u16 16) u30 30),(R u1 Z43 1)⟩,⟨Z808,Z4692,Z808,Z808⟩,⟨Z1437,(R (R Z5630 u62 62) u126 126),Z1437,Z1437⟩,⟨(R u43 Z2247 43),Z6484,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3420,(R Z7658 u30 30),(R u1 Z195 1)⟩,⟨Z996,(R Z4911 u78 78),Z996,Z996⟩,⟨Z1754,(R (R Z5841 u62 62) u126 126),Z1754,Z1754⟩,⟨(R Z2484 u128 128),Z6726,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z360,Z3635,Z360,Z360⟩,⟨Z1132,(R Z5078 u78 78),Z1132,Z1132⟩,⟨Z1956,Z6116,Z1956,Z1956⟩,⟨Z2626,(R Z6919 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1281,(R (R Z5312 u62 62) u126 126),Z1281,Z1281⟩,⟨Z2077,Z6322,Z2077,Z2077⟩,⟨(R u56 Z2843 56),(R Z7218 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u95 Z3252 95),(R Z7414 u30 30),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1517,(R (R Z5691 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2299 45),(R Z6542 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z258,Z3465,(R Z7750 u92 92),Z258⟩,⟨Z1019,Z4949,Z1019,Z1019⟩,⟨(R u43 Z1793 43),Z5970,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2509 113),(R Z6772 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z385,Z3682,Z385,Z385⟩,⟨(R u87 Z1175 87),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1984,Z6176,Z1984,Z1984⟩,⟨(R Z2679 u120 120),Z6967,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z565,(R (R Z4115 u62 62) u126 126),Z565,Z565⟩,⟨Z1321,Z5379,Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6358,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R Z7298 u16 16) u30 30),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨Z156,Z3321,(R Z7492 u30 30),Z156⟩,⟨Z922,(R (R Z4836 u62 62) u126 126),Z922,Z922⟩,⟨(R u95 Z1605 95),(R (R Z5752 u62 62) u126 126),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2321 109),(R Z6588 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3521,Z7819,(R Z295 u78 78)⟩,⟨Z1062,Z4990,Z1062,Z1062⟩,⟨Z1859,Z6014,Z1859,Z1859⟩,⟨(R u49 Z2525 49),(R Z6820 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z405,Z3735,Z405,Z405⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z5180 u78 78),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2018,Z6220,Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z7018,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4364 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1355 u92 92),(R (R Z5417 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2203,Z6396,Z2203,Z2203⟩,⟨Z2986,(R (R Z7322 u16 16) u92 92),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2994 u126 126),(R Z7328 u16 16),(R u1 Z9 1)⟩,⟨(R u45 Z628 45),(R (R Z4464 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1362,(R (R Z5452 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u43 Z2213 43),(R Z6412 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z162,Z3327,(R (R Z7522 u30 30) u92 92),Z162⟩,⟨Z930,Z4848,Z930,Z930⟩,⟨(R u95 Z1610 95),Z5762,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2326 109),Z6634,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3546,Z7849,Z300⟩,⟨(R Z1068 u23 23),Z5001,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1873,Z6032,Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z6842 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z5199,Z1201,Z1201⟩,⟨Z2032,(R Z6240 u16 16),Z2032,Z2032⟩,⟨(R u56 Z2747 56),(R Z7053 u16 16),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3052,(R Z7349 u16 16),(R u65 Z31 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4614 u62 62) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1423,Z5588,Z1423,Z1423⟩,⟨(R u107 Z2235 107),(R Z6456 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z184,Z3392,Z7619,Z184⟩,⟨(R u87 Z979 87),Z4880,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1665,(R (R Z5800 u62 62) u126 126),Z1665,Z1665⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6692,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z342 87),Z3591,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1114,Z5044,Z1114,Z1114⟩,⟨(R u45 Z1899 45),Z6082,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),Z6889,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,⟨Z1241,Z5270,Z1241,Z1241⟩,⟨(R u56 Z2059 56),Z6294,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2813 u23 23),(R (R Z7178 u16 16) u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3124 45),(R Z7381 u16 16),(R u65 Z64 65)⟩,⟨Z813,Z4708,Z813,Z813⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R Z5650 u62 62) u126 126),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u43 Z2252 43),(R Z6498 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3439,Z7682,(R u1 Z213 1)⟩,⟨Z1001,Z4921,Z1001,Z1001⟩,⟨Z1772,(R (R Z5860 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R Z6739 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z372,Z3653,Z372,Z372⟩,⟨Z1137,(R Z5115 u78 78),Z1137,Z1137⟩,⟨Z1966,(R Z6130 u92 92),Z1966,Z1966⟩,⟨Z2652,(R Z6925 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u43 Z522 43),Z3885,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1302,Z5346,Z1302,Z1302⟩,⟨Z2086,Z6332,Z2086,Z2086⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (R Z7248 u30 30) u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 (R u56 Z3272 56) 64),Z7430,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4782 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1567 u126 126),(R (R Z5707 u62 62) u126 126),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u45 Z2309 45),(R Z6554 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z268,Z3493,(R Z7779 u30 30),Z268⟩,⟨Z1028,Z4958,Z1028,Z1028⟩,⟨(R u107 Z1827 107),Z5980,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),(R Z6783 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,Z3708,Z392,Z392⟩,⟨(R u87 Z1180 87),(R Z5150 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1989,Z6186,Z1989,Z1989⟩,⟨(R u49 Z2694 49),(R Z6983 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4152 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1338,Z5389,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6374,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7304 u16 16),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2998 u126 126),(R (R Z7333 u16 16) u92 92),(R u65 Z19 65)⟩,⟨(R u109 Z659 109),Z4512,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1386 u31 31),(R (R Z5479 u62 62) u126 126),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u43 Z2222 43),Z6426,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z166,Z3352,(R Z7534 u30 30),Z166⟩,⟨Z934,Z4860,Z934,Z934⟩,⟨(R u95 Z1614 95),Z5769,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2330 45),Z6653,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z318,Z3555,Z318,Z318⟩,⟨(R u87 Z1084 87),Z5014,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z6850 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1219 56),Z5219,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2046,(R Z6250 u16 16),Z2046,Z2046⟩,⟨Z2779,(R Z7073 u30 30),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3067,(R (R Z7357 u16 16) u92 92),(R u1 Z36 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4628,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1427,(R (R Z5596 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u107 Z2239 107),Z6468,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z188,Z3399,(R Z7647 u92 92),Z188⟩,⟨Z989,(R (R Z4892 u62 62) u126 126),Z989,Z989⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5815,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6704,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3614,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1125,Z5055,Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z6092,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6903,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3847,Z499,Z499⟩,⟨Z1255,(R (R Z5283 u62 62) u126 126),Z1255,Z1255⟩,⟨(R u56 Z2063 56),Z6304,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2830,(R Z7183 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3147 109),(R Z7390 u16 16),(R u65 Z68 65)⟩,⟨Z823,(R Z4733 u78 78),Z823,Z823⟩,⟨(R u95 Z1495 95),Z5664,(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u107 Z2272 107),Z6514,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3455,(R Z7703 u30 30),(R u65 Z227 65)⟩,⟨Z1005,(R (R Z4935 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1779,(R (R Z5872 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u49 Z2497 49),Z6759,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3670,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1141,(R Z5126 u78 78),Z1141,Z1141⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨Z2668,Z6933,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z545 107),Z4010,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1307,Z5355,Z1307,Z1307⟩,⟨(R Z2096 u120 120),Z6340,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2853 56),(R Z7262 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R u56 Z3282 56) 64),(R Z7447 u92 92),(R u65 Z130 65)⟩,⟨Z904,Z4792,Z904,Z904⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5723 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u109 Z2313 109),(R Z6562 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z276,Z3500,(R Z7787 u30 30),Z276⟩,⟨(R Z1037 u92 92),(R (R Z4964 u62 62) u126 126),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1841,(R Z5990 u92 92),Z1841,Z1841⟩,⟨(R u113 Z2518 113),(R Z6796 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z396,Z3715,Z396,Z396⟩,⟨(R u87 Z1184 87),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1993,(R Z6196 u92 92),Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R Z6999 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z593,(R Z4188 u78 78),Z593,Z593⟩,⟨Z1342,Z5398,Z1342,Z1342⟩,⟨Z2175,Z6382,Z2175,Z2175⟩,⟨Z2966,(R (R Z7311 u16 16) u30 30),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3028 107),(R Z7338 u16 16),(R u65 Z23 65)⟩,⟨(R Z665 u78 78),Z4560,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1415,Z5487,Z1415,Z1415⟩,⟨(R u107 Z2226 107),Z6434,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z174,Z3372,Z7574,Z174⟩,⟨(R Z958 u23 23),(R (R Z4866 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u95 (R u87 Z1618 87) 95),Z5780,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u45 Z2336 45),Z6664,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z328,Z3569,Z328,Z328⟩,⟨Z1098,Z5020,Z1098,Z1098⟩,⟨Z1884,Z6054,Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z466,Z3794,Z466,Z466⟩,⟨(R u87 Z1228 87),Z5253,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2050,(R Z6266 u16 16),Z2050,Z2050⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7119 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3099 u128 128),(R (R Z7364 u16 16) u30 30),(R u1 Z40 1)⟩,⟨(R u95 Z756 95),(R (R Z4668 u62 62) u126 126),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1432,Z5622,Z1432,Z1432⟩,⟨(R u43 Z2244 43),Z6478,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z192,Z3415,(R Z7655 u30 30),Z192⟩,⟨Z993,(R (R Z4903 u62 62) u126 126),Z993,Z993⟩,⟨Z1731,(R (R Z5830 u62 62) u126 126),Z1731,Z1731⟩,⟨Z2479,Z6719,Z2479,Z2479⟩⟩,⟨⟨Z356,Z3620,Z356,Z356⟩,⟨Z1129,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1129,Z1129⟩,⟨Z1939,Z6110,Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6913,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3861,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1276,(R (R Z5301 u62 62) u126 126),Z1276,Z1276⟩,⟨(R u56 Z2068 56),(R Z6312 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2834 u120 120),(R Z7193 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z3211,(R Z7402 u30 30),Z87⟩,⟨(R Z827 u78 78),(R (R Z4749 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1501,Z5679,Z1501,Z1501⟩,⟨(R u107 Z2276 107),Z6526,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z244,Z3462,(R (R Z7737 u30 30) u92 92),Z244⟩,⟨Z1009,Z4943,Z1009,Z1009⟩,⟨Z1784,Z5960,Z1784,Z1784⟩,⟨(R u113 Z2506 113),(R Z6766 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z382,Z3675,Z382,Z382⟩,⟨Z1145,(R Z5131 u78 78),Z1145,Z1145⟩,⟨Z1981,Z6160,Z1981,Z1981⟩,⟨(R Z2675 u120 120),(R Z6950 u30 30),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4084,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1315,(R (R Z5371 u62 62) u126 126),Z1315,Z1315⟩,⟨(R Z2100 u120 120),Z6352,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7295 u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨Z149,Z3318,(R Z7457 u30 30),Z149⟩,⟨Z908,Z4798,Z908,Z908⟩,⟨(R u95 Z1602 95),(R (R Z5741 u62 62) u126 126),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2317 109),(R Z6582 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,Z3506,(R Z7792 u30 30),Z289⟩,⟨(R Z1041 u92 92),Z4985,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨Z2522,(R Z6809 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z400,Z3721,Z400,Z400⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z5169 u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z2000,Z6210,Z2000,Z2000⟩,⟨(R u113 Z2719 113),(R Z7005 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4306 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1352,(R (R Z5410 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2200,Z6390,Z2200,Z2200⟩,⟨(R Z2972 u62 62),(R Z7316 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u107 Z3042 107),(R (R Z7344 u16 16) u30 30),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R (R Z4582 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1419,(R (R Z5497 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u107 Z2230 107),Z6442,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z178,Z3380,(R Z7600 u30 30),Z178⟩,⟨(R u87 Z967 87),Z4873,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z5788 u62 62) u126 126),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u109 Z2360 109),Z6678,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z335,Z3578,Z335,Z335⟩,⟨Z1105,Z5030,Z1105,Z1105⟩,⟨Z1888,(R Z6062 u92 92),Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3813,Z475,Z475⟩,⟨(R u87 Z1233 87),Z5265,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2055 56),(R Z6274 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2789 56),(R Z7141 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3103 u92 92) u128 128),(R (R Z7368 u16 16) u30 30),(R u1 Z44 1)⟩,⟨Z809,(R (R Z4701 u62 62) u126 126),Z809,Z809⟩,⟨Z1439,(R (R Z5636 u62 62) u126 126),Z1439,Z1439⟩,⟨(R u43 Z2248 43),Z6486,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u1 Z199 1),Z3432,Z7668,(R u1 Z199 1)⟩,⟨Z997,(R Z4912 u78 78),Z997,Z997⟩,⟨Z1755,(R (R Z5845 u62 62) u126 126),Z1755,Z1755⟩,⟨(R Z2485 u128 128),Z6727,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z363,Z3637,Z363,Z363⟩,⟨Z1133,(R Z5085 u78 78),Z1133,Z1133⟩,⟨Z1959,Z6118,Z1959,Z1959⟩,⟨Z2628,(R Z6920 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z510 u78 78),Z3881,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1283,Z5321,Z1283,Z1283⟩,⟨Z2079,Z6324,Z2079,Z2079⟩,⟨(R u56 Z2844 56),(R Z7229 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3258 u128 128),Z7419,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1546,(R (R Z5696 u62 62) u126 126),Z1546,Z1546⟩,⟨(R u45 Z2300 45),(R Z6544 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z261,Z3467,(R Z7754 u92 92),Z261⟩,⟨Z1021,(R (R Z4950 u62 62) u126 126),Z1021,Z1021⟩,⟨(R u43 Z1801 43),Z5972,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),(R Z6773 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z386,Z3683,Z386,Z386⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z5138 u78 78),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1985,Z6178,Z1985,Z1985⟩,⟨(R Z2680 u120 120),(R Z6973 u30 30),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z573,(R (R Z4116 u62 62) u126 126),Z573,Z573⟩,⟨Z1322,(R (R Z5380 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6362 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7300 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z158,Z3322,(R Z7502 u92 92),Z158⟩,⟨Z923,Z4837,Z923,Z923⟩,⟨(R u95 (R u87 Z1606 87) 95),Z5753,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u109 Z2322 109),(R Z6590 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z296,Z3522,Z7833,Z296⟩,⟨(R Z1063 u23 23),Z4992,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1862,Z6016,Z1862,Z1862⟩,⟨(R u49 Z2526 49),Z6823,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3738,Z406,Z406⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2020,Z6222,Z2020,Z2020⟩,⟨Z2731,Z7024,Z2731,Z2731⟩⟩,⟨⟨(R Z616 u92 92),Z4432,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1356 u92 92),Z5435,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2204,Z6402,Z2204,Z2204⟩,⟨Z2987,(R (R Z7323 u16 16) u30 30),Z2987,Z2987⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34676 ok34676)
