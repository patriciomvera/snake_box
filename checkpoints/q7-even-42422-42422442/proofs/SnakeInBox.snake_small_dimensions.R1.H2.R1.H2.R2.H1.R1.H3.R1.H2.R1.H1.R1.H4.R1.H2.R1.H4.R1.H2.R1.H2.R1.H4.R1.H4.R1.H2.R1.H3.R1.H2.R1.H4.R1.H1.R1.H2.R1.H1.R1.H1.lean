import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 11879637129) (lf 900806795349000222) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 122606687879206) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 8781587005880947834894) (lf 1990891) (lf 1990891))) (node (node (lf 13490135177) (lf 3178869) (lf 13490135177) (lf 13490135177)) (node (lf 1062946280693907620) (lf 1116998268757737518) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 1044951123838697520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 8707718976887310499876) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 16443023509) (lf 123157785346106) (lf 16443023509) (lf 16443023509)) (node (lf 1728707) (lf 765686707470549000) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 1071957873766400056) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 138555109113976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 936842186350477324) (lf 1810643) (lf 1810643)) (lf 8120967233))) (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 1044936280432230564) (lf 10604232734) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412634141899923931268) (lf 116009483075620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 828755800662409258) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270329483274) (lf 107212047761424) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026049810471) (lf 123153758814254) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 1071979319209607224) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 9003074048749571244070) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080563207) (lf 116561319805012) (lf 2080563207) (lf 2080563207)) (node (lf 7010591510958326464662) (lf 9150539929242110165056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 7674701293364533772296) (lf 680007) (lf 680007)) (node (lf 8121032761) (lf 1099005860212703292) (lf 8121032761) (lf 8121032761))) (node (node (lf 15100813471) (lf 105563317338136) (lf 15100813471) (lf 15100813471)) (node (lf 35738356211759) (lf 116008006303756) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 855781789896425484) (lf 6510321741) (lf 6510321741)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 112161729380396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877828) (lf 1062972118746890278) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 104464342564924) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764490) (lf 107212987285534) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1369129474381430828) (lf 9298059833138968330294) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523156041) (lf 1062965523690389572) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538450182190) (lf 8560118005998136262698) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10330573028832560988168) (lf 1135043458626453624) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 136352864600136) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 792714901499052044) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 1351843) (lf 9298275989428408090648) (lf 1351843) (lf 1351843)) (node (lf 106115691405495) (lf 14965768204) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 1062953972912341004) (lf 778319) (lf 778319)) (lf 3359007))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538393350181) (lf 837769590141796398) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 1044957720505810986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361843598295112) (lf 7674611236765148987428) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10035389090457605750792) (lf 138551552344110) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12550856883) (lf 1116992771602710582) (lf 12550856883) (lf 12550856883)) (node (lf 114912858284177) (lf 855758700151930888) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 1134986279256440848) (lf 1302683) (lf 1302683)) (node (lf 1531963) (lf 13825458254) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 936838887815544844) (lf 14564368585) (lf 14564368585)) (lf 139105000063196)) (node (node (lf 15369347237) (lf 86869874688030) (lf 15369347237) (lf 15369347237)) (node (lf 35738222010417) (lf 950352989393338382) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 765690006005432334) (lf 876645) (lf 876645)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3178813) (lf 548871) (lf 548871)) (node (lf 15637733513) (lf 113260301500446) (lf 15637733513) (lf 15637733513)) (node (lf 1613893) (lf 14966587452) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7010528441314304147476) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 13690830894) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323595) (lf 1098994319367241776) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 765703200144965670) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678052057092) (lf 13423108168) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 134152767963284) (lf 138550948364346) (lf 134152767963284) (lf 134152767963284)) (node (lf 51132995510293) (lf 7674638242969750470664) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 936853181466918972) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777367054) (lf 9298275985030361579536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570860077) (lf 116009886015530) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827027) (lf 1098971775351734284) (lf 1827027) (lf 1827027)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432214152) (lf 837764092583591980) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302198343) (lf 1062965521542905892) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1044928582776586282) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 918841536031588368) (lf 17043571204107) (lf 17043571204107)) (node (lf 34637770711055) (lf 1135043453861691438) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 122609505796156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 7010555475006696325162) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 9150593972437638709312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 8707800026287440527368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641107641) (lf 9003074061943710777406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12953329817) (lf 109961363914776) (lf 12953329817) (lf 12953329817)) (node (lf 69823350956079) (lf 14966587404) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 1062950674377408524) (lf 8389369933) (lf 8389369933)) (lf 3375377))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 8265096202707324796972) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147973) (lf 1004399485335765034) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 129753110380604) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381414416) (lf 918834387998048310) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535523123217) (lf 1062977069569114216) (lf 44535523123217) (lf 44535523123217)) (node (lf 131407344877774) (lf 936842186350624810) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88520954929289) (lf 6715326490739862650896) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 1135017065716875336) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1071938082556772364) (lf 1777753) (lf 1777753)) (lf 1135045111048913082)) (node (node (lf 1351717) (lf 6862963501421172195358) (lf 1351717) (lf 1351717)) (node (lf 105565935583414) (lf 122608700391436) (lf 105565935583414) (lf 105565935583414)) (node (lf 1827023) (lf 666610814203101198) (lf 1827023) (lf 1827023)) (lf 3490079))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59927477755949) (lf 1135007169977434158) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302231115) (lf 1098994318964588586) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 792723698397610020) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308986035) (lf 7822284280641524072506) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556881) (lf 639585917903945736) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104933028083) (lf 1044931877553012784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671579283) (lf 8264979093723850162192) (lf 10671579283) (lf 10671579283)) (node (lf 67624059232307) (lf 9298167936022699835476) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711950553) (lf 1098968476816801804) (lf 16711950553) (lf 16711950553)) (lf 8523800687)) (node (node (lf 10847144907794593103878) (lf 9150404802561591132190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 1004403881503293454) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942187) (lf 8707655914397899292686) (lf 942187) (lf 942187)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 116558836432926) (lf 12416491657) (lf 12416491657)) (node (lf 55531042086981) (lf 127558315409512) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 765702107344224292) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 1117005965339246638) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 1062965522482430002) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 828753594928267302) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 1135019269370642508) (lf 14295441557) (lf 14295441557)) (node (lf 34638307680295) (lf 9150485886046581620800) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 7674674271766769500168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 1044942872669356092) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014032031887) (lf 8264916047727113371672) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423205656265465914) (lf 1004392885984198664) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728715) (lf 855780690384781324) (lf 1728715) (lf 1728715)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1135001672419229740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 950352991003951142) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 96767761154096) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 1135014318145765392) (lf 43432789811215) (lf 43432789811215)) (node (lf 91276186993368266130636814) (lf 102266795671606) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405666967695) (lf 130856849883196) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930401964) (lf 8707655929791062081578) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12282159239) (lf 16644333688) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 138551351017536) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 747675606019325964) (lf 2023641) (lf 2023641)) (lf 9187586568371679461560)) (node (node (lf 15101075617) (lf 116558433779736) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705591) (lf 122606686879756) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 107756703416332) (lf 1843421) (lf 1843421)) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 9298167914032467279916) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 116009885728810) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1062957274937262148) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 878307491996762156) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 123157516910646) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 1071986467847127148) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1098971775351881770) (lf 1990771) (lf 1990771))) (node (node (lf 119307817394313) (lf 711647914417700880) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526425) (lf 136353133035596) (lf 12953526425) (lf 12953526425)) (node (lf 5973385241) (lf 10737909772) (lf 5973385241) (lf 5973385241)) (lf 8389500989)) (node (node (lf 1315106069256880132) (lf 774706005782396958) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 105015844192414) (lf 129756532932620) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709890896033) (lf 1071944681774759950) (lf 123709890896033) (lf 123709890896033)) (lf 3227941))) (node (node (node (lf 9731907719) (lf 3309933) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 12482723886) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 1004403883784994864) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 828752495416639524) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97317584773257) (lf 12483584058) (lf 97317584773257) (lf 97317584773257)) (node (lf 12416606357) (lf 109963645616186) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322190992) (lf 828750301493657608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980549875) (lf 8707800048277673082928) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805797013) (lf 9298023783451228373008) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 1117009264277127252) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 855775192826560524) (lf 16711884953) (lf 16711884953)) (lf 8523849825)) (node (node (lf 15503646887) (lf 102265185058846) (lf 15503646887) (lf 15503646887)) (node (lf 106115288670369) (lf 1004417075643023374) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925349) (lf 8781478919489890746382) (lf 1925349) (lf 1925349)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 15637881009) (lf 9298167906335885885470) (lf 15637881009) (lf 15637881009)) (node (lf 117111747322053) (lf 1004396186398179364) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 91270203015206) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 61027123601455) (lf 1117009263874179118) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062970472298815690) (lf 1004407182856798264) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429720636300764741676) (lf 1044926379994873894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 9150503900445091135552) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 936823494652952584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147497) (lf 1062963868517138492) (lf 8121147497) (lf 8121147497))) (node (node (lf 8191210140627843104910) (lf 9297978751853001097240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244535) (lf 122604673794056) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 1062946276330831884) (lf 1663131) (lf 1663131)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 102266124582956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 122606687060006) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 101165807665208) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 10201096216) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189365777) (lf 105565330604086) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125297806) (lf 1062972120357503038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324271) (lf 7010564482205951082538) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330428896601853558792) (lf 1335422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405189058262908952) (lf 1135012667670364224) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1728663) (lf 936826793187459084) (lf 1728663) (lf 1728663)) (lf 8523849851)) (node (node (lf 303139) (lf 9298167903037351002136) (lf 303139) (lf 303139)) (node (lf 34638307647519) (lf 122607358050316) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 130849266171916) (lf 16980353229) (lf 16980353229)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 11543756844) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 950367284923760682) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311524) (lf 6567806592340562624548) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 44533509398541) (lf 107214866432046) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289668611578869858322) (lf 136351656640566) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858317001) (lf 639585914816921608) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 9003074050948594499626) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822190145161560200) (lf 774698309201002512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526425) (lf 116562057658446) (lf 12953526425) (lf 12953526425)) (node (lf 8120901705) (lf 792723697592205324) (lf 8120901705) (lf 8120901705)) (lf 139104664527069)) (node (node (lf 15369347237) (lf 1008893184392413214) (lf 15369347237) (lf 15369347237)) (node (lf 4362592317) (lf 134155384815628) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764448) (lf 747675607495917582) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407))) (node (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125925) (lf 900825483422728238) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 122607358148656) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 1044925280483246116) (lf 7449960523) (lf 7449960523))) (node (node (lf 936845489248256136) (lf 927848738507571264) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16443138197) (lf 113262180548666) (lf 16443138197) (lf 16443138197)) (node (lf 696403) (lf 738665109706276872) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 855785088431390776) (lf 16712114405) (lf 16712114405))) (node (node (lf 120957017735316) (lf 113259361976336) (lf 120957017735316) (lf 120957017735316)) (node (lf 138001528610987) (lf 15033417824) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 828755793682972684) (lf 614427) (lf 614427)) (lf 8523620417)) (node (node (lf 12416508069) (lf 9150449838557864919070) (lf 12416508069) (lf 12416508069)) (node (lf 106115624206496) (lf 1071979316391034894) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 1044913185855340558) (lf 1925351) (lf 1925351)) (lf 3277107))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 15637815463) (lf 112160789856286) (lf 15637815463) (lf 15637815463)) (node (lf 1614019) (lf 116009886548010) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8781713106670514438158) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3195253) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184655018) (lf 1135012667535654958) (lf 129754184655018) (lf 129754184655018)) (node (lf 100344237589254090412032012) (lf 1044957720908464176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 8707800041680603316260) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 1116999922857476160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 9298167921729048674362) (lf 101167016476820) (lf 101167016476820)) (node (lf 1990867) (lf 7010528434717234380808) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618513108) (lf 8707746009480191049784) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960965571011592206) (lf 136349106503696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998013082) (lf 16644030584) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 1044928579017981964) (lf 1810635) (lf 1810635)) (lf 3162371))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 1044931881714614408) (lf 9298275992726942973982) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670170696942895236) (lf 122606552842276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 93469226270762) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 878304191582781456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770743823) (lf 16643981358) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 116011227922492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 6567833617236861780010) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 15033172003) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 9298113881832055013440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 7674728314962298044424) (lf 679959) (lf 679959)) (node (lf 136905775554793) (lf 1071986461069115452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 106113677910161) (lf 9150449835259330035736) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356211743) (lf 122605076070412) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 101159096745996) (lf 8389402717) (lf 8389402717)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 113261241024556) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135164195684672269221896) (lf 1071979318001647654) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 107762877497404) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764486) (lf 878304192522305566) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369121227842879504) (lf 900819989488533558) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750412365) (lf 1098994320709419076) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503516619794991923246) (lf 9002839863767970807850) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330573028832560971784) (lf 138551552360572) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622839) (lf 138551887888456) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 828743699054886924) (lf 1630359) (lf 1630359)) (lf 16980598971)) (node (node (lf 1368227) (lf 1134990677437808664) (lf 1368227) (lf 1368227)) (node (lf 106115691405471) (lf 116011227922444) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 1062963868517138444) (lf 1040479) (lf 1040479)) (lf 3408159))) (node (node (node (lf 40133315338245) (lf 3211625) (lf 40133315338245) (lf 40133315338245)) (node (lf 26941055082509) (lf 864791188308672558) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 1062965521945559082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 8560054952304818077732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389090457605734408) (lf 13087260718) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12282388627) (lf 1135007170112225334) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573265) (lf 936823494652559368) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 855780690384879664) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 79173293293584) (lf 1269907) (lf 1269907)) (node (lf 34638710399027) (lf 1117005965742243918) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885013) (lf 1044925280483049484) (lf 16711885013) (lf 16711885013)) (lf 1139548161054703836)) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 1004396184921784334) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 6789194530728616263694) (lf 942181) (lf 942181)) (lf 3326247)))) (node (node (node (node (lf 155659) (lf 3195197) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 9150512888952648220702) (lf 12416589989) (lf 12416589989)) (node (lf 46734412161093) (lf 122608298491966) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 792714902304587796) (lf 1597603) (lf 1597603))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 34637904994347) (lf 112158642372654) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886871749) (lf 116010422599730) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 7010528451209908797478) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220755) (lf 13423370312) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 12483280954) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 801715504489578504) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 1062953972912341052) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572064459407374) (lf 7822131139562495524888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311917) (lf 122604673400840) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827019) (lf 801737494051029004) (lf 1827019) (lf 1827019)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 864785690750468140) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1062972118612672548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1062942981286101034) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 1008913528579162128) (lf 17043571204103) (lf 17043571204103)) (node (lf 61027123585063) (lf 136347898544174) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 127557509644348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598604) (lf 7231916403891613597738) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12282159251) (lf 1117015865977405536) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 8781587002582412951560) (lf 1777875) (lf 1777875)) (lf 1121531563521933528)) (node (node (lf 15100813465) (lf 112160387203096) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956063) (lf 116009482878988) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 1071957873766367244) (lf 15101305045) (lf 15101305045)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 950357389318963242) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 130852622024764) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460909) (lf 113261912113206) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412305) (lf 1062977070374420584) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040935630) (lf 1044928579018129450) (lf 16040935630) (lf 16040935630))) (node (node (lf 88520954912905) (lf 86871082516496) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 113263388508236) (lf 16711622839) (lf 16711622839)) (node (lf 6510288981) (lf 90170691190796) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 1315075282931302404) (lf 94568603549726) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 864796144299327646) (lf 116012436029452) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826975) (lf 828750301896310798) (lf 1826975) (lf 1826975)) (lf 3522847))) (node (node (node (lf 9740205143286557491204) (lf 3342697) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 100064014286894) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291179273090748661770) (lf 950357389721616432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016101) (lf 8560081973902582349860) (lf 16712016101) (lf 16712016101))) (node (node (lf 97317584773263) (lf 100066497904694) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213631667) (lf 105565599039546) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085524113) (lf 7674485120582419595272) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641320661) (lf 1062946276330930224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550660251) (lf 102264245534736) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 765703198936973324) (lf 15101272217) (lf 15101272217)) (lf 8523735103)) (node (node (lf 10847144912192639614982) (lf 819742002056183838) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691389105) (lf 116008006680590) (lf 106115691389105) (lf 106115691389105)) (node (lf 942147) (lf 8781451897892126474254) (lf 942147) (lf 942147)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 15637880997) (lf 9298113863140357341214) (lf 15637880997) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 129757338665068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 90170691387428) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1135020364117164078) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1098994319501459506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 855775192826740774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220741) (lf 112163273293900) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 9298059838636526469184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 9002839845076273135624) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 1062957271447273532) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656064114732) (lf 950352988990685192) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056403) (lf 882802288551657484) (lf 2056403) (lf 2056403)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 94566456082476) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503843527) (lf 1004396186532397094) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1062946279820984368) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863553039) (lf 107212048416784) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 9150422830154240180278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 134154579509308) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 8781442906086034505770) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6715326495144419672198) (lf 16644595832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023577) (lf 12885934144) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777815) (lf 765690004797243404) (lf 1777815) (lf 1777815)) (lf 1121531562716496056)) (node (node (lf 123708011454617) (lf 9150539907251877609496) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638576082975) (lf 116009885581324) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 114354578489356) (lf 14832804045) (lf 14832804045)) (lf 3195157))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 1008900882987483180) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 122606955495466) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1099005863165591656) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 11544059948) (lf 44533509398543) (lf 44533509398543)) (node (lf 105564995944592) (lf 9150593966940080570422) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750363153) (lf 1071986468652433516) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 7231979454286396899370) (lf 7852679219) (lf 7852679219))) (node (node (lf 6789122479188201341064) (lf 774698303832293392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 138552156323916) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 107762877497356) (lf 6510288969) (lf 6510288969)) (lf 8389369917)) (node (node (lf 10773348923200854310916) (lf 819741997224280094) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 129757338238988) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 6272631653468280750094) (lf 123709622460577) (lf 123709622460577)) (lf 3260709))) (node (node (node (lf 10268778631) (lf 3342701) (lf 10268778631) (lf 10268778631)) (node (lf 59927477723149) (lf 1116994970222805038) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 96762593771568) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 855774093315112996) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 13087752250) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443187379) (lf 9298059835337991585850) (lf 16443187379) (lf 16443187379)) (node (lf 1008921229322158224) (lf 87970057519112) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104933028069) (lf 8781713125362212110384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832378005) (lf 864770301748576272) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276699) (lf 1135023662786642004) (lf 105015911276699) (lf 105015911276699)) (node (lf 761931) (lf 1071947978161569804) (lf 761931) (lf 761931)) (lf 8523849793)) (node (node (lf 127005875298439) (lf 837756400565698590) (lf 127005875298439) (lf 127005875298439)) (node (lf 869299194036617376) (lf 1044957718626762766) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990885) (lf 855761998687207438) (lf 1990885) (lf 1990885)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 15637815433) (lf 1008893186406088734) (lf 15637815433) (lf 15637815433)) (node (lf 125908377215173) (lf 950356289404665892) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1071947981517602854) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 15033172014) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 950367285863284792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824868412175078228012) (lf 1062940778772791334) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1677910023) (lf 14228414548) (lf 1677910023) (lf 1677910023)) (node (lf 105015642841255) (lf 113262583201856) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1044909887320457224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131113) (lf 1071971067906097212) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805829785) (lf 819738703521300504) (lf 10805829785) (lf 10805829785)) (node (lf 35738356244527) (lf 950373879711924232) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 1071953475719790604) (lf 2056347) (lf 2056347)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 837764097147093036) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 1004407181648838694) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 882806692772347960) (lf 7986815079) (lf 7986815079))) (node (node (lf 711647915559436422) (lf 13087473688) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622097) (lf 864791192469504054) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 1071979319612260414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291503) (lf 8707664936990316838954) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573011789929414664) (lf 1597566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1405189058732695576) (lf 112163608428616) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827015) (lf 1062927584632881164) (lf 1827015) (lf 1827015)) (lf 8389615675)) (node (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 69823216672815) (lf 116010422517772) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 134148203708428) (lf 1810637) (lf 1810637)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 9298276000423524368428) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 950373881993625642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760200) (lf 6789167521225479897124) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398537) (lf 107215269134382) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920815357227327522) (lf 138550679928886) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573325) (lf 765686706262343688) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880243) (lf 801737494722134064) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 819734300642885648) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 123159127523406) (lf 16711688377) (lf 16711688377)) (node (lf 5973286937) (lf 828752495148040204) (lf 5973286937) (lf 5973286937)) (lf 1139548161054703836)) (node (node (lf 1351813) (lf 10603577374) (lf 1351813) (lf 1351813)) (node (lf 35738356228145) (lf 122606285078542) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714698912) (lf 8707610878401625505806) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 3342703) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 927847081589604398) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 950363986791481392) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1062939679261163556) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 954870336271843392) (lf 3422724115) (lf 3422724115)) (node (lf 12416491669) (lf 116560715481146) (lf 12416491669) (lf 12416491669)) (node (lf 942163) (lf 747672308961034248) (lf 942163) (lf 942163)) (node (lf 16712114389) (lf 882806686598266936) (lf 16712114389) (lf 16712114389))) (node (node (lf 14765260954) (lf 9150512881256066826256) (lf 14765260954) (lf 14765260954)) (node (lf 138001260109995) (lf 9298276029010826690656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 93462515236876) (lf 1007643) (lf 1007643)) (lf 8389599329)) (node (node (lf 11208532105) (lf 9298023791147809767454) (lf 11208532105) (lf 11208532105)) (node (lf 106115221553312) (lf 1098994317085540366) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990887) (lf 1062927584633257998) (lf 1990887) (lf 1990887)) (lf 3326259))))) (node (node (node (node (node (lf 90119) (lf 3326265) (lf 90119) (lf 90119)) (node (lf 12416508041) (lf 918821193858514974) (lf 12416508041) (lf 12416508041)) (node (lf 1630403) (lf 122606956314666) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 765699907515662356) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 129753983303844) (lf 105561572507694) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827885064449117683724) (lf 1062965522348212272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 8707908128071660404772) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 134152768077988) (lf 1008908579568877626) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728659) (lf 7674611221371986198536) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 9003074058645175894072) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 138548129792016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126002723126591642) (lf 16912466044) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 1062942977795899404) (lf 2056413) (lf 2056413)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279761125512) (lf 1116979577463177246) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670172895966150788) (lf 1004407181514620964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 855777398426681386) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483268) (lf 878307490117713936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61027123585067) (lf 16912449582) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 122608297689148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 6789194546121779052586) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 15033720928) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 954868682575216704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 8560172030501967134728) (lf 581655) (lf 581655)) (node (lf 136905641238745) (lf 1099008059235991612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123705863954577) (lf 9298023787849274884120) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956087) (lf 122605478772748) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 855785088431357964) (lf 6241820749) (lf 6241820749)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 9150512896649229615148) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1098994318696153126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 114359947362364) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 878307491057238046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11215908654132681342992) (lf 112162400469046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523155985) (lf 1062965524495695952) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877774) (lf 855777391849996330) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88520954929301) (lf 83572547584016) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526455) (lf 13422805064) (lf 12953526455) (lf 12953526455)) (node (lf 2023575) (lf 81367887151116) (lf 2023575) (lf 2023575)) (lf 16846315707)) (node (node (lf 1400995) (lf 774706000413687838) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 122608297689100) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 1062977062656868364) (lf 778271) (lf 778271)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 12214255662) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1071972721200316458) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016103) (lf 8707628904894762926116) (lf 16712016103) (lf 16712016103))) (node (node (lf 88520417992841) (lf 1008913531129298998) (lf 88520417992841) (lf 88520417992841)) (node (lf 16308953267) (lf 7379562422871689527354) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1071931485486940168) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936103172250681444) (lf 882802288551755824) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269899) (lf 100065222246416) (lf 1269899) (lf 1269899)) (node (lf 34638710399019) (lf 123159530176596) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 1062939679260966924) (lf 14564368537) (lf 14564368537)) (lf 139104597410012)) (node (node (lf 10846928735012479320070) (lf 7084369466302363254814) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575921) (lf 1004399483456716814) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 792711603769704462) (lf 876647) (lf 876647)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244349) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 9298086841542593069086) (lf 11879620745) (lf 11879620745)) (node (lf 55531042054213) (lf 116011631378500) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 8707691946493453205524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349391) (lf 1008919572671741998) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 122607492366386) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 792724797909237798) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408787) (lf 13691805772) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796967) (lf 1116994970625966138) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 7674647250169005228040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 1071961172301299772) (lf 16712130803) (lf 16712130803))) (node (node (lf 88521357615247) (lf 86871619387416) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423172670715281452) (lf 1004380791356112904) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056415) (lf 828759092217905164) (lf 2056415) (lf 2056415)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 11543101484) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 1071979317867429924) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 1071950180540858410) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226311) (lf 10939924496) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026049777679) (lf 138546921832494) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 129756532932668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930598572) (lf 7674638261661448142890) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671546503) (lf 1135030264486920288) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 1008911878103760960) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 9002947931467330224136) (lf 1827033) (lf 1827033)) (lf 1121531563521933496)) (node (node (lf 12953329809) (lf 113259898847256) (lf 12953329809) (lf 12953329809)) (node (lf 34638576148527) (lf 122606552645644) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1098979471933243404) (lf 15101305037) (lf 15101305037)) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 950360687853895722) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 134151156957244) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 1135014319085289502) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 927841587252805686) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1071984269629177960) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040902862) (lf 1062942977796046890) (lf 16040902862) (lf 16040902862))) (node (node (lf 101715631349909) (lf 9150296708473952649232) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297241) (lf 116561923440716) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385289) (lf 93469226123276) (lf 5973385289) (lf 5973385289)) (lf 8389566573)) (node (node (lf 1315106069726666786) (lf 9150359766565317345310) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 105565935583390) (lf 127557509644300) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 87970460172302) (lf 1843297) (lf 1843297)) (lf 3178789))) (node (node (node (lf 9740205143287027277830) (lf 3178861) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124849165) (lf 864793387331960878) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1004400585250062384) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 8707655926492527198244) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817679) (lf 107214598553654) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 9150449853951027707962) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322191048) (lf 7674512142180183867400) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712114419) (lf 1071953475719888944) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 138552693194836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 792724797103849484) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718)) (node (node (lf 88859811120685952352403462) (lf 7084387480700872769566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389089) (lf 122605076447246) (lf 106115691389089) (lf 106115691389089)) (node (lf 106994141370981130044981282) (lf 828740400788733966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 15637717129) (lf 123155906297886) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 130856850292846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1062939682751217700) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060967) (lf 113258154016814) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 116010825252920) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429788191944845590604) (lf 882796790993616934) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1745045) (lf 13825761358) (lf 1745045) (lf 1745045)) (node (lf 105015777091751) (lf 900825487046672448) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 855758700152324104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 1071964470836232252) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191075032088930599054) (lf 10200924184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1423205656265465900) (lf 1004399483054063624) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1728667) (lf 936845484885409804) (lf 1728667) (lf 1728667)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165191) (lf 1004399485067329574) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 97867272781874) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 10200834072) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 134155384815676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413527748780) (lf 9002803834970951778346) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 1405158271937331224) (lf 9298276011418640646208) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728711) (lf 792711602964119564) (lf 1728711) (lf 1728711)) (lf 1121530463204868280)) (node (node (lf 123708011454609) (lf 123155503644696) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216705583) (lf 122606955347980) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353237) (lf 127550328635404) (lf 16980353237) (lf 16980353237)) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 136350985551916) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 950363986388828202) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 747687702123823140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 11543273516) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 9298167919530025418806) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 1099008065611399276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395719213236274) (lf 8560145027595900534826) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7969822190145161576596) (lf 7084324422609508073488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2039993) (lf 13691240524) (lf 2039993) (lf 2039993)) (node (lf 8120967257) (lf 129753110380556) (lf 8120967257) (lf 8120967257)) (lf 68727329366077)) (node (node (lf 1417381) (lf 837756396002197534) (lf 1417381) (lf 1417381)) (node (lf 35738356260921) (lf 130856849883148) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714764496) (lf 738668408241160206) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309861))) (node (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 97318390292645) (lf 1135009369000722478) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 116010288382000) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 882795691481989156) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844690577) (lf 1135014320964337722) (lf 114910844690577) (lf 114910844690577)) (node (lf 12013838485) (lf 900822188511789114) (lf 12013838485) (lf 12013838485)) (node (lf 1008921229187940496) (lf 882793497022201864) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028053) (lf 1062947375842558002) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10738679956) (lf 109960827043856) (lf 10738679956) (lf 10738679956)) (node (lf 138001528610995) (lf 136354475212896) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 792726996127137804) (lf 761883) (lf 761883)) (lf 8523817057)) (node (node (lf 1035927981061849222) (lf 8265006123018195828766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624272048) (lf 1062965520066510862) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 882783596854083598) (lf 1876163) (lf 1876163)) (lf 3195187)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 15637880969) (lf 136350046027806) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172896167502018) (lf 1004399484933111844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 792727003643379754) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770743847) (lf 1117015860944044078) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815684) (lf 1044951124375568440) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639757) (lf 1071947978161750054) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 9150512907644345892928) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 1062924286098374664) (lf 729159) (lf 729159)) (node (lf 8121131065) (lf 1062977062656868412) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805829777) (lf 102264782405656) (lf 10805829777) (lf 10805829777)) (node (lf 35738356244511) (lf 1004417075240370184) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 1098975073886666764) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 105564659515436) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 950367284655325222) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1044936279357980728) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600770206283894702214) (lf 1135014318682636312) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605713) (lf 7527172402059630149686) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092016033906830) (lf 1099000917376532542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 828755793951522858) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028832560988180) (lf 1135043453861691427) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 113263120072776) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 1071934784021839884) (lf 2023647) (lf 2023647)) (lf 8523833403)) (node (node (lf 352291) (lf 138548666662936) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 116010825220108) (lf 69823216672799) (lf 69823216672799)) (node (lf 2072797) (lf 882809985133166604) (lf 2072797) (lf 2072797)) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 1116987274044571692) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 1004417077522071594) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757368004680) (lf 765702100633337892) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10035244958226898321416) (lf 1335342) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11289920813158002606098) (lf 12214845494) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858316945) (lf 792708304429219848) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 8707664940288851722288) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595987) (lf 9664053264) (lf 2080595987) (lf 2080595987)) (node (lf 136902151184537) (lf 136353267253326) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901657) (lf 90163980304396) (lf 8120901657) (lf 8120901657)) (lf 139105000128748)) (node (node (lf 1876133) (lf 1116979577059917854) (lf 1876133) (lf 1876133)) (node (lf 4362592313) (lf 1004392886386851854) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976446263456) (lf 8781397854696597929998) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227943))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768634470564) (lf 1008911876090232878) (lf 96768634470564) (lf 96768634470564)) (node (lf 59928820162573) (lf 1004407182319927344) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1071946878650122276) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 1008913531800387648) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443187365) (lf 9298113878533520130106) (lf 16443187365) (lf 16443187365)) (node (lf 679955) (lf 7674593206973476683784) (lf 679955) (lf 679955)) (node (lf 139104664461525) (lf 936849882932019256) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14765211796) (lf 9298086833846011674640) (lf 14765211796) (lf 14765211796)) (node (lf 855786745484361882) (lf 1117015861346893920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 855777391849848844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389599297)) (node (node (lf 15637733541) (lf 864777998329970718) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 950352989795991572) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1071934784022216718) (lf 1892547) (lf 1892547)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 15637880999) (lf 8265069173412979130398) (lf 15637880999) (lf 15637880999)) (node (lf 1663171) (lf 122607895838776) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 6494019607249497178132) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 129754184655012) (lf 13422362670) (lf 129754184655012) (lf 129754184655012)) (node (lf 100344827939109294114897932) (lf 1071979318672736304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 6494019617145101828134) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243006692703223812) (lf 107215269642304) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134152768077972) (lf 136351925076026) (lf 134152768077972) (lf 134152768077972)) (node (lf 1744981) (lf 792708305234821128) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 882809985133166652) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613777399822) (lf 9664708624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311931) (lf 1135043453995942008) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 1071950177184858124) (lf 1810587) (lf 1810587)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 1044936280432230536) (lf 819749693805674540) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 1004417077119418404) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 882798996190953514) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 1032238) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 116011630624828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 792726996932493354) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 123158187999296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 8560226073697495678984) (lf 974871) (lf 974871)) (node (lf 136905641238713) (lf 8781532989073698357310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123708011454623) (lf 864774699795087384) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356146207) (lf 14161281036) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 882806686598234124) (lf 8389369941) (lf 8389369941)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 9298086849239174463532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 950356289807319082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 127554087092284) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 927828389891956766) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430800) (lf 9298077847537477845046) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750412361) (lf 1071979320820219984) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040935654) (lf 882798990016872490) (lf 16040935654) (lf 16040935654))) (node (node (lf 84122774184073) (lf 711647909048991760) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184567) (lf 1117002667207360584) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 855765297221763084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171)) (node (node (lf 1466531) (lf 6715389548831227346974) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 116011630624780) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843423) (lf 1099008059235991564) (lf 1843423) (lf 1843423)) (lf 3473695))) (node (node (node (lf 9739988966106397196292) (lf 3260777) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350157) (lf 1116992771199516718) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 1071979318270083114) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 8781415881189735350308) (lf 15638257865) (lf 15638257865))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 12550824083) (lf 7527136375461634375738) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 6493893499862860808200) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724936103172250566740) (lf 936845484885508144) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1532059) (lf 819734305474789392) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 9150593983432754987092) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 1071946878649925644) (lf 15101272265) (lf 15101272265)) (lf 8523833455)) (node (node (lf 10847144912193109418018) (lf 100066161770526) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362543153) (lf 1004400582968360974) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 7674638246268285353998) (lf 942183) (lf 942183)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (node (lf 15637815461) (lf 927828393113272350) (lf 15637815461) (lf 15637815461)) (node (lf 46734143692805) (lf 116012436684880) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 1062930883168141332) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060971) (lf 13825065006) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960662733) (lf 950367285460631602) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 8707655927592038826022) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1253525) (lf 1117004870861127756) (lf 1253525) (lf 1253525)) (node (lf 34638441930791) (lf 109964048269376) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 828737102253850632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 936856480001851452) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014166282383) (lf 7822194189957278826520) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696767532) (lf 116009215262728) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1826971) (lf 96761050169356) (lf 1826971) (lf 1826971)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1116987273641312300) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503794375) (lf 1099000915631702052) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1098971778305130538) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 13087408144) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585039) (lf 7084387493895012302902) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858267791) (lf 129757338239036) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 8560081977201117233194) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282224791) (lf 123158389571680) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 738668406630367244) (lf 1777863) (lf 1777863)) (lf 1121531563521802424)) (node (node (lf 15100813457) (lf 8265096191712208519192) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148511) (lf 116009617113100) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980386013) (lf 104457765879820) (lf 16980386013) (lf 16980386013)) (lf 3391763))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350187) (lf 9150593961442522431532) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 1004403883382341674) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1044942876427747396) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 107212987940894) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 1099005866588143720) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407344877774) (lf 1071950177185005610) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119307817394325) (lf 9297870661063897497616) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581241) (lf 123158993305676) (lf 1581241) (lf 1581241)) (node (lf 8120901717) (lf 96767761055756) (lf 8120901717) (lf 8120901717)) (lf 8389566525)) (node (node (lf 10773348923200854310916) (lf 9297933719155262193694) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105565935550622) (lf 127558314950668) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 1044923084010487822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173))) (node (node (node (lf 9740205143287027277828) (lf 3195245) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59927477723173) (lf 1008908577555300398) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 950360688256548912) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 9002803831672416895012) (lf 16712016073) (lf 16712016073))) (node (node (lf 114910844559503) (lf 1008913531397734458) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416606373) (lf 864793391492759610) (lf 12416606373) (lf 12416606373)) (node (lf 941365585509941392) (lf 765699906710355976) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664576213) (lf 1098975073886765104) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627467) (lf 9150449830861283524624) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 14228111444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 91263491948556) (lf 14564270233) (lf 14564270233)) (lf 8523849849)) (node (node (lf 12282290311) (lf 8264979101420431556638) (lf 12282290311) (lf 12282290311)) (node (lf 106115691323553) (lf 1004407180038225934) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 7010591488410552565774) (lf 1892581) (lf 1892581)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 12416589961) (lf 9150593953745941037086) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943859833552900) (lf 950352990869733412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 765703206855852070) (lf 7852630117) (lf 7852630117))) (node (node (lf 909820593553129611) (lf 3441023) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34637904994319) (lf 14227767342) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697860) (lf 122607895019576) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788191944845590572) (lf 936839987327369254) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295408773) (lf 13826023502) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 112163071557696) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 882780298319200264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 1044949469739221052) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 100065759117336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 116007604027400) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1044931877552914444) (lf 2056395) (lf 2056395)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 819749698637578284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 116009617293350) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 855781796473192498) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 10939990040) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416622125) (lf 837769594705231926) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191291231262545068174) (lf 1004417078864248894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 801734196187250730) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405189058732695606) (lf 1116998269160849472) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2023635) (lf 78069352218636) (lf 2023635) (lf 2023635)) (lf 2056315)) (node (node (lf 8265006124671624741008) (lf 9150593950447406153752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823216705567) (lf 116010288283660) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 129749620326412) (lf 1810645) (lf 1810645)) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 138550008840236) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 1004407181917274154) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 6494019616045590200356) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878437907) (lf 1008906380545622070) (lf 63225878437907) (lf 63225878437907)) (node (lf 12396644407632368042000) (lf 1099008066416705644) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16846332147) (lf 8707718980185845383210) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822186296669536392) (lf 94567664025616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622809) (lf 9298276018015710412876) (lf 16711622809) (lf 16711622809)) (node (lf 6510288921) (lf 765702099425329164) (lf 6510288921) (lf 6510288921)) (lf 139105067245805)) (node (node (lf 11611185285) (lf 864777994169073694) (lf 11611185285) (lf 11611185285)) (node (lf 35738356260913) (lf 134154579509260) (lf 35738356260913) (lf 35738356260913)) (node (lf 8302034753247350751392) (lf 8707601871202370748430) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326245))) (node (node (node (lf 9731907717) (lf 3211631) (lf 9731907717) (lf 9731907717)) (node (lf 130304007577771) (lf 102263037575214) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 96763399077936) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 936838887815741476) (lf 7315742763) (lf 7315742763))) (node (node (lf 792721505079378056) (lf 900827140743299136) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16443138213) (lf 9298077849736501100602) (lf 16443138213) (lf 16443138213)) (node (lf 1728595) (lf 936836692550746120) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 8707718984583891894322) (lf 16980582645) (lf 16980582645))) (node (node (lf 120957017735316) (lf 112159850332176) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 801734195516096524) (lf 680011) (lf 680011)) (lf 8523817025)) (node (node (lf 11879637157) (lf 105563719991326) (lf 11879637157) (lf 11879637157)) (node (lf 106115624272032) (lf 1062972117136277518) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876131) (lf 936826793187835918) (lf 1876131) (lf 1876131)) (lf 3227955)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 828759099600830600) (lf 138549069316126) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 1004400584444756004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 801734202898137130) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 1135030259721961518) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1062965522885083192) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 8781713119864653971494) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 1135023667417153620) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 1071931485487333384) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 1071984262045827132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329823) (lf 837753102030815256) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956091) (lf 1098994316682887176) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 97860561813516) (lf 6510321749) (lf 6510321749)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 109962706092076) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729796874249) (lf 1062965521677123622) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1098979474886524984) (lf 7047274535) (lf 7047274535))) (node (node (lf 927820697673220230) (lf 107212585287704) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11215908654132681342992) (lf 109963377180726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 950373883738456132) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182222) (lf 7010591503803715354666) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 84628054252196339615170568) (lf 1135043453861691459) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515703) (lf 123158724870216) (lf 1515703) (lf 1515703)) (node (lf 1826967) (lf 765693303332175884) (lf 1826967) (lf 1826967)) (lf 16980599027)) (node (node (lf 417827) (lf 10201579544) (lf 417827) (lf 417827)) (node (lf 69823216607263) (lf 14160461836) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 1044939574134423564) (lf 794719) (lf 794719)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 1135001672554086444) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 1044951123436044330) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598311496) (lf 7010528450110397169700) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10035389090457605750796) (lf 1597486) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11289920815357025861650) (lf 9298276005921082507318) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573321) (lf 74770817318920) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 828759092486406192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 1116971880478523408) (lf 3959676955) (lf 3959676955)) (node (lf 16711622809) (lf 138552290541646) (lf 16711622809) (lf 16711622809)) (node (lf 15101272277) (lf 855774093314916364) (lf 15101272277) (lf 15101272277)) (lf 139105000128732)) (node (node (lf 11611185285) (lf 1134993975837835294) (lf 11611185285) (lf 11611185285)) (node (lf 4362592305) (lf 1004393985898496014) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 6494019603950962294798) (lf 843877) (lf 843877)) (lf 3260711))) (node (node (node (lf 13490069641) (lf 3539315) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693907620) (lf 12885426222) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 950367285326413872) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1098968476816998436) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 16443187349) (lf 954865384040333370) (lf 16443187349) (lf 16443187349)) (node (lf 1745107) (lf 6494019600652427411464) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 1062950674377441336) (lf 16980549861) (lf 16980549861))) (node (node (lf 14765260948) (lf 116557896908816) (lf 14765260948) (lf 14765260948)) (node (lf 1126004372998078634) (lf 1135030259856408672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827037) (lf 882798990016725004) (lf 1827037) (lf 1827037)) (lf 8389402689)) (node (node (lf 12416589991) (lf 109961766567966) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 122606553661476) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 8781505941087655018510) (lf 1892515) (lf 1892515)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p25671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec1098d271f0e34ac0ea82fd05de34646968d0d0c221b4c00486831a521d5446a8764801300240ea83610382090a004c0090f7d1fce31786ac801300243c6c1f919fa06ec17e82fb1a5a33b436980fb05bd00260fc8cfd005e34240e0800905260a546758d2b011e1a240ea8244801300247b94193832602ea004c1f919fa1fd43c487db0376084c693863f03d20134675808f00121fe43c6885d0fe61e144048f870382184436985ed0ce6091413c8d191a521d541c94f87805e342468c826719c5220e441888f10c50426283810889231244245859c90db22343f947bf85de34323c9c7930f7d1d9633a86390d2e17b4436888d10b11d763ae85850ec93e163a783949f07016c2a344258806109240dc81b110f21e44434873911e1fba3c8c79110e53e0644687d88fbb1e2c3ee485f8bda1e4442f4f7f8d563db633f86810b3933de6828d091ea60a2c18d8d2090b70b043ec888d0fd91e1e44787e6805f07dc01746d186ce34622f5c3651a3111963418244805f00bc68c41df81f60b62017c02f1a421b4469681df06c60bdc68641df83be00bc3c38d050da234b467b8cfd041634440178d21061e1b4469681bb10b633b40478ceb041e0bdc0268d271a1a119407d85ea9a471e343fc4cf7838209047a682f7173b059c1c04b9b848a1a246954787841634440178d2119fa0c3c3688d2d0376216c676829d06ca083c17b8d271a1a18fc07d81e70bd7220416c402f8da234b467b8d191a5200bc682825d0cee33f40dd885b19da082c68882f71a1a03ec186836705b21fdc3c587e91ee208da017c6d11a5a33dc68c8cfd0376216c67681df041634440e08d23041e0bdc6938d0d01f60c345cd8085011e33ac671804d005e11943ed87890f0e1fd400685eb05b92e6e6768d0d01f618fc0dd8b9b173a091412086030d1a1a241b083771a560b643fa87890fb6079c23282ad008e33ac01281030a86064c25a80c49a4734a40228ce31a46105c23f8273148133de68c86d11a5a18cc67e81bb10b633b40ef820b1a2207045cd8b9d1efe341410782f71a4e343431f80fb061a0d9c16c87f50f121f6c7b68cf7041634441078d270e421b446968cfd0376216c676820b1a220bdc68680fb061a0d9c16c83370fe622343ff4f7f8d061ab412182450eb21d5c1bb8f5a8da333f47bf86d1041e349a368cd190e9e082c688871f0c2218fc36886589ef7100c022863508413da63af86ac9017100c022863508451b460ef820b1a221c7c3088f7b1a1a216c67681c110c61e24405886f11061b9c37285070a1617a43688d230806011431a842508ee3da434a8d289ed334641858ce31ed20e441ca836104b60bb4682801d0d06091a7bfccfd10b633b41058d11041e349c308871f0c7e3dfc283850b1a46100c0228635084610dc32e88670f1a200c7b483369eff083c693820b1a221c7c3088d191ed20cdc400878911061d3c3734f7d911a1f927bdc1df0416344418681bb0da6216c67680fb05ba1fd43c487db0fe61e143ff820f1a4e1c7c2328337009a33de67b83d319d603ac169485b841e0bd41808d271a32343469686110e9e216a440c7db10e3223c3fa485b8da606fc1058d1103ee083c67e8d27061a1c7c37288810f0a1f643f98465093b001c16e4497802e091220bc49d0b06125a197cf4302f9077e20b8d230c6a09ec6948d1919c609d468281df011219dc125832f19da216c68682f71a5a185c696875519da00bc044867704962e6c7bd869b014621c43d1c84b0f453dee2018477084210947bcc5611eef16dc28c485b805e100c04481bd06ce03ec11b87e50f0a1e743d880a3021211dc2838424865f19dc0de82fb05ea0c046888d0d1a5a0d9c30b87550da608dc3f287e90f0a1e2c40488810fee0e3c372832f05b5105e67182751a0a022413d8d290cee06f468c824b0c3211fc01984171a1a0d9c11b885b0fc9105e01983fd05ea0bdc6768d2d0a16028c20b88198f42222440c485b8f0a216a7bac08904be028a7b9c2fd1a593dc60448ce28fa322243e84f6f8d1a0254123485b8f3a028a35ac78b10b617b2358c6b10be21ad27b6c1bd009a0a7c0f44f6b8f52030e44a87c08183030400b80c29ecf3dac7b38977098225e27b5c9751676131459e4f699a320f8c6884f67899e13245a54f638e363d8a7b2c04b0c7e07a27b1c74d17013d8621f8b409ebf19c4107862305093d76296852b02ca3d6e04a859c9a271c8438d8d129eb314b4295808d012216727abc08f0d0609227aac24f06ce28a2413c87d104d3d4e67e8d0905123412228c5c70ace13ac2eb419582c20652224c4510892151a7a8c6890d912f0e5e18bc50a8d3d3e1b882ed0c0209227a6c68b04893d2e1c28f498e8e1d1430644658c7e07aa22fc4650a5e117a7a3c4030a2618c421246878d0e1a142ce4f4588e2167434284bc9e87058c0b280248cc3224441c465f8cc2177c32f4f418382070c1124f3d8ace171c26f8f3d0b06175279fc5c9085a11b426c84b69e7b10b42e384df096d3cee2e384e50b5a1752366c68904911b2e36685f90d953ce63e088950f6d0dfe3e4885511350566120824502ce1a2c346859c82a70564299815286fb0dfc2cd837c9e6f18943384f358d3a1a8c3064f338d3e1a943064f3182d6065a797c161032d3cb60de82a506ca08ca795c1b9039d) (q (ReplayFast.packedGroup 6 0x432191c46d0b390c86190854506453f062c2858707013efe38085189f7b15ac0938341021e05527dbc5c71f6d3eee25880c09ef313fc7bc48079122201a7dcc4f9081614327dbc56b0bb13ed62de81671e5a0bfc0bc4fb382ce17aa41fc895107e14a27bbc4ff1eed3ec608785ea91332264419c87d10653ebe03281408db71c0436d4fad86a2054a695c1611a553eae281859c9f531cfc3af4fa78e221cba7d2c52502753e8e032813a9e63172c7984fa18aa6134c2e74f3187863cc27cfc5b50a311f2e40a87ca8baf16b427485d69f3b166c3af47fd91161ff27cdc8510f77222c3dd4f998e1e1c34306410d821a00927cbc5bd1e5b1d0c3af488591122212696c5bf02be173c426889502320ecc69647c19e5a1f027cac2a71dd93e4e27f85b30a313e4620c85149f1f16ec7c6c4dd08da12527c5c4ff0a293e260d785d89a2304646884f878b5e1d7a7c2c65706561cca7b9c06508853dc637686f90c193d56170837c9ea716f43b04f4f85c20e027a3c57102a93cb644a884c9a5b1f040c24d2b8b960f1409781969a1b171c2b48d0c912722544494d2985c20c92693c2e106860c92686c1b11a1934162e38d049a4310b42314d118b8a0e740af81849a1b16c42ec4839907222444114d09907222443dc4d058ad233f242ac6e90de618323e4c8550f9133f62d785d890271f0444a881299ef158c3974ced8aae173a0e7c039039d33ae199855d0281338e32986510a8d28be34486c691ab184438d865891a3188c35748818fde0b0242dc64f10b521ce43987ce8f170c3c320878a8463192411848658e3e196242ec7210cb1203e049859c900318ac3af44978c9e1a2424b81f48fcb0c2c3f247ff8d06090a3fac67d0509022e33d82a7011608d23f4c64f0d8d0e3e3e9838f0fcf21e440747e58372185439081cd066e1f3c44788008fb31c443cfc56d0cde1cc23c6c1c706360bb47a785fb002e07d23c5c1b90556079a3c2c08f04891cd62de875e8db716d43af469b9f021f322f5c5bd02f117a633b869a8bcb191430645e1838e17e430081f500320bb21cac67b1e590a2e0e38017003a07d42fd82ec846719d434b422f810e032c04d41e58062072e0dc81ca83a706e430a81d2805f010c7a3400983aa08cc0f281f91a220024682802f1a121784117828b072a348467b8d1907c217a22f0cd19005e34240f281f91a220f840f282330bca17840fe8d2703f234447c3802f1a120b043f8878b0e42219432c423383ca07f4693878d0c7234ac68c87850bd60bdc69086db06360d841ca82328e5b1cb429887348f1b34640f281fd1a4e07e46888f87005e34241f0878505ee34b4308871f0bd6348418d8395058219643f887899112219236dc1e506360e540fc8d1103fa349c696871f1f0e07043278a2f03ea006417686db0e590e560f280091a0a00bc68481c1072917ae0048d05005e342414585eb04651e160178d0903ca07e468883e100123414686836704660a2c2f48d20846700bc68481e503f234441f080091a0a06f47c382330ffe1f92368c67d0d5917a60ee81db03ca00246828f87005e34240e0828f051a34ac675864f00b207d451c83c111a23d2c0b6c16f02da00921cac28f051a34ac675864f046301640fa41e583ca0bbc68681d504621fa43c587f703ca00240178f530f1a2172118ccfd03ca084c693863f001200bc7a98d051f0e1b440de8233046217a4002800b03d2220416f41e5801200bc7a98cfd1a0a06f47c38d1103ca0e54686830d03ce1f6c3c487e70fea34641b387650bd208ca1cac02f1a22342446a81e5001200bc7a98cfd1a0a3e1c68c82f71a5a1e7c69486770eaa1f643c2880907291e7e01782270f3e2556321885b8cfa1b1a3cfcd2b005e34240048f531a221e7c7c38d0519fa079433d87ff0fb306f43ec87e503d2001411a479f805e0f9c684449d911e1e7a0f2cd1912aa00bc67e85e51a2200247a98d05037a3e1c68483e1093a08d4002885b03c91ffe3c287ed058112760178d091a220f844aa8cfd00123d4c68281bd0fca1f9c3c287890ffe1f6c19b81e5000a127468682f70e3a34b24aac009005e3d4c2f28d05037a3e1c4aa87850fca3dc411a4a2b8b721d7a4aacd1119fa0c346868d1905ee34b4404802f1a120f847c38f848f1b0d843c6449d801200bc7a98cfd1a0a06f47c385e50bce18fc11a8d270fce1fa410987890f1634443ed87f7061a12740f249538c021b1a3c1c783001921760048d05005e34241778d191eaa3432004c02f1a120024688885d11ab0f8468c485d83aa3e1c0178d090382217469088d519fa28ac00b808f19c603e467580cb12a6255414d8d2b0d12193c12183c103e928ae42e8d2111aa33f40ea8f87005e34240e08241048a1a246958a3d145a0f0414d8b9b19d5235642e8d2103aa002468881c111aa0c3468683710482217469080091a2223541868d0d06e20c2c0ea81c1003a0bb4300824291ab07547c3802f1a1223540478ce301f233ac065829312a5235642e8d2103aa3e1c0178d090382090412286891a560a5451583c1144d217642e808f11a921760ea8f87005e34240e0885d14592e6e02c82450bf207d246acce303aa3e1c0178d0901f233ac065829712a5217614c8b9a8ff3032c15f47bf85320b023b2c1bb061a0b6a004c7650d1200223b2c1f919fa) (ReplayFast.packedGroup 6 0x41c451c8991018621344248a3f0ada3f5a2dfc98f149a264c52585bf0f9329643ba8a548b7f067c4e581ad20e204642cf84f90b7e255c52c8a3514721c2c39e83bd1322057c3e187c501861f2440f878f109a226c233842720c61db425f84cb0d6e12d452150718b7a3f1a837c03f0849294e203859c949f294c3b78a4ea0db0d3c113506b8ef61dc452e506988121252833c3bf20b141965268a590ee2295a831c59f0b9d41862cf8848a0bf19947ea505d88163c3a82dc3b920b302bc0c44d298a6614c41e08d28a0af0ecc0c349598782059c4ac466d8cce19b430650558cfa1832829c0110b760cba817c0b1205e129a813c66f0e6529260c1815b02f926460af9026931f26444c78557149126462a8854b132141463168420905714344158486912f1e3c44b5033a066060a827c6310839413621684b48a8b3cd47ea875a82ab15140aa504b8b321262824c6310845411e0588186a08b108c3168498a08701640fa486b885221aa820c7430ec540fe3e085ce85d70bac36f503d8cd6183281dc57106be055a81cc4d10b9d40d681a8510a06f143c81ac661109e173a819c525094940c61d7815f1fc940be2bc8182a05b10b4278502b8cfa1aba43ac55f10e940a63a18760a04f0edc7ee50018f764002812c5b102f5408e21480b120464002696cd2d0a21408e41284449f4b111c222850b1f4940862b385d882ef010c0bb501f8b2e126a80ec1f10e2a19527f7cfef1009403e0b38743201d406e37b872ca033013c0415017823221ae058886aa02b1bec809c3550e5d404641987c6a01f1d843af859d0c561a04357500d8dee0d543964fc98dc23f22805c88b08c140261aa8732a00f18c43ae41399a1204e2802c71305ca1b7a294c529104e111201dc03b010520e63128f370bf61c0a095c44710721432081c12b0205400e3c790018f8a20c44354fff8b623fca7fec5611f7d3fee21684b69ff33f543af4ff7807e107a7fac62b0d5921be098886e9fe715a42ea44a39132128a240c40b0a1e1204415c82b107511062d2840b0882143a7f8c569108f16c442342e388163942081c2e302053fbe42086589fdb18c42104feb88da12d27f4c5af0bb53e862d885da9f373cac43982c89f1315e42524f458252040a696cd0902752e6e2d5855f0ba92256390844691230bd40fe8326911f0b84190488d8cde1cb2445c5410e652226021842090ff11b425b487d8912167243dc627083921e60ee81db084921d62d585d890df04ac012486b8b823e6a20dc4ff083505660e2815890b3155c696484b8b923d12424c5bf1f41073e31081ce908f171c7c4478d86e21e323ffc1c30ffd21160e28b9a8467183c1194497838a1ffa16fc1c5092d077e0df81de830f17140c342dd837e0b7216dc1bf05b50b660df82de846b06fc16c41e9837607a20f6c1bb03d9079e0dd81e6837b06f411a4237837a08da11cc1bd0471104e1fe8412882b0ff420a41cd83720732252c5c10949144627c85108a1b13e4286418b8b8a062a0c1c5c5030506262e281888edb170c3b644ab8b8212aa254c5c10951128e2e084a2894f170425341d1837207423dac8890f691e664448798902f223c40b47b3911e1eca3e7c88f0f9d20b6447886e905721f441647ab90fa1eaa3c7c88b0f1d207e448881e81fb224407e4811912220aa2bec8950af911ae408846a9087204443d4841902221aa40ec811103910ae425842a906b212c41a479b90961e6a401c879100517b644685ec8f0722343c14829911a21d23d3c88d0f4d1b5643f86d48bdb21642f6457d908e15f240fc8490af914a642185288f5f2114294478f908214a2235c82908d510ae40f842a81fb1ebc07e400d8f1e00327f3c63f03d706ec0f54fe5824606162e281849f23155c2e7c5bf0b9d16ce2b085b31f21175e2e385d69fa315c47e84fbd83563ef2118c1c30461022e0de808a8f0b07143c247d986961f620cac5cb03293d5e0e28f569e9b07147a646cd838a1b3220ec4030839108e20184228dbf140c36f41038a0a040a0fac1c303e909060e282408bb7171c2ed45d98b8e17622eac5c70ba9146e27f851a8a2f13fc28b4475880e11d220fc403083d10862018420896f172425b45dd8b8e1772124c1c50491090e0e28242848f07141234245838a091225cc5c9097112d62e484b48977172425d44bd8b9212f2176c1c705d93cbe2e58f2e832f172c0cb41998b960662695c19f1a553dbe0e28f6e9e77159c79d45198ac61462334c5bd0ada1bdc397872d0ebe1c3c3348fd48a3316dc27f81150a313c0e782850b1e053e6e0c185790949146637d851899db155c2df81411f3633b27f1c46d09313efe2db84ff022a3efa7f0c8070f85110641c84409fbf16b426d84929fbb171408c81849fb71bdc3974fd98f7605027ebcfd314693f563a0873f0c192096445882499fb171c67e47f791121fda7e9c7110dee0d0c3974fd18e220d3439945158dee0d5c396450f89f2143a20dc5151f22106c3574fcf885211123f5c5630fd53f360e083049f97188c306413d823204f27e4c4f9020a144240ac0e30f5b20543d6482f912a20ba7e3c7431f8b1bdc3af4fc38c861b124acc7431e9d11963bb89588287071423241398286147c09c47eb89fe1faa7c8c4ff1f213e7e29985450e5d1fae37a8f9e822f21f43f5410d822e))) (q (q (ReplayFast.packedGroup 6 0x172c1c08327079d449e3d1809a83e707cc1935125992e0f9c63c5123879a0c921d8c3bd076227b2890c5cb14da275c1db8a84a23b172c1e651078096441a88cc3af15dd444e15782ab17ca43a461a511185360a545f790e91875443e1d983b513f9442e18781e68737172c1d483a7073627ca01ac5c9006a443a87bc04b03d52f662e3877716ff1e043be8b7e979f0f946524bb1a1de2ec25e4c5c90b96013c0624ba588b213ca5c5c33f079d0f5e1eb83db192d0e5631c865a806b0e54885824b1782444c01a81cb0f9e1fbc1f290f6806b187c5ec8615179e18845e4802b006a2e2c8888ba4a1ef17242e590f6a2272f042e485cb039a1f3c3f783e521ef0b04164829b018e43da1cad10b049614ec29e853f0a5a0e545dc91130f9a1f5c7c08791223209dc5e08bd31786186c88e8bb121de44545ea511d8b9244745d1910f223f01341569106a23b17242e5808f018203141678047079e1b2c1858bd50c8207aa88ccbb9072a2f1488591130f9a3df42e485cb21e20b3c1f780c12232446e3658c14a233092c5da808b1745445633a9114a1e3172c87883cea22b1d4434b439583aa163c2c68397072a0e0c1c082e1222a2ee288bc34f0441445613b9115222e44641df83a720f62aea88cd1170b9627ac83d83a913c9445e2e583bb07720e8488c51158b96445c88a89e1074a447288ac3bd0746445288bc5cb14d6274c83d83ab14c50e560ea8395177209dc88b911b223e29dc1d3907b15dd447e88d911707560efc83d8a6ca237445c2e589f313aa0ea483d89eca22f172c88b911b076a0e7c88ed07b13ad446e88b85cb13c20e6c88cd07b13f9445e1db839d0766445683d8a84a21b0ebc53b4395a216443488987cd1efa092c5e083951769444e0dc824b039e072c0e6802b006a185430f8bcf17922e2c5d28bd92223144c22a510f8d962f52886d10517a9442e0ea8baca2131dc454151078c8207a2882c5c90d9543c687883cca20717242e589e1152a02c44b151018b9629ca87fc6a10c1943f63ba8b7684671d4411950ef8b921a248774fc38b921a247e150fb867a0ca287cc08f0d9943de0608ba2a1eb163c2bf817ca1e7213483150f18b1e163487850638a96418a878c2e1070943be32786cea1db07a432d90eb90821f8a874c5c90b96023c02c80c4939315c43994147876a0efc4e44133828e04ca873c0330826206404e50e58d0609dc3c250af8c7218548578f2a8d9319f432786c89e5700c479550e3889e3dea870c1a902e9437e86f8b3b098e2d2a86fc4c3099a2cf286ec5630b6a1bd47c5445588aa189c01f84229057153441550db8c4618ac39550d98a3a14942e787c10309435e2dd817ca1ab363c73482711dd5434e14382428cd719ac39847658da61d92868c03f0c4e115421050cf8d0618bc13c86aea19b044428b50cb8b6a16e421250078c5a401a6cece6f04da3672735ce6b1b2e09846b14e6b84da099c7354e619cc239dc12b8db29cc3096c12a8d609b033b246c0826d1cc10406184810105d942ee86590bb1af609646ae50bb84be42ea865cdb71cf6095c76650c9a192096c1368e64a193361412a8d64a18f063404680ba8d9312c436450c5869e0b2c1fa46958c1e1a5281ac54b2069430e1a783f4a1831c846d147ad8f5a215a83cc54b20f142fe26d85d4836706cc67e50bd9a9a09546a550bb84e2397203cc689048501ce03c80730049410e3279042a173116c10e845ca163067c85844a7894e10ae2b985ce825336ec38d8db48173150c094812d096e02e401243ff87fe18f421588690cb542de0b3817ca16b0df41c0816f048915de3e388330f8a171405884290f1e15dc25250b382ce05ea2c3c5850b0e0e0a239c4730049128e1dd86bd085211a4251876ca16305840bd417f82ca058c03b8071004905d60ba858702fd33b62698ceca15f196c856c8410fad0fe60d183c307f142ae0b58198a1530b448544f45833e42aa0b4c1691e8942ae2de816102f142a60d683f8a14f16e43548760a14b18547cd50a38cb601a4850c79b10d1427e25884f0a13b11a4253509b8572363a84cc775137d27a608e89e889d316b42745097968a1dbc5a15095930e1dbc4c245298b8210a429444e989d2176a849c6010d5d42460b3817890571694205882aa11f1f443d04eb59d6a42448478ea704da35d2848c24d04c609846bd508f84aa095c6c74eb59d6a39a46ac825b1cad3ad675a8d5704ce3972846c24d04ca0984766508b84aa09647754eb584a2093c6ae413381fe04ca559ceef1b3a096c75a4a7394e62acc1df83b513c52ace4e983b714c129ce84483b1077a2752533ca7315662b841da8a6694e7422453983af13b942261dc83ad077627ca843c555210d33b60328ceca10f153c2ae89ae8c8f191c3228546a10b167c2884b679366155c5b34fd78c4a3f5a841c5cb07a14206205850ea0ff02646db507d87023d341be49e9823227a283dc2cb050d41be837845a9f830f041708fc0944f0ef41df8a26a0f31f0483150778c9207d27d3c01101050d1e1a38fa6890315342405075811e0092422c08f108941ce1e083f49faf188c3ae4a39896213ca51ac66f09e9263e34482448fe71a0c3f945bf947a06c42df489b8b0617522dfca3d20ca16fc3e4c7c9149916fe52689930b7e292c0d6819f0b3e0c2c4ab89cb14b2) (ReplayFast.packedGroup 6 0x1cbc1cd4b8d806a02b45c68a3c81e300d40568a3d046603c45c6c39304862f14652868307b309cc65c40f1806a2f9c07880ad147a08cc2c7858d0afe02dc1c08c1f21ea0bd417c8a6b0d06091400b83d9044a188c7b443d98b1a15fc0fa85ef1ed108ce2e5912d07de0f341198b8d07b244a25c6d12d07de08cc2e583cf079a00d40568a3d038a07dc5c6830514d61a0c12280210c5607c430686f10d5928360598a0c94d729ac5e08bad04de2f4a5e4cb7517532e043b88b8294d300d40568a6914792e960e381c507091a3e347860c972b06ec7b24b9185c20f3a5c6c58f0b1a172c18a8380957742b432c4a6997522ffc1368c0891ef03ac0604315862a0f3a1ecc5cb17150ec61d88bb9178209845d643b194d230741338c22815b0f642c7858d0afe23dc05683b094d3098c1368c7887630f4c2e583b106860f3a47bc58f0afe05f41e980350b1e163429d853d0b8e14fc2bf852d05fe0bc417d875f07020ec41a183411786329465e8c250e9e09b4528877914bd02b6056875e87b323dc89683d307b22aec2c6853d0afe14b45f390f501ea2e3417c8a68971b0f4c2c7858d0b9644741828385079e44a40e283d3006a16342c5853d0afe14b410181f10e660ec43b086f10dfe1a0c357860d0806125255dd0f505ea44740fb912894d31d7c5344aa982be3f72535ca6b04e209b46574a7d8faa1e6c03343d987b232941f18c9887b30f641ee8c9694f701a43cd87d494f317e43574a6b984609cc6154a698e5e0ec2507cb850ef22dda4f0cf710e5d274e4a18775125923e63b88b2891ef44cc89243b18b8e2f641cd877f0ee62df21a0c5cb179e0d041d8911913f9236e1db8aae868344041a08aba918f0e04179875e8737171c1cd8bd9170e1de45bd439b8b8e2ce4595877516690e4e2e583410736443c1c947f98eea2aa23f2c5cb155a277c1de8a688f4f0fbc60247998f320ab41508be28f332f7c1538c328f1b14f429f90fa87371e341a0c39b06811e362e5839313da0efc57743938b962a1489080b707250e961d28aa68bdb17242e5895d13b602c454743a58ee22a6a1c9c39313ae0e944e9439387560ef453143418b960d0453b83ab13a90d062e5839d073e278215fc5cb220227848868a6a845f171c1178aa10ef62aaa117c7710ede2a7205bc58f0b1a3d3a056c2ff02f901c60388cb50e9a32ba038c7510e9e335a01ac8db00e20f4c01a824b03aa0b2c1a7827d220a1e3405b81e50fae1f3c42087ef015a2fe45f48be506822fcc1c982bf052a08bc1048bde872717242e380c701aa03645c68ba517e10d0630a863910b908be5f283d3171a035416440ad816e07943e787ef07a602b406582c8815b08bc04380b703ca1f543d187d30fce1f347c08031190e31e488f8c35015a0d0216bc0c9013502b66438087006206e41e985c90b96082464186150c720e3404d8361015e02cc0569083141e231c18d86b90f0631b416b85ec845f02dc0f287cf0fde1f543d187d30fce1f347c0803107a60e4c3fc911f18e231e461a822f0412320c1c683610fca420a05bcc1d185a2f7414d80b68f1b43a40478bc9043d02de60e83d30b92171c04387f901961fc43f687ef0f321e9c24e8bff0f1a2e44013804900d2027c05b843708ee13042768c268f1b1e3461648dba18a01c23c6c5c9151e257425080f3184d0e4e1c98c868d370324024806687af0f5c5f182af18cd0f5e15282a317f10f561a98fda872730b45fc81e510e61fe2117c22f17ca2e3406a82be845f021c1178341813603245ca42e58d360792045c69b223d01c61a081d5011609f411980710726307c1eb8c7907aa31c2119c5cb06e20f32045c071011643c41668be71812302c89583d5180d022e04582cd17cd022e13b81d5006a092c2e48bff223607943eb87911826186c88a8c0880e3075401a824b0b92172c03882cd17ce03043658bff18122f6c60a81e50f9a1f5c7c08f7d0f22447c0458c01180a080c13b8c110466304a038c1d5050e09f43418341038e163c2bf817b02fa044c0858be7183e4414038821f04521e3487486230c9223e446d860d05ca0ba4145824880e317242e385cb01ca01fc03880f311ee009411d83cd11f229f453d912114f2131c65b48f991f230bc14c9112985f444463e48f997f232ec14b8c8691ef17242e385fd11ee23e447e890711b61b3c26386bd198d307e2c7857f05e205f21a0cc1f0682171c5934c1f86822ccc3b883410eea2cbc29e852d06aa1cbc37b8b308683163c2c6912d17ce0d048978381059a0e4c5e7c5cb179e278e1d583a5073e278a5e7c5cb179e2adc1ce89ea979f172c1cc83a313e50e4e5e78c7c86830cfc89683930a7a14fc1a083248727092c01a81d5183e07943ea87a300620e4c5f3c58f0afe44c40be4393818e323404d808717ce03ac1f28c6c8683172c1e68361061644b40ea80350496163c2e3857f224e0d040db817d018e0bfc89a9137185e1b4c16d886d10121d3c1c95137806207943e687d510da1e8c11a800b013544d66118cb503ca1b4c3e6886d05b5449e878912d03aa00d4125853d0a7e0c0c19390e92262031c89a8c2317da00c40f28087224e1f5289ad131059a44ce1f183e518e144c62e385cb021e06da897c5cb079d44b62bf858f02f544ae60485cb067e0f641e78c0aa253163c2c6853d0a7e)) (q (ReplayFast.packedGroup 6 0x1c0a60fc4350979307613f874121a530562db859c90571a4441540dd8f560372081c1630205304e05782b901bd304608c90589817239c474802488bf1184816845e90af06a40878fac902b215c2688814981312e425e842d09e92fde19e83c105c20fd419081f70605146e7bd851a956f07041814561899a25d21b6c22d06d9106e2b0841a93e72fdc20f49e387460e7455b439993c60e644f9400f801e004405d4c078ace137c6904c0588d202c40c19011094930061ce811915523ce46754bff8abe3efa5fcce6d0daa3ac25fbc11302e92fce5f98ed71dee0d9c7854bf397e63b341b18eba97e70dac1b28ef497df1014280854697d321e411449eb8fca15947f689ea82ab14c40aa4be7838e070c1934be5886201721ccc39d07312f8e231845d0c4e1092037c4f90b4a207a036c06d000201ba5efc30906061b6417649eb82223dda0bcc5b702ce04540bc412d8b4a420207fc12d01fe00921ccc399073e27aa220c54d0881144e341851296cf167c81a46d5849a422a27ed08716cd13ee091905a81fb13f407e446b89f61b52200c40108d508ce2d88232828f18c40a341338b5a42fa028c05102652f762de90b297b7023c12041cf867a34a20dcc1b9039d1ffe13b87fe8ad7152c2cf903688a316c42284071835601c20d9c56b03652f662d78ff289771d0c36d4473897612e421a847287270b840ee81db072511460d7845097ab05ac2e587430b72167228bc4030b6e045428b4bd39dfe368c23f8efa979f12f42764bc58eea24ea5d8c6f70eb92eb60d68a8c9233155c2a88918974706b40878174971b16ec0bd4a8d85a20fea53ac5bd1f3a05ea534c5bd02f5297e486869311ad1f962db87e494bb100c2038fde949f157c2d58f8a89c7101c30184050bfa138c5274a5b8806101c24d4a518b920f62527c6c70969291e36384bc948b166c3b04a3b927628de35e88de8adf100c202856f08c128ce7308d809453166c2c281ad02f1289e2cd8734939f072485d826f219127361bb859c87b316f4203850107b1271e1db90468fcb1594866407d8806101403e856f08b91e9e2b88fd28f330fec3c6c20f060915fe2b88501080a1c4409385468a7f41e40c2453b8b7a0f62289c2770d5d0f663a183d782ce16721cdc6f70e690e4e19081ef03e205b41a0cf4907010afe0ea83048467138c0d785da828f144c21140f18cca40f2056c6430d0a1832038c5b11f6d00d61198071016e0fec01a80b7046601c40d483fa806b00d415f80ad0b1a14f429685bf202a1b6c0a380f0857f02dc1d84233869e01c20a3c5c720d6293a078c5c714be296c3ba8a5080e302dc01a80ad147a0ec42c7857f00e20bec0be4071a1ea0bd40388035015a28f42c7858d0a7a14fc1c2911d064a0d0465280f118ad01c61808035028e125c03841478a7a163417a83010dbe07740e0858f0b960e040388683028e0084306912903e20f3a038c58d0afe1d8c29e852d00e1051e01a814280e31cbc038839a81e3096c5e240b78b92163c2c680b701e20e5c0a38383072608cc3c682bf05a207dc36583d707b217b45f6825517b90f662e486cb07ae17b45f142bf8b92172c1ec42338b96440415f8a6921120ecc55b40f181e202dc11990f107de17242e58bdb07b30b4406042338b92172c5f780c101d6302a078c0f1016e08cc88283d9054e315c3d390f087b3319c658829f04aa271a119c58d0b8e15fc119875f0dee0e3e5538a9b05d31dd45514233954a171c1d2422f81622a32078c0b7015a00d451e80f107d628b405385c90a7a14b4882822f054e1e6462782030e6631843908a450d7a2972117cc67053e310c1018ca10b9214f42e5852d199a1ccc3908a45016a2732078c0b718ae00d48828a2d054e32ea05bc0ad006a1634119822f21ca1a0c8828243216a09141b080b705d2005c010853b01e230946528bef19762f141368a2d055a30ec0fa85ef0d5a07943a5838e81e300d411791050d06090c119858d216a0ba412280210a7643940a383d901e22f741368ba281e308bc88280350d06091412182330b1a42d417480210a76051c1ec87e5055e03c23f2cbd504da30b2078c23301e21dac85491028a77083c29d43d9a20a43945f68cb114521dac2e49103152a128460480f5195108be07882330b1a14f42bf852d0ec20f6451389cf17da28a43f2822f06a61ccc7e18cb114631dac5534a29855e0aa465890ef1871273e51383d901e208cc4e78bf714520abc1548cd321de3102514c57f0b1a1d8429e852d0fca08bc1a983f70e663f0c669876b035a440a4e7ca2704660f640a3857f0b1a1d84139826f139e1d443f24a27846603c42e485cb215203024e7cba3055e0aa45d889c7985a07dc62147e58b961f944ef8aad016e0edc53a43d98afe16343b08233006a329465c875107b217242e58a3114be291c4e786bd016a32ec5f789c58d121e120a3c0350b96051c4e28a33144e0edc05b8a28828f00d42e58a3713a2271c05b8146946f00d41df83b3077228ec05b8a3687b32f141ec8ca494d3172c15f9089220227aa4e3c5cb13a227141dd89c68a771a0c0e2853b0a7a07dc31786550c1903c607882330b1a163c5c68381175a441401a8683048a008417481c50a7614f4534862f041e18340fb8654975b15fc01a80ad147a163429e852d14d60bbc17b80710ec6) (ReplayFast.packedGroup 6 0xe4c0d682b3205e3e5c37b8b2ea05f2ccc3b88b308aab2cdc29ec77116690e4e2dd82b307264222253c77113790e4e0c085cd036e059c2dd855506a614647e38f93094e14f40e7871107261ccc33790608a7b42145b780c3109a4184831866f0ada132c39990570a6e14f438784a50d0e1b1a253c5bb1f8e3e4c28c855702321dc45b68aa50b3e02bc83387c30f8e030c3308833109a418c25384bf20ae11b481790b68aab0acc4c18ba90aaa2e0c2ab811905d22dac83387c30cc2416a845c4092069129e35e84cb094d42264dd8fc720fb26f43b889bea0c341f45b69061168541f62d1877110922d1282bcb610ee22d7a7c9c9850ee2261a60fc46d183d3dc607882cd04512fde2b18f9295331c44182872d0e5e14cc4484393909e198442680c3030217340db82b302322a648338bf7030217340db83c1067a0b840b383810e8e24ec1c94bf78232419c5c14a998aae2a641e0816705c20e043a3833d07260084862907c87270b8419081f11fba0e4c7b8830495330f04170833d06422fdc1fa8105022a07dc54c90570609421655384fb15b9420e00d8021080a02ec25b4f89905e030c0588189030e14947c450818232062283cc62f03aa1aba557c3b3155d41be354828494a7140452950698296089a82dcef71f2e041482bc6e1210940f681e8b0ea08b03246da44178936105c23684f2a07b134c4b64ab7838e2ada81ac59f0a193d6e2368f5b09790c8e2e48322949302c4524497d816a25f2819c5bb0b32126a652c5bb022a329436d502f8b760414834850e902f205c43145138162144a80bc5b7207915562dd903c8207042c0814513a05e149425444d982be4112252c46d09b24132159c7810eea2ccc82d85bd206a1dd40d484a5130e0acc3a181671f2e1d8428984d109a62d545a287010d3a3cfc52c8785070a0e0c17b83ef1d69144e2de87430ec23e5c3158167137e04642aa901716aa16842e7884d01862a9c3a180af09f6062456e8397068a41cc2898382a02f1b840b387430b9216f4236859d09fe2dbc5b39011820a3bda159c775035226fc08c9035130e129482d8b0b02be0acc25f84d109a62d545a2846d0e023cfc8268a59014e1adc0c187c7022e21ae8358aa685671dd458581a9137e0acc5aa85a110b22a9a159c77520b606a481a8987094a1e043808b0b02be26fc08c8aa7015e0ecc0c1853f0f8e1eac08b82b28e0311b42de86a90ec21d7424c84d920210ace55389bf14b20acc15c8b4500ca0382159c46d09b2415c8268afb152e16fc35b82b2894b416c0d485bd206a1dd42aa893b127226fc4c38b610232132c05884a502b615d40af85cf161621343a18f97018620bc3b08189202e21ac817862b072e109c5a286b707020e0c36c86830cda183480e8add07722a9a252c0b1099604642aa903303062d54061842b109a10a48318b4516de1c042d9442b8f8e030c419884d08561292835c3b3056540462cd8597202205f2819c4cb0b42173c42680c3105e40ca82dc7750ef62e1281cc5a120713eae3068f491f5541662ba85cea06711a40589032a0af16ec20c849485670ae411682b2a08f1f1c0618833109a129a822c0af20ad40f608a90b6a06f16ec286851108120414657ccaf092940d60d687750f022cca816c115189f1b6c2cd8c4e86ff0dfc0c544258c5a10925d2c1671749405612c8e228c3700ac30d81d0a023126c0a3c043028d210e42187e290ef20b443b47c18f822aa27f9c123074606224f1c3ab13c53f7e1ce83ab15e92f960f78be49fbb071c0e2837c90ff137443f4fc38bf21ab27dfc10f21c13ede30286ac980b08b475f49998232048c4cc4af780560742579caf3180a2bda7dad04509293dae55282bb13092a4e7b580e092c32a4c05889609f5b08ec1c24f9d82be271a7c5c2e106063de60ea82d29eef16c48484f6980b202ea7b2c4190fc93d6e29a859c9e9f059c5c648db877a236a79cc15f00dd3cde2a785a50a19360605884691b013bee316841c9def16f485b46ff8dfe1bc430647a18fba1e82220c429088133362b38ccc9b0306248088d8088eb1a3423a478381561e0a76bc2e1057d148e05884690b5217140af839d0e76061c29087c30a46207a75dcf0f08fe36ca730c10502f9360626284a49a5332cc644826919a933ae2b3842d09be117266bc4cf01c5334e26f842d0ace41bc6034c0588162bf2290c5c508d202c42628c050306148440f87c2999b137c2ea4cbd9eb6056265dc6230ce132e6234806e996f16146524cb5a02242725c8c38517220e0a657c59902f932a603f8462994b166c0be4ca18bea17f43384231843e08c41144a478bfa10143018407148d32661e883f6992f2b5c1dc8aa0991b013c05d4c87869e0b446334c83869e31f616583fa97d3113c2268be898e3107c20e8f7b007e189c1144c6da00e1072633c1b107f5231e0b385bd0e863ed41f688c698c318ac2894c57820a05d2080c1010609313e2db817c988717dc30286ae988302541244c3b8be6424a619c683048d15ce0e081c504f9121e114866d186512162428573090d30d62988533064d30ce114821f0c923cda617c4ad0b3930ae36b8748886310c403a8460984730ac6114c2d8a5a1672615c5f30c021aaa613c6bd01664272612cc25076e0efc5374c25960a0ecc550451b8b6e3de428d4c238c56)))) (q (q (q (ReplayFast.packedGroup 6 0x154e7368d6504ce39ea293c68b0485147e2de9028833b05840ce8a68894f32dc3b044a389a240fc27d41878312061c29285270af215ec25588990ed910b62d881b10bb10d3621e8412864b0d744e440358d1a0912006c325006a031c1c982b3001a06a41a68aeb02be10b48788701147a2c7c831903d16663cfc25283b7014e1adc0c387c7022e41ac53f442d801a06a4817434d83522cba192c00d03520c9442680c3069a40c42b8842d1fa62ae2216c4d922122a121a6c393001a06a45754325801a06a442680c307260acc57684d9150100d6006803509960c943bc9090864b06a458d4035801a06a401a8b1b0ef22d8201ac00d035210b41c9832521e200d483184a3069a43ec3bc8b6e89472bfc3bc8ae8864b02c400681a9085a00d48318325069a01ec53884a31eca129c3bc877f16e5129e59187711649128e5a487710efe2c521a6c3b7073a14645924325806a418c058800d035210b41c983250a322bfc1d58ae8864b01ec53883251eca2bfc574877315f90c9657a8771169101ee0c481870a3e416201ac00d035221340618f89006a13647ce839d150900d64268f89072e214441280c3085a00342b881a9072616ec25181270e220d345f3832506523f44397865705f2055c17b805f00a600d4524857f0a3e3f3c197807b094d144e41780c30a25129e7ef8ae48947278c46d8aee88871f1c82388330a3a12a2216c00d03520e4c15984a30886132c2164443856600340d48b1d0ef22d8a216c2b30352110c216884d20c629c45a3877921dd128e586877915d9124e2aa877f170d10b6058815f1f3a10b40c3444381863e747c4842d873a2cda09ac135001910ae057906a8733278c1cc4419835a3d3a175c71305d504b62a6812c86371a34620428b86360dc414585e1049110062ad8fa487ab16f48074183899215da095c70b094504861098890815b153409540a98aa234b2006c00d137e003420c81810b9a031c0db83d3024202a405685b303061f1c08b83d51e7e129438080a70d6e21ac2df43d5a1220f520c1c56d0232057c8188183014e02c479f8fd3159902b600682b3170502a60c085cd018e06dc090800d0832443c0548519015a0f56061884d20c62dba056c11902be16ec26c90311552060c1cb80a701622a54236835317621bdc1fa869d0d461d7c396873f015a1c447e9853305d3080c19440ad91da23ac30680ad086612f2054c00d221e106415982e916e2167c05442e9994a04862ab8119001a10640af81810b9a031c0db82b317520ba42b683d50802060c3e180c30cc2213409084bf09962dbc82b842d06a619bc22d905b0e59100605380b11e7e415a1eac2b30a322ea2174c2b31752003420c851920c2213406184d9154d048683185cf0b462dca054c8591555003620c815f0302173406381b707a60edc17484930a32003405489b10a96167c08f89ad1e7e129438080a70d6e16fc0c387c7022e41ac4ca411f876e057c05884cb085502a6174800d0ada06042e680c7036e10642498519076e1cf44c887cb113a02a425286b70eda1c141ea40a98152132c48b891506a619a2054c1190ada0edc0af85bb0a7e246c48e86f70eba1d7c3518fd50e1e018e331872a801b06042e680c7036e106417484930a320edc39e815f08ee171425388b9116a26c44d484f90a96167c26985531092436429f884d10a2149c090811f0186224c2be88250eda061c33c80a90802003420780630885129e1db815f0232155c4c887c50f76129c26980650a7e050409d891b123a0cac88a44a79212242c1a98bb10dee1cd4396869d0e7e03c2215c9c721b210aa249c493094d154e2a9815f11e2271a249c2e90ee210641db873d02be06042e680c7036e16ec2e2855713221f0c06187cb0cc2213444e8935126e14648308b6d0ada13e42cf9063103e12fc265846720ae0d4c25286b70eda1c1439787330dc21bb437c8663206a1834204867d09250ba615982e9137529c62a988f085d329c420c82b313221f1c0618117109a2be45b5859f20c621242658b4116ba3cfc2528701014e1adc52a906b05d12be61598af91ffa2d0257cc9910f8a1eec2ab811900ca04ec0828c4e94e30acc5d448f189a602c4866441987262c2c1c9899d0ee20e4c2dd811911e244442b6841916122bec676884d20c62be425286b714e21f2c44e8fd315620ef4385876d0e6e3f12676c0c314e3419c53844198832437458448f18aae04643b883932222444c47988f115e22c248868afb00ca167c8318ced10a20cac3dd813b222b04145d886f70d3a0c1c39a872d0dba03c2889c51922230e4c1598b068b671bd42d9510f89a62d1257cc4cb15f11e0e0548782a21b134c578488b8a5e222a881c96d0ef2261a548c0b1015e2a42880c5bb1f8d424e3278a2e8727424c1c981a90b760acc88087791f8e2e0a880c5bb1f8e2cba87dcb1b163e132c879d0bf21e52d1e5b88f65168d43d61e78380a1e304443f550ef96423d9458850e9a17e2132849c3930352424c1c981a90efe40ba866c429085542fe2658f88a16b059c86b49c3894e270a849d02f0ef22e125a4cb130ef22d225c3cb350ef22e1a848c4cb16c1422e1358d5ca1131c3c399508581e208a26f3c6630e6534e669c80d51bcd0e4e1c985bb05661de43bf8b831f8e2e1254cc3431531416e370908a8727) (ReplayFast.packedGroup 6 0x6f2562c6911589349e31f804d21d92b165628d511a9a09746aa4ced9c22385412e8e12910f187c21e8a610fa61f5c44388410dca179c32e4c99993209bc80a4c999c5609547244bff80e213d2558c63f168d146e56d851b15620834677825b19e52ea601f90508df71bec396451b8a362b6a56ec7cf10d52b6e56d8e1104da388a56dc25b04ae384a565c65d214201aa28dcacb0a362b6c717451b9596146c7108acf85f605d228dcab10a362b2c43c8e27041e38a4309843d0e3e05d417a81f71c3e2b7470b4acb8a3621e412d8adb1c86096c558820f02ea2b3c7268e4705ea0bec0fb861d087a38d45658e1915bb0c3431f90f721d6197228dc51b15b70c040ba4ad984161cb228dc1150a352b3e17d820f15962b3c38f8e2f04b63932567ce2904b6391a565ce2104b638e2562cac51c56096c7244ac584e6097c7114abf957238fc3908e5295731c7438d8e3c95632ac455c826704a2388a55ccd51049e3532558ce1d1a9e096c7184817902e197a54ac6010d65226e2b384df11364132532c56d2015279e2b687110696409a086c10d0fd5121604c86930909265e21484c90951259639f900491cf16e435490288bbb19bc5c341a78ad2069c2ee484b8b6a1672409c5b91eb51d9e26c84d1207d0fa61358d1c87370fa44098d1083072b745328ab9152a279c3bc8a651572060c676859b17520e6c56d418395a21d9c4b28c990a8214dc2988ba915b616f45328ab911ce23a40c180a701622b2c425877700e2175456c899709be1c3c08c8abf10aa3e5c5588d110f8a1eec49a832b1ca11d9e5d48adb14ca2ae40d78d2683072b4469681af035625944cb8183158a299455c83ab023206243e387ab10661f143dd87c30b8632642988ba915b616f43bb85d515b212fc7128abf09be2b2c234909d0ece2ffc8388acf1e722ac2712c065126a0f9c070418394ca2ae41d581190312326438285311e7604cc55f8acb0ab6060a696cd2d15a12a567128ad1034234b20cdc19b1529394637b875d0e6a2a0482f872c993332645688e2594ca2ae43bc8adc99332ea456d8c990dee2b645328ab90eee2b72696cd2d15b9326656e8a65157232646764d2d97522b6c5328ab91a4f3414676c77715b132662b49012985f102c3498e509753299455c877315b929965328ced15b529965328965035a313c5d48ad917ba0d4c64c4ba9975230bc5684ba994ca321c4b24a65989e279c7df899715ba2ea43e287bb14c92ea608c8d2c94cb3efc4cb8a6515a216c40d89021157e01942ec85491752313c4f38119027604147bb83d094cb2ea462783d119da2b6c7df899715ba313c4f3811914ca419c061884d12362b1409a8bdc950b0ad45424ba9989e279c7df899707a6349c56c8d0d15a2389409a8ba907ed38966938ad91a1a2b4456e8c4f13ce3efc4cb8119158a246c42680c31a5b419c5324d2795ba1dd467a8ad099db33b456e4cf583623272676c7710ede2b446868ad8994b06c443a4c9d869e0fda627c19715a22b743b88adb188316f48584c2f8eea2b72600c3b50d7a1cf43b64ba986960d6c55c4b878ada118a5b9c4b10d95129e2de84a696e3071c0e18320869b184c1a64b638bce07aa002c6410cf60a840024b49833606525a3c1e921d619620aac35302a915562aa877b16612bde3be89329033180417640a39032028a536c25f1cad298e2f78fc294c3187c57b49d794da275c1d78a6286d70dac14e831114c12c8e35e8a42832306446174b1d80ca300236acb1d211a1b547534b1d9cd239ec1298e5c95fb158c2da864482ab15c40878afd02aa1cca586c1051e8923de390871d1e41223e872875c815b133c20580ac8f5f063c47b44158052184421e850b082a205c32e4529852a1b0a1a3c4290aba14a43d787210f2624d20cbc5b1216103fe0b581970af6044c07f817b011e161a1a0c23b0049073e1e08353111e1c4417081cf068e1ccc37c81670c920d0257fc3c3033e0fda57ec3530352215c10d83fa86db1cec1c4836c95f31c446934aed8b622bb2577c5b10ad22bb60d085d8952b049454a4acd83b23d2a54ac10f06ae3d1a322c75f0e5a1cbc3228fd4948b16f45224a8586560fea540c6f90c461cb2538c2c10fe21f7488f468f8a02140c2c885930d1d29268178b26944b189c2114a2384961aba2f8c5f10d8d22e633b8e4106c60dac71148b5916a22e233bc36306ce389211bc677046d022e04581d0942f285c50c876f1435278e85d90c904e609746ab486b8c2a07420dec30d10d500160f480050379271e0918188926b156c7d7491b8b4213447c8491588ee141c20589f319e923c6089817c827304e4096410781f6041a22fc8db08be13d2475c42f08c1236e2b6856909e911c623884bc91732cbc5ba8779170522d645a8b330eea2c9a45ac7770f022de2448ca250ee2288a3d6c08f0491037e3d680de80a708a4110805303e921ae7c0886d21ee179c16e48598ef61dbc5bc4851993a1c74667484982be048c1d7818a905f06bc43a45778092009c06480688aa715dc2a9481f8d16091a346c4bf0a7d19e62e5816114a519a6341867f0705178625a84b9086a02ea2d9c087013d168e026829303d115ee0b081988aef15dc2bd826104c636da2bdc5771b3209b486a457784de09c41328d8e8aa7154c2bb8d5904e643522bbc2692115)) (q (ReplayFast.packedGroup 6 0x49449941b5836a13a2453c76f125d1e663b789128aff1dec3cc4125824a15be5e28928824b15fc0d885b1204215bc09288bf0e420d3c0c0891708060054010801b175a38ec05e80831b9633c4058843d114d22fe2bf806f0ade06c42d89021194222fc0c089170042006c72982ff175a02f46e780b1016a228245fc1b1069e2ae2455c91d0dc624da092c57f174615bc0c0857f122e180c01085fd003602f436281251f7a22ac05881a914763742455c8ab116504961b080230c0e0bb40d48351021e0492455c775115522f61a78c669163274c3b788d28f331dd44a1468d869e2eb22b7c57f0ade16c485888ca8af702cc460456f919615fc1a78d2b06c2008c30382ed0042006c5d680bf175a067c695857b178a2394497856f115519e62798fb48b3f0cb449a457f920201bc49987771275047e3bb877d128502062af851680fb15b41ad902680df19e4040891712761a34037807d11620d843cc88bd0aae15fc28c88cd123e167c08f479986c2100c86e88bb123a155c2cf811f11960d4c30380231a56067c17687988aff180c30387490afe2442458c68d114b1dc449d407d80fa2402037c07d12021a3448b80810cf224ec2d0846909961cf42e088bb0aae3e4408f884f11961dc449b873b00de056c2de819f02f51f966958c4e8cef390433b8e368adf031c48b8603004217f400d813f01661af436780bf03ea15ba346c68d125119e603e8901115e17b61a98bac8aff16ec33c456f9bd637c41868ddc8a7f1dc445844c7832a048e4e789e28103048c040810f03520d741b080230c0e0c2c176812582a60c0c10683fa8247020445f868d00fa245c010801b114a048c4628125147d048e47e84cb0806057c09183af0a7e1f9447d4081917e15c43468361122e180c01085fd0036060c2bf812f017a0924367808109e617b449484c7099625d2040c0810cde15ba2f6ccc717e2317415385ec917f01f45d18900908f1dc4483452182321482346c07d1a1a240203ec68d00fa01c445d407d80fa24a20cdc773125901f60cd807d0ef2233a03ec8470efe0e740af877900fa248429f812311da1e9c4a1407d922e12fc26384cb121601f445748478d1a1de445f419b8ef21a340cd88be8d1b1a343bc893a8d1b1a3457789288e77100c48e90dd126d1a3648b8a57119e1a343bf8917125234443e387ab0f8a1eec3e1815f0e7617042b48fff108e12fc52a846900de246252ac8af14aa243479d890a9233148c28c897e8d1b296468880c3109a057c1ce8119122e295c2018a77126e437448c892f151a24342de840321ba101c48e868d09292a362618e2a94ef245c52b894314b2006c0108569108e02f41ce891714ae0f4c1b088b301623f4c1e588ed06aa0cb46f74a59922e233c52bc7790e7a232c688815f0f861f143e387bb0f5624a43b985c1080615a47ff8847097e24dc45790dd14aa24744858f3b1972243252ac11901623892490c403124243744a14a4b80ca242a521c5cb02d6294a520c5c707b128fe05f8b48947b326467642f383460bca097c7110b9604bc5f7458d8b2616342a34a2d8d061e124e8c9870b9f28840588b6081bf037c2e749cb854a29da4abc95709262df24c9c39d1615255e5bf8b390ef62cb248ac1191cd9234e3bd892e8ff30fd41fd80e5068f063c646413f833e04fc54d8aa70ee204fc54d8aa511a62a8c46f88dd068d0f160b08a68868f0d4c728413f827e159c67e8aa5122a255a09fca87154e264c27c87f9078a170c0c1895d0e163434551876f154a06cc2d789950bb604740328331097e04fc54484db068e2a3a09fc065161a04fa4c9c875152d04fe2a6813f02591f263e48aa1153a1dbc54f4965869e0fea4abcd0d154524563b78aa691a71dd455347f9869e068c54647c98f921dc43fc47c995561dec55641bb8376190442f47998dee1e643964719843e41dc11443f98b720c8a179c16b0e860f0c0cc83f707020e0c17983f88ab315a47e944a98de22592232c355044d10762058f72832b1f240ca88d314b21ddc51e8abf147d065646987171c7a1f247218a5911a61ddc51e876f0ab206543e480710b62176c4c98875086e38fc4ab8a4b14ae290c0328c6709b631b4520840b122a107410d87211c9d06563e4807108ca06544c944658f9216c425f84c908ca176a0cac195095228f44ab8559990e1f22254ce2f11a5119646987c9036206bc2328a3c832b234c3e48445032a06840d889d0888b01942ac811920461c8479041958f9221d403284290b82234c2ac8717032a20c441284450e32272c5258e3d09f228f43c78d2b023a060a0cac42913961f242d885d90a66065405384a9145a127c5918a5893a328f43bb89d091a7295452c87c90ad210b451e877311a6295a79cc55b1f453c8605884c9085204648008934957f159c216441d9c76413c20e8627157d39b62ad8065204539760c780c09877134429f445988b213d23e4c7c920c928ae0d683fa91af1cfc5158c3a8f931f24469ce3f11a6235c72844a38b42128a1a6c02d06992ade0878ab69caf139c24c488f9d1a379414f8ea685e70bcc4474e4d9f663d141e842ff85fe05d2721c1b1147902b62d280ac827f342409f4e3f86aa0d3c51e8e3d94aa38be3bb8a589c5716842e74e278cfa3fd2708ca7f15361de45534d2d826e00a403541bd81f6) (ReplayFast.packedGroup 6 0x2ea0a5c71712ae1cec3ba853c824f1ebc03d84af028a049c0a58317044a0c7418f858c8297063c075807b0b0a0fbc29885330ba606dc1a4814f0c8e0f32093c07b031e03ac00783ef0f5e013c0d58151031e03ac3d783ef001e01ec02781ab0296049c10b858502ad06ae0db84df010504462a68fb8803f063c1f783cd02ce0f3c3d7807b095a12bc0758fbb028a003c2e481ab09fe16dc367859d0e860dd408881b70abe137c169901d062e1c4c2a3851702620c7405d8083003e2b3411247138e262cbc2b2cb8306331dcc5c04317862e0c642c641118b6e049c08885650b1a0c640ab44438e76110a0d5c1ab0bcb01ec0c783ef01d606dc2e987af09b60f3416983cf028a0b840ea833f057e17943df874718451efe1f780eb05a6063c3df41ab831e0fbc1e7814503563f4445a47bf850a1efc371c08f1ed1110e59b88f9166901ee1f780eb031e0e5c053844300f606dc2d88fff0baa159c37189f912de268c588811903121f143dd8f39020a42dc1e646e3831e0fbc22183cd079e124c3f4818f07de0f34075807b036e16c42ea85671736110c371876f12e22a0c4d28b130232419c3e287bb0fe63ce2371cb25134e25cc59c8b150dc604642d3806501521fce08290b68fd327f43b789fa80f7063c1f78443079a0f3c0d5807b13fa27d43b8849313f514f63b78b2a80f706ac22183ef014e0e5c0c782b501d61ebc0078145079a0f3c7e8807b05662cb43b78b2b09270b842f2407b966e27e44b781ab16520e4c58c853d09a21b8403d80e100be124c59089eb0aca3482249cb67020a3bdc249453d9f2e14f23dfc3ef01d60b4c0a28285068e08923a3c7130e65110e075818f07de1ebc1e683cf08861efc0db85b10baa14bc298853305c20c9c7b480911eb212d43a387e88c8f003c1ba86468f7f063c1f783cf079a0b840c783ef079a0f3c2f281ab028a3f4439dc9570ef21ddc3b98b7a82af003c0ab87bf1919191e19387bf1ed1189604780ba8bcb059c3a1851f21ca0e12221c3ef031e2e2a175c5bb093105ce58784cf12d9006600c801d017505161f7818f079a110c0b8817307de03ac10c82d30406063c3d785c9079e05140e2808f06f20dc411e80bb14a6015c19386250bc905160c783ef079e1fcc221817102e603ac107821905a6080c3d785c9050a188c3fa82eb036e0514423859d0e760dd43238541064d211e29b853517ce12d442384f50cde22d2423c5030a021a8407888b485d705c40b983ef05d6164c5c842eb87de083c16982850c4617242ce873b09b6191c17585e10866007c7a447f5831e0fbc0b885971721189610c86248fe70fbc075820f05a6190c3638a2f0fe9110e0c780eb07de08641e68443079d1efe00b801f00420cba39dc59d1efe1d0c1e64647894a0fbc16985c9096a136c0db814f028a151c32387131ebd189631282be8e271c441e746cf86f2273234dcdb91cfa09c479145e58e2617922ebc961015e25f22e5c39913ad15fe013869a868f023c1a342f380420bca29fc2790fe50d461a88ab685d7101c175428782620a1a271ca470045130e271802288eb025423a4035812a00d2243ca5d00451206842848688870f047c543f397d231c21ecc5a509010bce00f905285d7420c011428780ea2f920d3c899132d06963878649139101ee3d487ab0186214c03d41a38e8a0baa0cdc553050e06520ccc3df0f7d01ae09b806a830f0224051416b898625e2097c12f1d3e0a6c6ed412f852a0a4c701412b84d604ac14a82931a7904ae6b9829b1a6104966b68d9b055a34d208fce8f1de60ab46f440c5818a386c1478e16818b0a541448e2c80470314011811f025615fa08fc11f02560494011411f918206c42d890b2818b04ac01180c50256047c011412b825615bc011412b94822302092c8a712590316482806f8ede241a011c933025e3434095806f0046230c09788cf118a171c1ec87731199008e0628023120103164998d0d025d008e49d8933025e171c011806f0ee603141ec8936818b15a47e988f48047005401180210036302c09785c700de031446c88e307b21dcc47040c5922e02d41e9801b0bfa008409580c5122e180c36783cf024a24ea097c187125104ae0cd893315de061c47e819f030e01bc47783c302d604ac010801b017e0662095c187126601bc0cd812b11de23f41e181a305a20d6c1f9412b927615a40d285d700de245c30185fd0d8a24340978a3711be04ac479412f897e069a095c1a51a0a15a4097812b09d6069e0d38900825723a420183bb121604ac39b8739148624142d583c3123e102c793419b92662bbc03781871276172c47783d90335061e49d806f11e6110c0c387710ef224041798936830f234c4868917119624ec261818711bd110e46989330a7e110a2bdc3b10329110e2e684f10036008405e89170886180c2fe86c50af6132c70088cb0e7624ea29fc8470a7e2302423c8c10b960f64423489f8ada118229fc02100360f0c0cf80bf2155110e03788a31166110c2e583d90a7d110e4548917098622cc44f88a1030f02d435e83bf0886061a39dc4cb0ee21dac879873a8af702c42bd48d392662304203850111a62f54423835315fd234e46088d30726232a469cf4f118301bc47948bf92761de44804847908e1de43bf8942908f211c48241258d7a0eec6ff406f80de))) (q (q (ReplayFast.packedGroup 6 0x7840ca41c98eaa2e5a035c81d0f4a0292000c06b188e31445d982670002305c04fc1d5032901ae0008c1703aa027c5c98001182e07241808bfd005207dc105820f1862313462f804b0c7e079462c843d00d61e547c081eb061a0bdc62541e58096000460b830117fa00a427f880b086e0bdc03583171895072604f8001182e13fc29a852b18d207240fb820b041e30c46268c5f0c221c7c0f288791016118c2468c5118c62ecc139819483cb317c31f8b930096000460b8c59087a19744308f8103d60c3417a8c4a8393000460b81c9041631320e4c09f17262ff40148001182e13fc09b81f7041e30c462f804b0c7e184438f841518b2202c21b8aca823716542c0817c813f00041068c16802718fc2d1400187ae072413e8001189a085c0094067807e1092009c0670026311c00082191899019e0098c47172600ac0008c4d18be18541f087d71082027c21f8c5b083e18fc033409f98be2e4c01583e10fae210430a809f18b6046c298409f813e2e4c06b8bb282372e4c01583e10faa1e6c08d8be10aee2eca08dcc5f013e031c0f283d7039214d429584b1213e13cc230848d0509027e5c9802b07c21f543cd87a30026311c0f283d704960004626820718b6088c632811b086e2ecc1408477013e021c5f080ef14710a0621b831f09e9088e0008c4d172600ac0098c470c2a0f843ea879b0fae21041038c5b0c72107a103c43f023701a4025806783fe30c2009cb930056000462683e10f9a1f5c7c0884100ce316c0098c65095630c41038c5f0c2a10fc1ca40139726019c62d80db00560f843e787ef0fae21043ea88350f360f5c1258b8909ee004c62f843f0236197c3c082c880272e4c0338c5b01b600ac1f087d50f3613fc32182230652070c0098c31009601a421b843b144a3162111c2b509a9019e5c9802b07c21f3c3f782b500ce110c62f822317c2033c14084d318610a061eb824b05260b0a111c067044610dc0f284b109ae13ca111cb93056a019c221822318bd019e5c9802b07c21f543cd82b507ae07240338be117660a0406a8069009630c428b86c918be2e4c111c4af18c907965c9802b0392115462383e10faa1e6c24981e518be110c0338be10a2e088a298c39518c9145e1eb824b03922ecc14086c9215e3192221c3d70392110c14044d781da300a0f2cc4709ae00ac1f087d50f36000462682071862012c0f2806889af10dc6238001189a12bc632864309aa0d5465d44d587ae072413f44d38002081c62644af80560f843e68f81000231342558207186112ae14a91068927160429585d48237036c0158615087e019c32d865f09aa01a403684d70c7218f431d855d08d2046c3c78831095511565c98001189a08640ff8c5f186218fc01583e10fae210430a85810a56107c2ea444389fe10dc21e8c59091a3bea20fc5930a0613fc2c0865b0cb2235421b843d0e2e31a462c8631209e1c0c246876087c30f5c12581ca8297052c22143d798a206541368bb28653140c280862320a9079606a8bb2800300046238c5104c2072413e8194800331440008c310386140c28081e518ca193c1008b93065219f430686230c5618b462f8c6918b21c7c3a788868653072462883d709250c7e07a8c0283cb0004618820104062e4c62f802b0c2a18e443587d710822172033c049019e01a201cc2810329000600084ff03ca1f543cd80390c42187c30a8c5918d2317c22a8bb3172600c4025832900d2019c21b8137028e2ff201ccbb303ca1f4c4018c5107c231a401c830b07c61c7419b4039807200040f287cd1f021f4c62881c90a0a140c136831f18960bb41b087e7083d0f860e4800103ca1f347c0803918a209b418f83e11895107e1f1838c87c316542c082f902f90c7e186831f17fa165427f858102f6043c20f827d188e0f842df441f803e2f84026821b1fce317a18fc5950b02398201cc1e5063e316401c87d50f361e8c00081e306562e4c025832900d2300c5c9843b18b60ca401c81c909fe3144136821f01ea007c4bf8be1081616ca18fc7d710821f543cd87a30002072427f8bb300620c7c628826d095e2e4c025832900d210dc20f8477014912be27f845518be18fc25782db086e196a16dc59109fe160416d44af89fe113c20f848d09270a140ca432981920ca218fc001007e010c5c98bfd009604dc18f857f065303545f08c03003e311a16dcfb5083d000600087db0f9e07965d981e504da3142000cc55061e13fc16d886d0f9a00047f381eb18be177c0e880390056316422a8b92800313fc000804b03a221ac5c9862118be115462c42db98a231541878537065614e40f183290b2a164c281850507060bb46258363046a0b6c0038b6287af09bc12a8c62869314ac616431f805604dc53e81d0863b210c3614317837a1e52132c24f1b6d093612682651aea09746c7426584e6097c753424d9b323ac412d8eea83b30764131826b04a239920ecc1d91aca09346c241d984a609946ab41238602048a0d5c47f197d055e2f785f0824f11f4660407b89a62cea00fc18f07de0f3c09387af0b9201ec256801f0ba2063c1f783cd02ae01c42f2415789fe0f5a00fc18f07de0f34249801e828b13fc60a401f87de052c00f4127831e0fbc1e68127038205140c780eb00f63eec3d784af203a053c1f78f4903b20b4a0a7c01b0042) (ReplayFast.packedGroup 6 0x265e1fd81d9119e2cbc78e87211dfd264e0d788b48aab1554593497d80ae02f24b9c2fd0eb925c61598775144125be4c089830eea261a4b0cbc910b3216487e8b8492af26144c0877b1305254e297872a9287340468f8cfb05120b043f887ed0fba00167be8004920b24144c2492d80b224b41fd492f826e3722496c19f0175191e323828f051a37f2490cf0b068f0d1c724491f92ba134454d4919a23e37d248bc2950536376248ac6390c823a62440c3e71101244e5ff8082922316ec0ac490781163a6a482c773130d0c76320831d220d23f633a884291f704dc08348739faa3d4a0cccdf51bca37f46f981b910e6066247cc67d04ee125c0b7874302ae1ab247ac027019223d20d1c855034523d688f87a101391b6e36d887891df11347bd45618ac201ee268807a82d705ac4bb48438956210c29448ed9f020792474c087019a23a2051c0330146104a035c03304d611fc03584f68ac315844bb48e9887211ec30990e685af021c16b48e7861e3f9a258c4b11ea1239634587ac875b2c1456b83ad15410e7e1cf88e513262cca1cfc9f7073e2882472c3ab076e2baa46bcb7711ae2932300c69316a917ce2f986010d591d26345874891c72b1472448e19b46236673882571d7920c672488311c25235e3498b4e91ab17cc54a48d3937a1a4c4d548cf96621a4c58b48cd961e102c58b48c59cfa36e412b8ece87431c2408e83a09187392c1508e2287430e84189482b85ee18ea3eac2e1057d10ee6838ee708763b92360cd07019237920f4c1e910861b0222ad0c11b6905360a69068875311543ea439f87520e7c4ea47e98dc220aa0ddc1bb0fc51d9e2d087668a53190429444738c3e11ca1ebc6f907ad1f4e3e98a48805700ac0e944f788fe13da1a3c0e5068d0bce00b82f282ab06a40aa44818fd21202460c6f515f903fe7ee80fe8ff3023c3fc48b986aa39420c8c5c9032122ce1498a709153185469348a791ae1d72409c5c910251326264891491471df44c248a1952227740598a0a8dff101420386fe91333c0475e82a71bd907be09881ef064d221e3b98a1e90cb1dcc5b648538e220d0c398477f969e1dfc5a9484b896e008a423cf6d0d5908f619f8ed683e708f411d860d004a1c540f9483587ce3be2418c2711aa101b632f90a100d9207e00b81f48a8b16e42a2481d8b723e323fac6cb01821fce35e8dfe857f075415f8fc906051fbe26d8fea8b5b16b4142849b0932139440547e98386070410f416d826221bc0b68fac8fcf0cb44df47d3941e1dfc3b98b788d4f1a9c87f41ab8b5a06aa3dfcde51f2a3a9a20fc41f1bc907663df8e388073076401c47bf87ce38c23d7d0d304fd1e8e19681828f2b019426480e08f03302427847478b06165c3af473b91ce06520d3cc010d7a02cc0d347138c5218cc39846ff897a008a377c059218d0ba619e86f71f3e0cf438886f70e5a0ba41fa46d58b6206842ed444589921112364c6c90daa39e41398d628dab09bc1388db48d933714742826d1e391b0e23a86ce82ff05fc0bd46998d321b0c13082631b751b0e6ce8eee8d3339fc73782671ad119de025863f214519ae308871b0885191e767829b1bc118f66a08cdd026e363231dc743070918c67728d9304b63aaa313cd011d9e12ac744462199be36e42558d6e8c3f101420384b50045093612681948be317c430f8d8d04d236a230fc27304ce3b822f8cedf1b4609ac77f45ef903e1d822f2c3532035177e122809314d1172e6d78d9104c2357a088c5a5022116d624b85270ec111a62da873f0dde1d7a1dac469184a27641da8a1a8b83170465c4265956609946dd82511da10996133824f1b11094e1298c791772096c624425384a6314c1338bb484a709441278bc0849b093412985cb04a209922e5c2531d9a099c6c2425384d209ac1298d7a8b7f0a4c744457189fe212a234cc2513dd09667cc872e83b307642b8825904e229b212ccd5904b235d21ecc46907b115fe15a80db019e34e222ac79b0afd0dfe2fd895286b319dc45c845506ca387a0a9c4b5096e1adc053837f0ed901ce1ac807302a5168e2b481328ae307645fc416f848a00d4121816f0b390e661cc85cb0ae20eb41dc89ec8ae32abc4f2454d9d861c6c760453d8b7a4102298c6ff0a2f3f5439a450186b603c439644fd8ae20d5c7ed44f78c3200cc20944d3811e02fa16dc4b109dd05de106848d02ed03be2a380ef01d616545c641779016083c23140ef8a8e134c07585950b0203bc073817709fe2f8c16d44d784ae096c61044d381d603bc2a384d3181d13562f78a7889a7151c26980ef0b22160424a80e708ba03ac5c78c0d087611ec59d44d381d62e9a033c6a900cd112631384490a8e19c42b18422895f151c0c9c0570325124e27e90870a9615444db4455917238d2221c04d0c7e0a4c5a34425853e0a9c74e441f9d1a0ab4776427d84fa105675a819484ff09fc36a819487c3294401141ab89b63f8a093c127035633121ebc3550cd50e565998b310ede2cba18cc77706310ca61358cac863f332466a871f193d079614a81e4862f19d423f869885030714281850105010b263aa8cce8587164427f858110f2202c22684988523071428185010d0618bc30642818d063f2a111c32b0e422142103c2912215049e23d812683cf18e4308886483cb0c3432081e683c3)) (q (ReplayFast.packedGroup 6 0x3b8a224c7e716650c7663a8c790cde08540fe84ef1a0e3a3424f831d05560a841568ee31d4e37941e684ad0d9d02ae7758bb101550ffe480831192761de449440ab9dda0c4477486390c1e1f4c38b835b0cb228ac1fd83f510c2218c0d4819f072e20a441680ab03aa235a055c5d90c72183c33a8c7318ee11243b4877116a626f450f869709a2246c2d0855702320264773884d01be13d485f883f015610dc1ff444996aa26fc51086bf21d2246a188c7d306b619bc5158f7b09ea3b9477384790ac22d3a0f4c06b033607a4188444185fa1102188cee91dd60c44224875d05fa1d74319851f117a01c477481c11dbe1c844998b2f137621cc1968e310306068417b887688933d8c77784490e420bf476f444996a22e04349809e862322d44b08a450eba147c53484a708820fb417c81f9068a3b8c76d8e8d0622060a220cedf14560fec1fa8721130606a40cf839716a22dd458384d1137628742d087c11f2107a6220807100d63bac0cd8213117a3b7c6c781e916a226ac1998b16888301ac0cd8eeb1b1e07a41efcb51169e1dd45aa41e988fe11f477288ef1dcd05166f28133810e23d2052c64103d102863f7852f026501ae0cd814500d5000e0508003014905161a78144850716ec3b0828307950e960478259817a25f47c1414586aa05120c9c1af09d105164b9831680d701ac0cd8259134a0e9451583fb07ea06a40cf81b1049a051439685bb14b607042ec8441007a1fe40c9807506020cba0c9c5bb082e020c0a38c1f02fa13cc8254145934a176431485bb042a199433780cf082e023c72e81930176011416184230b9211b42f08145086a158c2cd84490e460f7a1d2c3fb14560e92220c441044d0e960d8819f134a0e9404f45d9930e26143b889808aab2dd40068a1c899b25c419889b4874b255c15c84cc84b301ac2dd819b0382296c1d28f3b04b215542b4872d0e6618cc7cc846f09c2126a2aacf3b07960c5a12ccf3b079616ec2e383170ad2176431483cb0b76296c12681c10cca09641ef83010b7605f481984e18a32202a1efc5bb14b6070439785371f3211bc24d859d101605c45fb42599e921a2c6158258879716ec3ae84a70ec2051c80f43a5833626943e942838b2e395a0bfc90512d901ae0cd828302fe01aa18cc3a5154905fe0e08211079628ac18c8233035e16c4011817e879708440fd803d049a070427088bd00e216c441c86c3106a29143ae84a70a3e29a43b0863305f206847ea855507be0f2c43bc715203a150c89146c3807a20e42d88071117a171c10881fb038215a4396873315da18cc29b85410e223e642aa847107be1b0c1e548398036008c30f84df122520d6270877f917a0c5a1efc7a107be29fa2aac08f009e406444d80bc89c308440fd824d06321fe43d089a503aa06542708981169e235c83f44e183aa06547c98aa50ee2180483f8b54899b276c54d82b315450c6610889a50632138426643198aaa26dc1f3877f21c62f4a035c283049a066c035831906b6089c1fa83fb14560d6c3968633038234340cf86e30dfe033c4c08f930a3e21cc2eac1f107a10c6603583190acb0d3c5154529804e01a218cc19b134a01ac45e8283049a066c4ab80cf011e41b40fc892c80d701ac18c8bb10a511386180872c863301ac18b8a45132629a2035c06b0506066c18c84e10a3221e2270c35514c90e56017872a863301ac141819b17623dec3e9856915da0d54270406b8336077403582830336070445a85671136008c18b875d094e21cc01788ea862f0e5418c85650efa2e12035c283033601ac24f8f7b116a26940ea8195062e13840d0899680d73dec7b384ef1e2e3c3c6d98f19001210f403544e1849a089c47e84418dc6033a18bc1f9062e25b445189828507066c10a828287d328ac0d68ace85070a0c0cd821314561104333866f0336084c0fe8283018e18a40e085d508a21384226802307d221cc1f385548883066c1098283145611023d0c9171d3a0a4c6fe44418506031c0cd81fd04263dec1f483e70c5207042208665120221cc294cff10fa5133625387d288830a0c063819b03fa084c7bd83e907ce195c58b8b0f0baa12fc2668105116a08cc4178b1b08822c7a266c175094e06bc2aa43e99a1e368c2f88f0117a63a4401384ab0f4202920c9c08f03250c5e41a8cdf1a3a347c1f48d1719f619d430c852910ee0c5a141c19b03fa084c141866f1ef620e41fa83fb117a13d4266849f1ece39746d98f191e1e033c23f8976899b3dec27a89cd12ee25d44c084cd1b663c6423f8f0e939b20d44d3ccdf01b2002241cc83911fa20d406d80d5093e13bc6d948fd92ee25b41f38bd29073337c68e8d0f1a2e0f9c23f8b16906b03546dc8db711fa35ba067c0cf19be032c674428383360a0c2ea88bd0f5b26944b042838336084c12689a7117a0fd427889610b7a1d842c985970e821eb43c0424d850609322eac9a5042626dc2d885d51736159c41c81d5032a17c441a83e70e3a2cba4dbc55507ce1dfc6d18eff08fa3bf24d3c19b134a066c10981d5032a17c41f483e712da233c2db406b81aa01aa1f4c3e919bd239629784bc819f033c06a8d368f5b172425686cf0f5916de06a8db6828b16dc27f85c9095a051436788e4934b1d7418084a6906b36ec1358f2487bf0f7c41a49a390aa3e64399852f0ca9) (ReplayFast.packedGroup 6 0xb443e9437b80ae01ac0ff820303ee0a14152872d0e2e08041bd8bb10596065453586c908960a1421290930d35112e01a85bb0e46126424d81470896279c03e86eb0ca2207c48844258c1e18e432c88630f9e131c6db8d5d0c36337a1bdc05700d607dc1428697054b22d416587c080af01ac1bd82d1084a0dec02b806b0596083c106820b032a2694396830121c205d41f7831908fa16ec179817d0b2a163c2cc815909320a945b9829e88fb11f4263c5d90132131a23ecdb71b46337c6a2813711a510963d6805686f71f4c4d2805780d6015c3f38bb10fde0dec2dd907b050a065403c89c5084a42cc138831907de1b721bdc7ef00d60b443f7828500ae01ac3f38bb10d120714165835b032a01e44c789c515fe00841388157063217647cc80af06f6280a1cac8db072a117a1bdc285038a0dec11287330ac6236c2b68ff708f90dee078866f06f613d443d847c80af1fbc83d8056898f2d3c5a9877116a9015e3f782850fce2ec40358195084a0c6434384c70b760b441ad805717b6023c27a8aff191a19bc11247ef8d2e1f9e45a907b050a1f064b0851f0b7a16d2152c2a506311ebe37b87d28f4730dc64a877f861a322a379c6f309c609fc46e89a28ed3138c13f88dd01e11d3648f8a8886d7340467d8d1506d6342a3a4c561130112de32684b68e4b249447f877912711c8e2dd817d05e616540ac46878d360aac263868717b6007c85945dd91161772380cd01053a3452375c53720110a8e68c8cdf019a33a20ebc1d71d2d0a7e151829e8dbb0aa434346d79a6e37646fc86951ba9183e30786151cf50a8e1518dd9053a3782151c2a905463a2214fcdf31d260a7c76246cd9e3e3b2c1538df880b7016c6b744419b7235ec1538d36854b110415246c59b7235bc1508d7a8a8709fc270c2a5003e150a23ec47d1e3213846db46c39a3641146fc46c19cfa37541578e728d2b18fc30a8659215a3caa138cdfb1a6e09c46ea46879ce63c2c342c2711b5d131e02d84c704e23c8c1568dfa884b109474d46758bae277a319cf990e6516fe30a8abb0055151e6808d1f054e33a22a1c8c31c310a962a182a51d3a0a7476745439d8a3c341508e92854b0aac1528e8889c311ec78944c79cfa0ab46ea44259ade09c472a405b9b720ab469b4057806a2f6c047842500ae016c25a80c1033e3cc2142c285098d134e78c8e7704e236ca23ecebb08fa11e46d8444187de238a212c4d3017612d40cf85431e6109fe13f8e9d1d120a9c6ec427f84fe10941508dfc84ff3b3c1568de083af3c6c1568df680d7075c13f806b033613842a38ee906ba0d6c515872d1b1e0934517864f0c96089c03e803d2032110427a8fed1bca3b9c4748ee48a8f01ac3218a2f0499138634b827e888316ec270841686bb06a41ae83fa814711fc051427f83ae01ac13f88b518ea31e44b08a450eba147c2de86870d961b1c3218ee9049a01e4380844084ff09fc1e5c51f12c105463608d8e829305440a4854684ff09fc34487ae86f71bac67b431d828a269a0ebc06b07961d7437b85bf0b7a1d843ae81d7063a0c04514431d8b7e075c45e838f063a25ba0ebc8b50b7e093431985bd0d9633347bd87610d0a1b1c32682330b2e147c52285b521f21b3453481d7096e005c0d08913079a0e7c067837b12ed19ae4998971125116fe2de87610d0a147c3d743cb80d616fc31983ca8893190c325900887970f2c224819a8c6706ac36545e18496090a2dfc06b07960934344819b038212bc22485691a1a3fc47ff8aed1f7605fc067803d04221cb439986330c963e64362801b1e7a244a257c643145d11be78b8e971e1e184c55844498fa60a3418c831d0bb10f2e3bf8960874b032c6da8dbb0cd635ba1bdcf071e1611fc6d7428d86a628aa144c28d1bc20a246ec429381960a4c6b7431d8572027a146c28d0b7d0a0e0cf8c82828b036c06a8db281570dec36e82ec80d702ac14183cb17620a0c0cd806b01560f2c686871700e211dc7758eed0cea0514774860f0c721964431882d0d2a1d3477783011c160d543a68eef1dd218e430787170cb2219c40185691dbe1ccc388818308921dcc19d414581560a0c0cd806b079615a45768ff11a1a01c405084771dd63bb463a8c79042608540fe831d1a0e3a343918d8f049a0e940a243cb9e760f2c3bf4283815601ac0cd828317621a5c1e9835b1dbe28ac1fd83f50352067c38b8eeb1dda176435f874d1dde11bc774860f0c72196443388030602382c19dc2f706760cdc76d8137061a341c0fd8e8c88df3bac3a68eef0bb219bc10a8d070e461c9412686c308de1bb42f0446f8b7631d463c81c10c0611bc2ce8093206605c46c78499008a0324279832f1bca10d425746c38dae0de43a446bf96ee003450f469797621f4a141c0ab00d6066c2dd88b512c20a0c3b0873f0e820d3c0f4c96f07a6070476f83fb0352067c2aa872112e23ba449489b5042a19b46838065167d02ae0cd806b015607a2345c9a10ee626f218ecedf1dde1cbc3a68711137a1e8c59840ab81560c7477645e1838219bc10a80f11a0e22bc52588ba863b15a45768fff1fe234342d887171dd619d418e8ee90c1e18e432c88611f021a2c10881f90696341c7468b9505561782345ceeb0cea16c46868ff11ffe15a4576831d00e23b7c3998711030611243b585e1879e))))) (q (q (q (ReplayFast.packedGroup 6 0x15c34181c50d5225847cc80ab091213cc25e852f13c102ae02b86a9017a1fe412583d308ca176418c87a103ae03346f24095854a0b1413f821d07f602f43fc801d04960f4c8688095018e03cc0dc8464812b09fc86880570c4602f434186ab058a0a9410e87f90dfe007412583d3038a116423280950cca19aa04ac96f07be145c1f4401d80ae02f413f82a5058a188c34181950d5a1abc1d8847b0b7208741fa8245058e007404a80930b3a1d5c0558304858b086c13f41b98a861e8416287f10fa21f742a581b91caa39f488f8dd48a973a5448c8f148a8739a41f48de51dca00c40dc908f0b65145e06c80cb1bed11966c78db91ade22cc69b42c78782090a152c27f00ae188c05e8683038a22d43e984650d520a9410e866f0cca145c27680e9058d145e33287d300ae188c36e42a584fe1f4c02b84650d52434405e82770496188c34184590c3e1a6c1528e771dce3c6c74b8f0f03720a5410e87cf11023bf2152c2a50fa613443644465916a015c31180bd0677199421d427f84fe0cec232835b043d11ee6108c7504c62efa232c3ff017a015c311833b04fe199410f87270fa6071428b443b8fa61a0c0e286af0dd20ffc79a433b84fe015c31180bd0d06071413b90e50d5a1bfc37480f084ff22d413f854a864b1d0c0b7427f92c222d402b8623017a1a0c0e2827721ca234437f85b904fe1224168838f0b6a050c3a18093102613cc3338fab187232c41568bec84ff0a8c168896e828b09fc1928ee7028a3462192c0d701b2341a13fcd8f028a337a0dbc683048a023c06740bd84fe075405e4129926e229449440c5864a01f404140bd84fe015c0db820d087604a4108872d018a11941e98717032a1ac418080bd091a0cea05ec05704fe06dc106846506ba031410883fb0d6210ec094872d06020fd40c780e51116013c7f582f301790cee17b854308f63a347748edf1dca382c31f86131fde0cea23dc25110523a247678ebd08f63ada2a1cd8f1b7235bc6d186971b3e11ee476886088cb031409485e5087709fc10a81b7818a04a40db843b06b6089a0dbc43b018a04a41ad8a2b036d0d761448318836f11ec094866f04fe06dc21d846509ea092c062835b07ea0fec1e985d9019e063c3d683d306ba1afc323800d167e01944da447b887606dc0ca86c50631119618e85d8887706dc2a18318836f031409485e5025203141ad827f041e28ac0db42c78dfe3f5442a8f990ebe1cbc2c188e4836f04a4337827f041e015c0db86a91ef613d486e831d130225fc4ba89770ac241720dbc1290cca19bc13f820f018a0d6c1e98057032a1ba436281b7100213d20dbc62f0382187c18e88c11e6a25d41638879087503163e9812904fe03140db8211203506de09480c50fde1192076c5bd036e05d2062c1290fde09fc371847b042a19bc31086f301da031470846f384fe04a423d866500ae1a7c31781c10dbb187c335c8550a2d188602b86a909ea0c7434d449f8dee29d223dc7ef032a1b1470843e99dca11ec773412984fe1c0445a83e904fe1c0424f86dd116a205c027821107f60fd40c78621042200f44b7866b03aa065445a83d312c2070402b85bd065e0c0439a867f20f2155409488f704a2153236ec49f042a09fa313d06d1169127e13f8701116a0fa4380827f00ae25bc4b0831d0c4e127c35481950d8a0e3a278c2511a01127e45a83d312de13c424f876901aa1bcc4a146278e02188636e838e858f1b1416387f10fba1884128862690531a5c1288ecf1d8e3b2c75e89150c26217234bcdb91b6236d448a90c10d2d1da66dc8d6f1af6337c33d8842863b0c746838d8f01ae3b9a362c6dd0d8a09443b4481f833e05d213fc27f04f9205e144838e8ed33a2414a8ece818b031436e405580aa12f22a5c34f043d09fe13f82d10fdd13861f7872284ff015c3f782cb04fe1da42a584e110030d6c54088df06321ba434e88dd0f830d6c28080f11345152e02b87ef0596065413f876906b62a0405382b518861ac43578603118213843a6895d15122a6c2a58a968de725bc04c83de84ff015c13f838f06b62a0437981950f821d34519476989c20e3a379c31904fe0e3c02b86e90d3a1da4379872c8ed309fc3b4838e8fdf150c70847e78d3a1a8c79a8f9912a6195226bc00109ae2efa2cbc7810f8216f42cb88008dd31ba445347c18d5e1a043c047bf86a62a023d6c9431a0d1de673c8db504ae3b2a392ce731d8a095c6d7454b8132152a391cadb1aa11c062a1838e8dd742644dd46e38512384236ece8d1d4e0a84776454b8b42152c06f46c9916a1c9415284cf0b7a2cfc33188551ff106de0be8161036d1a6e8818980898f1224263464794421dc450a461b8c8e1efa16fc2df078201e2307c18f0dc50abe30d8cf28547183c15141a5855e28c20a8cfd1034a07d2067c0cf02a11a5e3098658869b10f440b834c853b1a5c14e8d7b01ae3b2234bcf0901ae36ba343cf0b003e392230dcd5101923732307c60f1b6603246fb460f81ae034469b45bf8e02007c67942898512223a2c7c7210b7d029615580a48b0b3e6c73b4529809614a21bdc37b0ec1131e25e84f2896f33cc6a880d71c8911f601a86cb145e271425b444b8ac615b4405437b8b0a407a152cb55162e1de45a7406b9ade33ec06b8e9680af01ac02b81f7050a0a941bd8bb1084b) (q (ReplayFast.packedGroup 6 0x19e02b801d01d6080c0ff82d1059a053437f806b0d62019c31688891df61fac45a406b89aa1ac40e1868300d622d2033c0eb059a015c26a86b105a205340ca801d040207fc10181f7038622d437f806b11161a0423880f300ce28ca0a6c01d10b6015a07bc33b19bd03c66d88e751e223b9401890a481d703ac0a687d281d7015c00e84e301e203dc45a8e110c361a0c0cc80eb0486440426a419980ae007427180f101ee38440cc81b7033a0c520ccc057003a138c07880f71c22186c13c86a50d52092c34188b50386075c36081e90bf63dc403f8ba9034a06620f4c1c30cd5075e0e186830d4a0a2c07c81f1033a0f3a07bc057003a138c078828d071e28ac10280f707da06de0d28de51bfa0a646f941a5836e3bb40d28ee2836f0a6c14b8f0c81f33e6442a840481e3070c33e864f02ae0dfc30640eb8fa6070c37f88b50dd23cd40db827d0d0610ec42a80f10c5a2a040758747040a12f407c889f09d906de0e186ff0dd23cd431781fd03f607e43068fd501f21a0436d80f282df07f4806414d851a2582079ca6511162f3a076c6e910aa1402075c52f0a82436a073c01d03f228aa035c8550e59019e86f8b3f169e13045ad403b84fa16e4354819508f605ba00ec06706aa07a400e806b051a019a00ec06b00ce015c00e867d12aa1b1c32580e700760d6c0758226807701ac02b801d12aa039c5b9867d0d8e192c2fe80670fa61a6c0a2804f01d6084413e89c5011e00ea075c2210e66272401e856d2031039e02b801d12aa01ac03380e706b608841ae8057003a255403385e501cf007402b867d0d8e192c365895500d6019c3e9869b019e016c073835f042209f407586a91e7e075a075c06b0d36033c02b801d00ce255433e86c70c96016c073821102ae1c5c81584f5049610dc36b81b707d20a4c6b78d5d115236d2073c7d30e66039c35488da81cf1f4c540901b0c86085421d827c80d7019c02b801d0cfa03cc87289550d961b1c0ab864b00d60b3407380eb032a1ab426a881d01da082c39140ed8e66112c112406b803a015c33e86c70bfe17f41bf815700ce053400e80f30d9612cc5b9815700ae255487280670e2e1f4c16986a903d2085c1af834b170e0a24076869b00d60bc4444837d06d60a74025874d08dd0a2634d801f096d07a63e98057003a255480d806681e7019c02b801d0cfa1b1c0ab837f09c617fc079814d8596140437b86ac81e7007402b867d0d8e192c32686cb12aa019c3e980f3059a1aa434d901b042e0d7c151839501d903ce1d282d281730ffc078406780ae007445a80b901e625540a6834f00cd053602b88b5017203cc00e895516e60e3c1bf815712de051488b81d5116a08444b780570cfa065481582b903d103ce05c8961116a015c00e867d01e60c9414f821107ea0fec88286cb071e0a2413c90cf08fa00d412282430b72137479f81b90d9e053408d429f916a02e4192911682931d5c1a440f38172007402b89550c4d02e64b088b500ae007433e82cb05a206544aa86cb0d8e0e3c4b784d501e643945b980b9041a01ac25b85bf07de0a7205cc01d116a015c4b082cb032a2554365838f05a225bc33e86c70c9a13540798b7321ca11b42dc864b0bfe17f488283d3053e013c24a84d7007e1c8c1f78149218e1c94041849108a61d0c2c680b90aaa25c41da429f803a22d402b8955069e0892079c5b9220a3cfc079820d055e0fbc14f88f9186e2fac1548ca281e70b44165867d054a101c4c780f30371101e270829e880b3f5436f8f3286bb14fc1ae43a590fe135219dcd0104ae33e2192c05712aa0072033c3fb01ca089a02dc0670a2e016a0dbc1b71b1d0b1604c909a843b16ec657410d86023bda05ec405080e212a033c33b1a6d016e6f280cd1dcd0076033834f003a016c5158066803b015c05e810d04f21a0c3c28057017a043402d80670a7e007434181c50dfe0b1402b853f04f225bc067821107ea087419283c3092d0c9602b868304f218bc29f90cf0b7225bc067821107ea0b1c0c18245002e0fec01e83d3038a14c419785550bf60c0426681e9074a37b2086c06700b6007488b40958d060c9424b4067803a015c05e8683038a22d43e983ff012900ee02b8683038a1a947cc835f01da043401d80670ada42e4395842f10a90fa606581b68677363c0698db284ff00ec076405b80b6109402d82d1017a015c87286ff003a1a0c0e288b5012b0d5404a405b817a015c87286ff04ee1a0c0e2827f00b625842f98ff50a01016e13f80bd00ae439437f801d0d06071402d82c586b6025202dc057017a09dc13f8497032a43944b7838f00b602641ef85b91e5a16e413b84970e86050c0498011002e1a0c87286ff038a177c19783ef05f20e02152c22507e20aba13fc0bd00ae439437f8277003a1a0c0e288b50fa61a6c04a820b042e09fa04aca81012909fe37486ff00ae089415185970d4612343f38f351f321ca44758655086613ca10ec0570d0603ca0ebc1430373005c7d341b79d1a39a434a8ee881e706a42ef40ab8a7612b423a409593461cb200ec057017a1a0c0e28623003a09e429f80ab048a008404a86e90f81025605e8057003a085404a80ab042609e40db8a2b12dd02ae13c8623067622d204ac20f003b015c311827f054a0b1400e821d012a1aa44b0866f0cca28ac05e87f90dfe) (ReplayFast.packedGroup 6 0xa5c0aa85570bb2071c14e429783020a5c151c3d121890a5e0e381550aae0a5c2ec415592c2055483e429f853a04d41fb429d8632128c5a942978ee20c642518b54852719840f442579552095c0c442438cca42220ecc243128e0eec0ec428b92ce25441dc89628513342479c42818e1e15b46f3427fa12a260a13cc27907760ef44ec4279992e286a12bca6f12d202bc4f74243877a0762031c69f1e663e6403141a5834a2852118c0f9160108a608c84c51f1236043db851d028108260788b00840b201c1b741f38dd626d20f4c5510a2107664ad83bf1291075e5698ad70ede2b520e3c3931e9d053e0a784e283872a2c1dc8ac8836f09ac77341a5834a28820d3c7a70dee13f438681011f3e085481d41a58eea28720d1ca1f03331dc4510419191221dec50f418f838e3f3207bc0f70ef603dc3b88ae0830f071c2fb81c10c121c0c18240f781ee2b8a0bbc3550611037e26880de81d314b4074416f804e0b5a0a8c1c503e5053612f8186829305dc43c40f996161dd458340f78eea2b7a078c771161503b61168a9a81d71bb480240df8b42026406f40e5875e057c05780e506d903a629581590a4e3d72073c2170e6503967f08848817f0e741cd4091816202442148705200502f644b8c00805300a447d40b98a4a24d2049c06519ad01de03b89ba80d701ac50e40919e423e14264407d816201f43d4879480ff1ddc5a0407d8a261dac7c44077937a1dbc4df406d96be1dbc5b0406b94421dbc50f40678e0e069a029c5a700a5016e0af852080af195c370885280a716a45a6405181a6036466c403b81ae34d200ec01d00a20804029803b0fa5014e01d88b5003a01440ff8203203500ee02d83d300a6007401d805100ae07fc16589610d620654872820300b21c5c3968ff51c4e17e40fa830b08ee03dc3bc88c511c218e419b834d100a210432f8659087e1854519848d1ce9016e029803b00ae0144872801d040607fc165819500d6216c02d88e10ef223143908b830ed6019a02dc85b05960b440ff90e50406279c3888a811116016c27a86af14661a0425a8f6680d701441658195003a07fc029803b00ae43941018059208607d4329865109aa016c1c788e10ef21c845c181830776019e270872480b716e416881ff04060164399872d0a561d5c7ac8f69017e0c8c7f581910dde0fda029c01d03ee014600e803b00a2014c0fd820500b622d2029c051116a00ec00e805700a609f47ab8059017a0d3c38c405380a2258402888b500d6015c00e803b00ce07e40fe862f00a201640e183fb07ea3974863818f0b92003c05d814f01220e3c4b7831d00a612341f990cb09fe11a42b88f6d0c1a1d0c2ea405392de01b423b86a9032a014c15c8ee91dbe0694772406d92de0f7c162809e80d7014407388b480cf09e4516405381d6341a028c01d0076014c0fd820500b61f4c00e80530412015c028803b03f6081402d83ff150201640a881c304fa1a0c7cc87330ada09fa02dc7f904f9014602b801d00a6081454082090e5a07ec01d81c3018e0144074807f00ee03943418a2d0ff207641258901161e3e6472387330ac6412458f80f1081e103421c85851dcd014e1aa803b00d608c400e81f10452015c029806700b501ae02b801d0076014c03387d302de0072033c05907ea0fec3078e5d031e09f405d81fd01221cb444586fb06020bcc42d80ed0969014e01d8053046200740f882291456015c02dc1c304fa1f4c3418f5701720ffc0d14053803a07f43968a2b0f5d01460fd827c8077007403582010076258401d87d3003a01ac10482051116015c54080670076216c37f81c30632176430d86831f321aac02d807d098d00ee00e806b040201b445a806b003a08141fa814d012607ec036806700ae0e3c30d86830516016c182875700a21aa42bd803a80a308140fd82090f0213d42c8858b0636115c05e83c300a6338c0288ef681270524036c01d00d60824102901a80d701ac049896080d7053437f801d01f207fc101809300ce015c18c87d30bb20b2c358806d0d9a11dc151848d00d5050e0b3838281f3033c04980670bb102f61a29072812702f445a801d01f207fc10180bd00ce070c02b82cb029a1bfc0cc82a3055e1b0c2cb83ef08ee16e4244848d071e01ac3ff81430e863cb4049881306920e0427986d911d63cd2035c8990a8e01ac0d2c7210699066605e814980ce25ba07cc0bd00ce033c4b740bd817a019c07c82a30d3503e605e819900ce00740e1805701f20b4c0ff86a90d4a1a7c22f88db080618ca07cc149017b015c00e8067017a1792076c3f308bd02f61ad8a810386192410181fd0cde0fd413e868305020a2c0d280bd01f203b20d2c4f509e616e435485c9012906760b589808333007410482030293019c067869a81d713c466f406d83861a0c1018143006a024c0a4406b80d63c52033c0eb059a0654168801d040207fc10181f7018e070c02b814d0dfe3844033819900da139c2ee88b483331a0c1228035012622d40a4ca810e5a3e64356875902921cca036c4770a8e238446287790e420d34035848d091628cc25c8f61087e2cf4396806d0942051c497406b9bea0a9c763406781d60b440a68e110dfe0b340ca801d040207fc10181f700ae01ac2a388e10ef211043908067086e197c434879b0aee03ce6f082571ba9))) (q (q (ReplayFast.packedGroup 6 0x83c09d40e186922c0415a833b033e06b41f7902d142a26045b285c502be04645bc84f90aa21cf41db89910f8a1f2c44e834b03060ba45ba87070f1e1db421386b715360d14057846d094a054c59f84bf00ca03821a5c34916020cec0cf8a1507de2de41db83f10b72014c0ca8925057e2dd454d85b5066230121a4c5b906761d0c0b38bdd07de1cd41c082f9216d00860d48020868b260450a8a9b015e2de41df87f516b50cee19d8b7886831a9400a433b964e0cec3b98b768677249415f88b4865f41bc0ca432580a606c42ef43239a9e09a46aa431d863a362c1278d76863b099c12d8ea286230c44178c2f104ce093c66d4311863a099c12d8310863b18f41278d79026e34fa18dce05026e388218acc330bdd0c4675281371c0d0bc666e825b19fd0b5e77f871f1e390a3624b85270eb500167c0800483ab075419f830283a329ec0e840638d120a3200ac01500c5054600a8150859f0054353416d802a05b2166c0151f310b2e00a8500858b00542a242bf802a22e207fc01501fd073e00a81ce855f005443742a9802a19b2153c0151fa90a9600a885485470054197429f802a3d0a14ec0151e910a5e00a8f4a851b00543064025802a0092104c5f71f6d075e269828d04de09cc6b040f781ee075a078c20901e22c22149ce6704da361a104c20916050a36741826d1b8508861108830833b41f44da416b82d6067426284cb169d05ae5ad816b09a22d2a0e3c42d036223940e3428b9d5e360c1338eca83b307140e085730829053e08c908101c21f141f38fd8825300540e2907481731d0c293408384da398a040ceb500e70fbc09d406f802a1d7454085af0ad21912010c0151f62043c1a8816502c601ca00ac129004201bc00a894080df01bc2b74015a05a0052010c74b004222c4037c081002900860948932802b04a40108af7002900860108015802a24da010c0b90042020c00a86030bea01bc0a780530d5a121a0a7c1290f32243a037c12900dd0086094802100df01bc48140218bea005423b86030d56181c09487030042014c0ca8a5f1e4a091476c825b1b8d02e600a8129115624ca041c129002a020c45288b11281020e00a8129116224aa011c1610342409200dc5af199900560948015126624342b783e111e6100c0118f8f115e04a449984db1e7601c400d86d5121622ec4808b1d1195006e01186030bea014c0d88fa109b61abc5229024802b053c0118929123a16bc666890b081617d42fe81290ce224cc2a780230806005400d823300e222bc04188bb099e0194692871b0e423cdc41d883d104e1e4c05c841c829f04a45e289328253053c188890102520a341688128829f130c094c1290ad22bb40a74129925222fc0ec8d0d0251076624f85bd2162014c68683d30c06182c2fe85f517621abc0ec8929001a22ba141c3e5003909e65748ae508162b9a13bcf6d20f109261f0824884af19bc66942498786067c07f8f44845f08bc69782731bad08be137826d1a750886110826f04da3552110cd4b04e6385210fc25b1d5107ce04780351e9a167209dcadb217a1c8a029c053059e1592029c283069e014c09d86f7031e053c45c407b80f61d220dcc38f034a0ed41d980f8830302bc117413b84f204ec14181a4827704ec64181a900a616f40c0834f029e0b2c86281d50ae60f4425481f30d3e3ccc0f88221043e19b40dc824904f907ce09d8053183a1d820ecc8cb0a61071e2d78fe9204213ba09dc25700a612ec4ac8743069e3e5c28f8aff02ce0f840e386f10d3e07640d481b107ea07cc249896f071e06941cb89e9015e06243e287bb03aa120402f90110275095e02989590e860d3c12b855d1f2e147c57f816707c2071c378869f03b206c41fa896f071e06941cb80af02320acc0c48ad103aa12043e2833100be3f6212bc1c7035206c40f940a38c32028a0ecc27707de0e0a0e3c16714d2014a0ccc1d9051504c67d4810080f701ec149405384f2014a070ca932101014e02980e1026234ac0d18a18826303840298d2b142a014c0708d2b033103860708b77038e038412b85570262176418c829f16a61d9c584425781c23efc4e141c781c221645c040e1852e04640e38961003a1d3c0298d2b0a3204c461282570f86198407089e7169e2d940888b3e81c3014c69589610262071c14b85d90232309412b87c70f561f0c3308519063202bc00e874f0ea616ec14e8b65167e154428681e900ca40dc2048105097e105c17980e10d4209240ea82b504f90a764f38052852f0a5c0e3c29d02321dc44b085d90a3204c41518aa704120ecc0e342a3853a176414fc34f026a31f214ec7711f7e26fa149cb3f099e2d3a02dcb0116b6016c5a7413180a60d3c1e08b7100a6040c69583c102ce2be47e08f55029e04c4478834080a7014c13cc1b1190505563a7801c80a7060c0aa8b770506055450a896102aa0a745bc82790a320d3c1e982930bb20a8c02987390e16092c1b0801d0e9e0c641c684fb1246249c5b28b4f101a1f0c3e585510cc2227415f850d0eda0b5420886bb0d7211ac35a429392c2055414e8519069e17641498105216a435c0b181d517bd0a4e00e874f0ea60c6427d8b6505261f0a14ec155052f3efc4da4155850605540d141c78ee203c45b78b5502be30ea0aac181069e17640aa8557052e071c1e8829e838f) (ReplayFast.packedGroup 6 0xb8e125847c812b092c04a42c784960b1a16fc24b05bd0b4e1258910859f1f540ca415182a20652153c5ad03290a361678194847b08f40ca416d82da065213dc24b108d09de853819484eb092c26a4249849628b2123c24b11a1091612588a68483092c815423b8496149a119c24b17b500d6125803483d3092c7fa41cf849632f20e3c24b092d06ce1258c4280f3092c03c4197849627120c5c24b131d0626125884482ff092c3c2417984963dba0b1c27b0329056613a819482a7092c120413f84960b4a096c24b0d6103fe12586b281db092c12340e58496091205ec6a50329029e12586ac8127092c0ac407d8476065203bc6a90329010e39f8757068100565cd85ab0abe1fac37a90dd08d201dc7c3875d00861d042469051002a106a03bd0070dfa293a035c067001e01ac59989870b6201c47f881af09d2114441789bf062e2e0c5aa89f3168a2dbc199817b081638ec036c2ff144d01ae035896d02fe1ddc4c188ad057d01ae7f881af09d211444178233062e16c42ed84bf204a05d452281050d2201ac3bb8b5116822dac1ec8b5c80d72c5c5878b1b07b22c7a033c00f190e3434033827f00ce003c0d88d0d00a606540388abf1f4221d403b84bf032e01ac03684db0d6227cc03e8b4316da2d4c20580991aa501f603e876f16aa18045a282e316dd01f65a88b41185e2daa036c06d17062d045ae8f21150a01f2033c00f00a606c467e8bdd1fd212fc55f81b30b6234340ca80bd014e019c4d48b41168a2bc4383873d076e26443e387cb0f5622743b68a8701d2304c35e851b09b62cf2033c00f014e02f402981b117ba3fa465281b31a1a06540338b6f13622dac57d844513222d643e384db069e1eac5a68c6701320ad40494067801e029c05e81b117ba06cc686806713762e0c08c8b0713221f143dd80ec80cf02f40d880ff0186019c096815b14d1019e053806703623fa425f805301ca0652096c1b1023206141cb8c9c81ff029c05e81b11fd212fc67e854910421edc07f85a500ce04640328f39126a142444a4067814e06c47f481b3137e26ac26d8bdd135a2674033899481ff20dc0d88cfd0a92054c3708a7481db315c79c40a7817a06c47f48cfd0a9214ac55f8ca50366343464380530b8e261c4a2898312fe25d4383811909f203b41ea897712d6169439e815f076e029c41b8c570259029e2e280c3112615f40c5876d08ce029c35b81c681db13e408c87070b8a136c5ee897912d610a43c787c5132102f60d88c87017a0f144a540bd83623fa425f8abf194a16c40298195017a42c45018a1113fe039604c8a69148a1fa451340bd836233f42998abf1fd206cc68684db17ba02f44df89bb133a26a44c689ad01ca3cba05ec1b119fa2f747f484db0a9214cc55f8ca51a1a03b450e8b8316d62d045ae8b070fca3cbc2e184f90852047438580bd027d03b60d883c503622f747f484db157e28844ff8a0913e2019c4ed40e580ce04fa036c06d088a425a040c9bd00ca2d0a007c00f12c202040c1800f16ee0cec0298195124a00741c481cf1601020619d80e5142a067c0b080811302003c5bb8053032a05d45c68b4f0d62235c04c8db707122c041e180fe81cb003c5bb8a9b0676014c0ca808113020394580901716ca169c0b183b9015e03b44da811d03121f0c3308167057200743a8874f03d204140be85bb169e1ac404c8d3b1b32007c6e0416395360ee40408981015e03b44da811d03121f0c330800f16ee0cec029819501ca2c040bc8b650b4e154400e874f02a7315c28840ed9f7e0cea040c00f12c217b419d405b9b5e36442e58269219e3702007c00f00b602040a980ed0039054e02d85bd0676003c029815318c240a42da41538676014c2de805b1e5a0a32076c33b001e014c0ca85530d061abc7eb862b1cd61a6438d87bf16e9020686789a480b70cec029819502c62c04076833b00a6003c2de90b1142a09245228a270c5640ac0a98b7902c62c041db873d169e06548168b650b4a007402d90a91afa02644c0405b86762854029819501020cec7df89b50b32014c0ca892503b60c0414f8175035a0fbc4c0831100b6013c604424980022de42de833b001e42c450a816316020edc5a78053032a29a40d6898101322ed46be83ef04fa09dc126416382ce3e5c77b82f90c75054e1a7833a81c32a0437b82a70e69003e19d8fbf0b720cec858833b069e26d450a811902a62c040af80e10b720cec029819507ea28ac1cb8981030a1f1c08b8a9b0b6a08b415c80af0856377c35b800f0182129459f901900ca33fa0a9c9b501c216e419d8053032a1d0c7e3824902ce256420c8b75142a060c4c088c706622a6c15c80af18de378c1fc80c081c30cec7df8349160216e419d8053136a03840a9830b023a0ba48168f4505e617ac5b28a15062a056c0b18a270aa20ebc7f286f70de21f145ba82ed0f761ff4384833106b20504189801d07d60d9c18d42e986760d3c19d8053032a0d245808a9b045a16e42da8153136a0c1c174801c860f0c2c19d8053124a229c080820f057e2dd4198854c85d30cec02981950dee0c045ba83311cb609b46bc4153936a0cec0c18b7906922c043f28a1513221f0c40383b70e7a057c19e80e10b72014c0ca8a9b0b6a08b4710836f05aa054c5ba86f715320c1a0a9c33b00a6065411687211c52)) (q (ReplayFast.packedGroup 6 0xa3486b82fb060201cc041c731029501ce331814a80b314d4295845d042a116a014c0110d3a16ec858802900b206d468681b1064a319c2168fe907ee05d426d82f900e6080c61a83d080e7014c04180c100e603cc05a84550e422362039c0c100e61c8405a834d04b603e2039c27104b60d6a02cc05300b2071c13e4037814a00da02cc0290dee00442dd90b100a6071c00e81a504620e3c1d9822d00e600de72f826d04a900a600885bb21621a74029818f048a289c3af8b8d0e6e06c40d682cb034a25bc118838f09b2057c18283b3045a1f0c16a82048023014c0148011025a318405d40118052071402980370b7a0164072801700220a8c18080bb9f2e071a02cc02900a61a0c01b834f0b7a288c31583f51f2e0b1c098404784c211ea01bc34f00521a0c02982ed01fe18bc31583f5058e0402014c02904fa043c17e802900a6016417f827d021e0c0465b8157006e35d4870862f03b204b412085bd0db60df41c082af0622076c10a81fb05160a8c167837f0c26011c14a8ab080b3055c01b802904fa043c029830105ee05d40d681b1103e18bc133812d144609042de868102fa0d3c0b2816b0f02016405d416b9d5a01ec826816a80b313d43c0807500b20bc20abc02904fa043c1808175020f06c400e4037805209f40878053060205d40d88037049e007201bc157005209f40878053060232dc17b83d31b1e35046c580fb06ce04b43a586db07220d3c318880d05fe00dc3fb87890f6a077c16c81070662178c2f381d50cb20b7a0abc053005209f4087830102ea06c412d801c821f00a413e862f00a6094c087812d144616f40ab816f04b6094463a8f6d02e238c20b7c053025a00a4087827d0c5e288c2de825302de2edc7b681711a9d05be029802904fa043c3178157025a288c2de8253049e2efc7b681711aa1055e029812d0052043c13e862f144616f412980011eda05c46a6802904fa043c029812d0b7a18bc511825300023db40b88e1d04ce388a087c053196e1cd409640e1935e262c15989b28053014c014817501c20c0453a812c81f309b46e940e1805204ea052c72504b60952014c053025a00a40d8801d07de0fc40cf81a900a616f419d80e10ce619fc33e875f02ae083418082f703ee0c8405280f91b4a33846b88d471b4204dc186810f133503e6539836501f2267c6728d49026e0d62052cd7d1b0e336c6b58a73009602920abc6050676014c12a82bf037103e61b289ca81c30fbc01481b1003a0fc4029824701f2020c13882550e42014c0ab8a2305262a043b58b82805306c400e805304b609b41f783f1033e00a4070836f0b7a1d7c3a082470e5a03e40dc8e5e81f3014c3178a2281c3014c1f7833b025900a61f780530c5600a40b3833b0cd203fa014c05307de06c400e825b04da0fc40d6819f025a06cc13a802905ee397c07081b8805304b42de862b1446096c000826d0052306472f8e591eda0ed41b1817102de03e2014c20d060207dc1908029033229cc04c81c3140900a61af8e091d7e340c75c81bd0f6200a20c0c181043d0bc613e805304ce096c19a831d1d663a1c32082f0866b099c12d8ea485e3014c17883d3061a43dc3ef8803066a0cdc188871d060209921bfc37f1ad50e06318824f1afd0df61be8d8685bf360c16f8db486ff35b41278d6e86fb366c1278db886ef0c1c0c08d9084ab1c946be82551abd09865db826117550406182837102010a4e149825b04aa359a1b7c12d00a50ade15b896c8303099c1278d7c816706044ec80b3140d04ee09d805284e309c46d1436d9d0237041368f0a819b03342eb894e86d701ec7fd816a86bf3a4c12d8e8a86bb16c481290b302ca054a02ec5390a6a141402e434b947a014a079c0f30699020e3bc808304b60d2a1adce5b1af209b475e43599e02096c6d54351995a2f441368c28869b34cc69782551a6d0d2e12a8d6282af055c120423b806a1b3c11d40e980a606c42d8842d07ee05ec1bb80e886932bd456183af14010c6e341862f01fd0bfe6bc8d8d049e368a16fc24f1b2d0b3e3908d8284e335e412a8d5a847700d411d880f02a5020e0418d8281cb1a0c072422f845e09c20f6c5bd017302e43b040a98dc202a20ddc1bb03d900b601682fe80c7071403142c7858e014a164c2df00a5039607280528227063c07040d1867e0b3a05ac8a112f6253405a895e819b031c33a85d71419017602e802480a330fc6228755186d00ee2c9859106360b2465540098076002402880cd19cd00ee068803a8217044c0858024868b042c08981288683370c1348d9480a301442bf80088637332c664859c80a315fc02840638c86018a0eac301042a0bf431e417785c207520b7c6f702ed036e24e816e819b034c0668cdc81a3034418d403b9a72036c01d433d891e21f219dc74302850c6e2bf8d390192365218ac62f014d0bce31782f2862718642f443079dc636bc1288ec485ff184c21e8676855f26fc157810f134222dc3bb82bf13750abe087868a83571c4c37c8304834f3d5403e82ae821f069c4de88b7057e043a0d3c77100cd065603b81aa821f1bac033402180e2008445a9071021e14541ab81a68087010c0ca424b84960c520eac1d5032902e612580b885e7092c36842ed84962352104c24b041107ce12581f280a7014c0ca40e9849603a2174c24b14c5) (ReplayFast.packedGroup 6 0x11e45e5405d8a6e14e40b1811b03ee010410681c10b1214d4295805d00c60164077813e8003000408d403b8ebe2582000c03b02c60c042c9858100e6000433e875f062901ce2ca858102f500060e0803b041a01040fb805d00c6016400f85370076058c0fb820f0a6a14ac29c858903820834020805d00c60164077800104160bd419383010e620414012859109fe1604039812d1f6a12fc041813f012e03045398a6701420eb41a488511a2610f42b540978b0242c2041c5350a6e14e42958ca304b62f0a039c593060216043af40598b2a164402c406383ee083c0b185350a6e0a4403c865480bb0bd418085950b2616041c2875f0a7d00ee07c803a80b3025c02e403b807632442c08595195a0164000817d03ee30fc031820b193e0c340ac81bf09fe00944058cc107fa0c04052861d0da601cc1b087650ff6348c3ef885f010619cc0bf8bf480c7140c320863f19a233243148062810730fc02681ea80e71b4c1868079046633445fa8641055a01340dd86730bc101666568c910416327c27f8025101633042c88581093616542c9822b016a0d9c1c2805307c609e201dc1f7041a046c2c8858109fe0094405849b0b2a164c039815900020e14180876300762f1c5df8bbb01460d9c579403b8b2616540ac8385000214dc29c820b064e16442c084ff004a202c24d876300760164653814d1935016629b8539064e00cc23f80ff0f462b1a01dc5930b2a05641c284ff004a202c10580010b021d8c02c80f3017616042ca843d041e00ea039c20d023614dc29c820b064e16442c084ff004a202c24d85950b2601cc04180e506020c343b1810104e6329c5cb847f157a2b1c21e878d0075040627f802510162f1c0518ac708162b0207fc0891eea1e743d28f7d0f2208dc18983670eaa324a072cbbd04e63252041cc8b04e62eea039cc3704e62eba012c14b0049014629a853701c9009601284ff10f20144039820f01063de205ac10f195a097c5df407380e6048401284ff10f202d41618226816b16442c0844f093101ce04f80730e9614fc042405182360094029807309fe21e429a852b060201440a48f3b003a1d3c052cbd704e63352028c53700a60c043cf8025024201cc02284ff10f21654282858101fe02140288083044e01d40948f3f02f642c40d8801d0e9e088c05a8bfa80a303fc29b853902420bd4193830100e604046948051014a1d543bf8182824301cc27f802510f214d429581f703fa07ec231848d0262014c08d81210602028c5e841318b2a16040be84ff004a21e40fe85350a5607ec23184e500e61d2c29b8301026101ce0398301023501ce03982fb0235052e01284ff10f2165417d90d6820314d427f852b004a05240428667052103fe0808c6e80e701cc07cc2f50235020e29a852b09ce32a2039c09f01060ad4039812101f209a45df4073804a14dc04182b509fe21e429a85390a56123403980010522199c23181fb064e03fc0808183061a322c1338bba820332541338bbc81ff2ebc1338c3681f30ad4052c12117a1020e012859309fe14d429b85390b0214ac041879f014a05243c681f70ec6327c648831f064e040461f40a58106027c21b8c8918de31ac64286d300e6000414886370cce320438f86110cba220c372408389fe009443c85930b2214dc2c0852b0d221d8c0528c9518de03e4029808281f309cc5de40a58b261604348876309fe009443c85350a6e14e429580f90f3e03fc3c6820d03ee118c19384e5014a09cc00e40a597ae2eec5e680a5175d04061868ade81ff1a4408040f98d2203e407f41318f3e052a07fc0530b2616043b1802501fe0b0c64485370a561cc4640871f166903fe02985930b021d8c27f802510f2164429b852b010503e602985930b021a443b1802509fe21e42c885370a5603e4041c15905860a9c04140f987c631d2012c025013d03ce0e48b9e80b303cc6538059177d03ce29b8539064e03cc07c8755029a03fc5dd8131175d05366478c3d02630d9c1868ab481f3330c07f8bd681e72ef407f8c9a814b0c3438f8ade804b03cc012405b82422efc5e88269176d009629b852b02360bec180805b0a6a118403980010082009428281dd086207ec09480a5024203e4148412182420ca463a412184ce09cc642405b80e6000408d82f506020bec02080250382164c28185350a6e14e42c0852b042a1174867879f03fa04841548763026201cc00085950b0205ec0a6814b0046137c0ab805d047e0f3402d415780e600042ca85931cba43d402dc39918f6016c1338ca2829b16542c0817b03622582098c5950b0213ac0a581ad02f5043e12e825b17a1040663a8c8504e62eda07fc03308fe053427b40f984821952079c5350a56083c106846081cb195434740bb99861d5465340a3977e1d545eb40598112028a012c5950b0205f42c8858109360bd417d80590602070428185350a56009423082a90f1a1a0c042c0730001009602c830105f60bd40208477086e0704282821503f601d41068025010a01cc00083450a7e1d2c05280bb18fe32246378c6b1902187401986d30e3e104c40d86e48177099c6538cb317d6187406590e6814b2f5c5e38bbd176e2ebc5e68ba10c3a1c7c221407380e62efc1278bb680e7096c1288c7480b3016427281c10b2a164428185370b0214ac029849b00ee)))) (q (q (q (ReplayFast.packedGroup 6 0x26e41988b7a803f0044002801f1f2e059c415401f869e001c4b2802907a601440cf801f12dd00b60be82a30b3201d433c40298aca001e00283d305a2083c2f2800712de310400fc1a5001a003a003c005069e16e41fb800721620f42003c1750952076c0ee81c106020bd407a80ff0589001600f827d050a0014014800707e201b2002cf970e86059c002401f803e009e1aa8050803f007c0c988b4803f0cbc09f827c80170abc79d8b2f16362c3c222802313ed001e5c683f1005100160a1863b07820fbc17c8e4c8007016400e80051dd6000c6fd80cb1b6d000e00181a11c91000e00380031e46055c7dd4007800a00b4775400580d2001c68e821b000a3c72003c0031e46009c6fd8db701ae2dcc78c4005804e37ec0018f2316e6009c6fd804f000a3a6c31f80031e46036c6db8f191c92007c785820d1cf60a1401881d321f21f343eb83611f0221b442082171dfe0c3c473800b000e3c4c11a803f1dea0b9c094402781b636dc0028e9b009a032468e820d1b6e39ec14280310436085c78e8eff02d61f347c088e71fce3c2c185830d1dea0dc41e4400b8c2a10e432d400580063c8c1008d1d000a07dc0058dfb019236da005c64f09620a12002c201004e3472001c0050066002c0fb8002801700cc00281f70066002c0ab8eeb024e0a6c1478299056e37ec76681011e1500ce74d80331dd6000c14a812680073bac001802d9e3203646db40279e32035c6db400b813e0012001c0031a3a00cc77585b700d2002c0ab896c8017002c77f803307ce3baa009c60f0499002e0018d1d00663bac002821303f23c7474d802d052a12ac78987db0fc212743d9879b029a36dc23b82fb004e14a404e8e0f086e002c084880a800700cc126800500263a6c1088002802707ec0024003802636dc0198eeb007a1f6c24e80451bf6032c0438002808b00cc009803d1f021fb477582951dfe0d1c78583db058100f677586411dfe081c88f8f0b068e37ea009c00500663bac10a8f1d0c7208440fd8eff1d36004c6fd803d1e4a079c4308f81040e07947858ef506e208ca01ec005007a085478e82111dfe07ec74d80131bf6013c094815706020bdc0b486248027001400987db0fc621c442081e71e4a0c0470782f71dea0c3407d82dd0bc61c8422140339c920014019804902b100ce0028ecd0416083410781f71dfe347478e8e9b122a012c15091070fc21f8c3cd8841006601147898613087a197469682d71c1e0c047924045800a011431a81491a5a383c180814a80670014766820d1a3a07dc74d82a1220e1f6c3c3820f0416392433d84771b6e022411c8033003e04cc6fd40339d9a0a8488387df10063bfc0028f0b17e60c3c17b82f51e4a383c16b81370671000e002809b000600cc23b90e31e2500ae038801c800b066c724802b000a01260ab8107027d00ae320863902c500166db8e7b000a3c7410182191d360b9477f804902ca39ea002c0051a3a39ec01587cd1f0201240bd816f1d3505ee5ca82ab0d0d05be0ff858f1dfd036e0ab813e800b036c10d8f1d02ae04fc73d86150092085c77f81cd0f9a3e041008e9b000a1e2c4908ecc82c7058c78e416b839639ea0b2c78b0d0d049e0ab895c81b70074045c5cd00cd01660ab805880d300740d88e48809337ec0ab8db7033601240348d1d0192022c00e81271a1a291413f408b82ae04fc1018e9b223e036c3ed40698336086c024c0691e263c7473d86151b6e00c40458d1d0192012421e81d08117066c1008e7b1e3a18546db8031120d01a678e80691b6e39ec30a819b011607fc74d40699cf63c7430a8db70062066c77f81651a3a0324024816f1c1e05ec034843702d6051c792417b9cf636dc0188add0f2d05be0188137075221aa0b5cf1d0c72185416b8abb14c1022e018808a82cb39ec100890682c7080c74d41579c9206bc00e414d80be3c740f1863f005a2e541138f130fc63dec420843705fa052e32d86111e49052621b843d08423c4a098c30104fa1a0c0f48047860209f41d88759008e0252097c93912621ddc47f412b86e220642f0412783624092092c35104de09cc5d54121838a12d423984350251047e0c88a16810716bc041411b84860a92053c683014d044e1078ad8821f043c095841f04e60492087c12f023d040602982330782062207fc71503dd03e607c8e491c66099c6aa40f981f209cc19140f99c6209ac6a840f5853e2e32070c97f01c204d450840f3860e06041bb40ef8b0616ec3c040b59ed602d414140e780a642dc0be8161073d03961e780bf85f22e72021c75d00861d7a05dc3572076085418440b58b9a031c0354037806e1c92052ced31a0610f476a40398382071401c40a38a820962050ccb71739025e1b6809704e609bc6af40978d0a39ca041c51f049501ce086853c80df086c0734047808e11ec133826d1835018e1c380be80bb16c411d40598076009434d40418dee0d54037403b80760d4c02040518dee063c15f4041808200ec028866517621bdc089405180761794020c03b1a1a176201dc96f004b17340354001800214ac216820b0b2a164c29b858102fa0c04397803a800316542c0817d041a010410784ff004a202c000805d0b22160424d8b4d00c6070403980f500b20b6c09f815903c207dc0284059838207dc02c813f02b1018e0938bc717a2) (ReplayFast.packedGroup 6 0x51400184e5003200ac03d4003805201cc03f80cf028a01e4001824d011e020c02d82bd18f203e400e85d10125020e01480cf00f209340478083003901e603c8029019e092413e4079805201cc03f8079025901fe63a80d5177d01e6317802900f2288c33f827504a6033c00e86db0b5e3e1c7b681310dee023403f867119d640840c680c080ff0074129802900e6033c0a2802300e205d42e9807b0032301c051846080f701941574079805209240674073819e05146838b971732337c039826304a2000c67c8d010d06023c076807901560c6a03cc4890a7614fa03acccd003101ce683826b19bd00a60128004801b040c17080290019002e08280a880030004005406d80020c5a034c001025d019e00080e480c300041cf405d8002233202dc001119d0166000817280ab000447f4053800204fa027c001162d01360008b1a80970004598404980020f32023c00114fd011600089f6808700041e7403f80022cba01ec001163d00ee0008b3280730004575403580022e42019c3330741005e096838b002d006600c8b4480630e9c608402980520b841a1837901d600b60b681508053069c57c4019805200643b98005121201045a1402980fe006200fc0b120ce1af465a401980022c3a00bc6930005004e2d7856917b21bdc02184ee802304742cf400d82ce0a5a004c1191269001600088b5004e0012003c001078d00163e980018d1a0d3c0048001000e00141e540018362002400080e9069500260458007001a2f74004400d800e004402985bb02ce05f400487431f2e04c41f780be80132584002c0050012014c00682e9000e0824540829d014e00440b3814307de2e32004c0010336014c00b8035038a004c00e8005000e000457f81670b7629ac092817d093607cc16981cf045e08fc3a2800905963cfc0a3401780020a12004c0090bb1004e00280070002014c18c801313ce019c0c18aff0442068c1f783b9012d00160038001000a147a009c07b09ea075a002c05300221a7400285b9038a3cb408d852b0a5a0252007c0471ded003600383f50002014c006837106060c14098819a801b000413e4009819a02cc3b885ce8003003400083ef0116007c0078174800322f40008007003e006402981670b7600e2000c03b00a60034126805b069e0fec00f8019063200040fe84af021e397404785c905a50006029800d072e000400f800707820f0c1a783fb0be200b418c8017049a1cb411383010592004c00480ef216d005e12681db03ba0d3c0e08053042a07ec3fc810f03161a2400b8028805b255c00e824d04561f2408f80f7057202bc4e387c7022e0ac41868d8b04e63b72014c2cd018900660088029069e0fec0ed800d000e0f0c029801f049a0c644b085d9003207ec3fc810f05c628bc46d84488033093401a802d1cba004c00c8197044e28d4090402d80121e0427a8281145d00a6029824d00b600342e3805c801b00a467a8001003e0d3c1fa800d001f0c04007402999ea001a00fc007003e00442dc810d1e59007e03980068003001c17b80010eba3cb42dc80108003001c17382e105de0004019801d005a007c17b82f505aa0d8402983d302ce405c57f817d21c205d40d68391092616ec406880910f222140148031007a36a46d68da70c2e142c3738a1305662da201ec273007a3c0c5a6403d84e60264781897e806338341398d42805300c4014403380a60fd4095824c806306b402982b5143e26641598b57127e24f44c489c12072037c0198061026e213c3c1815d01f90006003800100220bbc17a82e105ce014c1fa812b06e60dd40428253067a124410e400185ea00c4003853f016e00fc000402d85ee0bbc00382e105ce00b405b803d008a14fc0b38000808b00743a78751007a001c17382e105de0bdc016801f1e0a3ca40fb8ea1061e03da01fc167000d00063178587000209ec029403d800e0b9c17082ef05ee00b417a803187de05d2016c05307ea04ac0aa8264803f014c17b82ef0e5a085400e82f51f3e02ec00382e105ce044c1fa812b06220672007c11312c100360ba83ef0141001e0298031002216ec003862f003e02dc000800d04f6058401e8a1f001a03c40068007006218bc00f82d1041a215c0298001016e00442dd827b02c20d3c016853f001e00f44e1813507ee0f445c28aa50eea08b45c08cef13ce020201ec053003a00341c480f0805b00344c28053003a0e244b5401f805a0036018800d003d00e618a853f0cfe1a0412980850b3900b68618031000e25941f681ad035200740e080110b76014c0ed82f3062a14fc4b0819d0cfe1a0412980850a3216740b8829f062200b40278054800f0034003827c801b014c0e38030800f00c402981c70062004400382d1027606a4006800e80630d3c01c82d1006100ce48d8099102900c67df8033001e00c41fb800d833e007402983d320fa03c42ec83190346155c1c48767001a2d4a018c0390066014c1f789610062088201ccfbf001e014c51583fb033e09340a98017046601e40bc803d0f0212fc0cd81dd03b609340bc80390b76126c1518409020a0c0408a856b08460384226844f0f3e1f64113870f03e900f601e82eb06d500f601e803f036e36ca01fc273068100f600e8ef104ce370a019c05300661d7409184a6806707b4029403182ea0c04089402995aa)) (q (ReplayFast.packedGroup 5 0xec2a885cd00d6031c00c8065001e013c02e805900b6041403683550022195c39686e10a1a002441b4011888e02b441186e110220c24242809e801f00640008045000a01c415780070aa213e403882af023217142e6806b00da3ffc2d18569097e024402640078002001c012803c800f0004003886516dd001e0128001805201e401582af0232004400380550b7a001400d87370b361d0c01c806102be2aa43e18001002a00f4007804f0b8201346668019126a0cac028400f8b7a003c03b837b1e76435c0a3875c8003001c002800f00260654000401380361d0c03080c700560abc003803915521cdc01f87c302be004c0028837104216f408c8011009e40b401e85c1009a333400c805900ca24d408887210801006e0158007055e004c00288370076046400d804720ce1f1c4198027004240b401e4027801e09da010c007007e16f4027801d009a1d7c66686e100ba3cda00dc6f71f0d004e01d82af0232002606180088023001c01587b7018600ec01082af023200268338046800f0014016800700122c2c3bb8559160d002600380050ab200ac0028071055e34443e287bb000e40b419f8035000a173403580c7005a01840158071055e16bc007804900122e0c55180af002206546668b5100ce006463683e308163c1a008c6cb01821fcc5ae4009805a012400285cd00d6031c030802b00e20abc3bb8333154e002405780191bde006c0604007805600b401380050b9a01ac063806100e20abc0078183000e0cb401b815f1a221f1481687bb0ffa004400c801b1e7603040098067006a2d5455389d116c22e0c2d280331be60da42904037800a2c2c3bb8041160d00d65b7877716d5009e0138068805b001403882af0e862e940b3800f0b5e40a405e803706560cb40c188f105c2040c254802d006900de0028071001e00a4157873b005600dc029907100cf1ddc08c800515462d4483387c50f8e1eec4198009003a006400d8b5c80a7003c0148071055e2a9c838803117061f142ae87bb027a04140bb4037800a1d0c7c3874300ce3bda015c8c914420afc01b401d898a309a007c053001e071c00e808504a6003c0398005004600aa007c01d001d01e6038800480a7007403980b90499007600e8004806f28743bb8044803b008c00e807900a606bc5ee804900c200da03cc053000a008c00e81af08a2064c5ee80191ef6083c106804900c2029403c8002803b001400e805280f3096c6df8dbd087a3382039c5af0009016e2ad82890a1d003e0078f9680570254030804901e5000e0018029018e014a012c51900d900760d7835c8007000c06380250039000e0148073003a) (ReplayFast.packedGroup 4 0x2e0c0088b6080170024003800500e2173403582af0002003c199832d0306004c5c28a2116aa2e0c2d38119002e15a4388800b00c22c2c5538049070e0aec771806f1a29004e004800500e20abc007832d03060ccc00385cd00d6000400a811900262d4c5c085a500362c240058aa5016a026401880af01ba1f1a00dc56916a616942a8850702be344439e85210f861f145af8661104a004400c840b099e044402b844680271dcc00440118ad21c441eb8256801705dc005823c801f00240028071055e001c2e6806b0b6200040078011002600560048001110d004e2a88119075605043db87b90186204484081850162034c06585750af21dcc5a98b5f0906102c03a4011801200142e6806b001e0aec553400f8012001403882af000e15442e6806b018e16c40008011170a28845aa85a7002e0464031814116161edc3dc80c30cc20344007818300323fcc66689d0802300240028071055e001c2a885cd00d616c4000806d0ee63ffc50f8b53097e04641d5814104521edc3de8b5f01861eac666801901c60264007c11902720414073817d02b60612004c00500123cec004803b008a001c00285cd00d60004036866f009e01c415781190a0e003c37c8cd3009a131400f8046801f0d544464009800e000402585a7000a01c415780450232))) (q (q (ReplayFast.packedGroup 3 0x301c5af84c5003e2a92001c0050b9a01ac03882af0016019400c856700be00240038507018e16c4000833f001e0044001809f02ee08f40178ceb01820a1c00681870216308c03e8284801b0b8419f87110cde06ac00640038716000a006c33f1e82059c04f88f1044a07c40064011800a17340358071055e002c03280190012001c2838001143e2e145a98aa50eee00c45c087c7002220cc00e8b5e801f00142e6806b00e20abc00580650032002400385070002003c50f8b8516a62c242d2877702be1cf45c0852100222d7a007c0090ee600142e6806b00e20abc005806500320024003850714422d54585877d0a46) (ReplayFast.packedGroup 2 0x4510806d0b463cec7ff89d116c2006425f80651e420f740a74003800201b4004800b00be0034001818314420e8c0028071055e0cb42e6806b00ca006406383550cde301c4e88043018237ba006c0090ee6001403882af0006060c08e85cd00d6002c032801900be00240008a1f170a2d4c3bb8b810cde)) (q (ReplayFast.packedGroup 1 0x1403882af000e154400083ab00e20abc2e6806b00da1dcc2d18f3b1ffe2d7c04084bf0162053a005c0030012001403882af000e15442e6806b018e) (ReplayFast.packedGroup 0 0x80230009000600080090016221c00580030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25671 : (runProg 6 (evenMask 217) (s25671,get4 s25671 0) p25671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h84 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1021 84),(R Z5284 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6240 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z7160,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3842,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1144 u70 70),(R Z5548 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1964,Z6474,Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z7464,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4576 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1353 90),(R (R Z5743 u56 56) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2991 90),(R Z7738 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z724,(R (R Z4894 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1515 u94 94),(R (R Z5869 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),(R Z6965 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1037 84),(R (R (R Z5309 u56 56) u120 120) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1780,(R Z6314 u94 94),Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z7322 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z271 u14 14),(R Z3996 u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1161,(R (R Z5580 u87 87) u127 127),Z1161,Z1161⟩,⟨Z2006,Z6560,Z2006,Z2006⟩,⟨Z2770,Z7562,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z530 43),(R Z4692 u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1407,Z5776,Z1407,Z1407⟩,⟨(R u43 Z2216 43),Z6857,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3070 64),(R Z7789 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z5017 u56 56) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1577,(R Z6030 u70 70),Z1577,Z1577⟩,⟨(R u45 Z2331 45),(R Z6984 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),(R (R Z5484 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1858,Z6388,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4200 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5678,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,⟨(R Z2809 u56 56),Z7592,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4724,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1442 90),(R (R Z5811 u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2238 107),(R Z6905 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5054,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1599,(R (R Z6068 u70 70) u94 94),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7012 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨Z152,Z3793,Z152,Z152⟩,⟨Z1106,(R Z5521 u87 87),Z1106,Z1106⟩,⟨Z1887,Z6432,Z1887,Z1887⟩,⟨(R (R Z2654 u20 20) u56 56),Z7417,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4416 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1281 90),(R Z5706 u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2082,(R Z6723 u70 70),Z2082,Z2082⟩,⟨Z2946,Z7648,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4824 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R (R (R Z5849 u56 56) u120 120) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6940 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u90 Z927 90),(R (R Z5234 u87 87) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1636,Z6118,Z1636,Z1636⟩,⟨(R u49 Z2491 49),(R Z7098 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3598,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1025 84),(R (R Z5294 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1731,(R (R Z6260 u16 16) u94 94),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z7219,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1149,(R (R (R Z5562 u56 56) u87 87) u120 120),Z1149,Z1149⟩,⟨Z1972,Z6486,Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z7492 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4606 u56 56) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5748 u56 56) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2173,Z6823,Z2173,Z2173⟩,⟨(R u43 Z3009 43),(R Z7770 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4901,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1528,Z5903,Z1528,Z1528⟩,⟨(R u109 Z2318 109),(R Z6969 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1041 84),(R Z5420 u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u43 Z1789 43),Z6334,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7327 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z4020,Z302,Z302⟩,⟨Z1165,(R Z5584 u87 87),Z1165,Z1165⟩,⟨Z2021,(R Z6580 u94 94),Z2021,Z2021⟩,⟨Z2780,Z7570,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4696 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,Z5780,Z1411,Z1411⟩,⟨(R u43 Z2225 43),Z6870,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3094,Z7813,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z5025 u56 56) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1581,(R (R Z6040 u16 16) u70 70),Z1581,Z1581⟩,⟨(R u45 Z2337 45),(R Z6997 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1094 u87 87),Z5494,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1866,Z6404,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,(R (R Z4238 u56 56) u120 120),Z354,Z354⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5686 u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2056,Z6674,Z2056,Z2056⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7599 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z596,Z4772,Z596,Z596⟩,⟨(R u84 Z1447 84),(R Z5816 u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2242,(R Z6914 u70 70),Z2242,Z2242⟩,(R Z3153 u127 127)⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6076 u70 70),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7044 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3799,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1110,(R Z5530 u87 87),Z1110,Z1110⟩,⟨(R u45 Z1892 45),Z6442,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R Z7425 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z386,(R (R Z4500 u56 56) u120 120),Z386,Z386⟩,⟨(R u90 Z1287 90),Z5711,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2090,(R Z6739 u94 94),Z2090,Z2090⟩,⟨Z2973,(R Z7655 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z657 109),Z4854,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1473,Z5855,Z1473,Z1473⟩,⟨(R u107 Z2274 107),(R Z6944 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z959 u20 20),Z5255,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1646 u16 16),Z6132,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2499 49),Z7114,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),(R (R Z5299 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1748,(R Z6276 u16 16),Z1748,Z1748⟩,⟨(R u49 Z2524 49),(R Z7294 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1153,(R Z5569 u87 87),Z1153,Z1153⟩,⟨Z1986,Z6518,Z1986,Z1986⟩,⟨Z2734,(R Z7522 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z498 78),Z4644,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1371,Z5758,Z1371,Z1371⟩,⟨Z2178,Z6842,Z2178,Z2178⟩,⟨(R u107 Z3035 107),(R Z7777 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z764,Z4961,Z764,Z764⟩,⟨(R (R Z1542 u14 14) u26 26),Z5972,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R Z6974 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,(R Z5429 u87 87),Z1063,Z1063⟩,⟨(R u107 Z1819 107),Z6350,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z4044,Z309,Z309⟩,⟨Z1169,(R (R Z5659 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2032,(R Z6592 u94 94),Z2032,Z2032⟩,⟨(R Z2784 u120 120),Z7574,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4710 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1423,(R (R Z5784 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2229 107),(R Z6887 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3102⟩,⟨⟨(R u78 Z819 78),(R (R Z5043 u56 56) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1585,(R Z6048 u70 70),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7002 u70 70) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,Z5501,Z1098,Z1098⟩,⟨Z1877,(R Z6414 u94 94),Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z7379 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z4332,Z360,Z360⟩,⟨(R u84 Z1244 84),(R (R Z5698 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2064,Z6690,Z2064,Z2064⟩,⟨Z2893,(R Z7603 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z609,(R Z4783 u127 127),Z609,Z609⟩,⟨(R u90 Z1451 90),(R (R Z5832 u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2246 43),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3173 64)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5221 u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6086 u70 70),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨Z2476,(R Z7065 u16 16),Z2476,Z2476⟩,Z3491⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3816,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1114,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z6456,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u120 120),(R Z7444 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z396,(R (R Z4538 u56 56) u120 120),Z396,Z396⟩,⟨(R u90 Z1336 90),(R (R Z5721 u56 56) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2099 u120 120),(R Z6769 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2979 90),Z7674,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z698 78),Z4866,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1503,(R Z5861 u127 127),Z1503,Z1503⟩,⟨(R u107 Z2278 107),(R Z6951 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u84 Z971 84),(R (R Z5264 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1668,Z6148,Z1668,Z1668⟩,⟨(R u113 Z2507 113),Z7134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1033 84),Z5305,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1768,Z6300,Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R (R Z7311 u16 16) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨Z1157,(R Z5574 u87 87),Z1157,Z1157⟩,⟨(R Z1993 u70 70),Z6540,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2757 u56 56),(R Z7534 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,Z5765,Z1393,Z1393⟩,⟨Z2204,(R Z6850 u94 94),Z2204,Z2204⟩,⟨(R u64 Z3057 64),(R Z7783 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z774,Z5000,Z774,Z774⟩,⟨Z1573,(R Z5996 u94 94),Z1573,Z1573⟩,⟨(R u109 Z2326 109),(R Z6978 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1068,(R (R Z5460 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1849,(R Z6368 u94 94),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,(R (R Z4107 u56 56) u120 120),Z341,Z341⟩,⟨Z1204,(R (R Z5668 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2046,Z6616,Z2046,Z2046⟩,⟨Z2802,Z7580,Z2802,Z2802⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4718 u56 56) u120 120) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5788 u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2234 107),(R Z6895 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5049,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,(R Z6056 u70 70),Z1589,Z1589⟩,⟨(R u109 Z2363 109),(R (R Z7006 u70 70) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R (R Z5505 u56 56) u120 120) u127 127),Z1102,Z1102⟩,⟨Z1882,Z6422,Z1882,Z1882⟩,⟨(R (R Z2650 u20 20) u56 56),Z7412,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z369,(R Z4380 u87 87),Z369,Z369⟩,⟨(R Z1275 u26 26),(R (R Z5702 u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2076,(R Z6713 u70 70),Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z7628,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z617,(R Z4812 u127 127),Z617,Z617⟩,⟨(R u84 Z1456 84),(R (R Z5839 u56 56) u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2250 43),(R Z6934 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3201⟩,⟨⟨(R u84 Z922 84),(R Z5230 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1629 64),(R Z6096 u70 70),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2484 u128 128),(R Z7086 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1128,(R Z5542 u87 87),Z1128,Z1128⟩,⟨Z1955,(R Z6460 u94 94),Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R Z7456 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z402 u70 70),Z4564,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1343 90),(R (R Z5734 u56 56) u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2987 90),(R Z7733 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4885 u56 56) u120 120),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1507,(R (R (R Z5865 u56 56) u120 120) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z6961 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u84 Z1017 84),Z5274,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6160,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R Z7140 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1022 84),(R (R Z5288 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z7167,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3843,Z189,Z189⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5549 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1965,Z6476,Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z7475,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z4580,Z455,Z455⟩,⟨(R (R u90 Z1354 90) u94 94),Z5745,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6810,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2993,Z7750,Z2993,Z2993⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4898 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),(R Z6966 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1038 84),Z5310,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1781,(R Z6316 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4008,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1162,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1162,Z1162⟩,⟨Z2017,(R Z6570 u94 94),Z2017,Z2017⟩,⟨Z2777,Z7567,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4693 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,Z5777,Z1408,Z1408⟩,⟨(R u43 Z2218 43),Z6863,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3080,(R Z7791 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z811,Z5018,Z811,Z811⟩,⟨Z1578,(R Z6032 u70 70),Z1578,Z1578⟩,⟨(R u45 Z2332 45),(R (R Z6992 u70 70) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),(R (R Z5490 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1859,Z6392,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4212,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5679 u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2051,Z6646,Z2051,Z2051⟩,⟨(R Z2810 u56 56),Z7595,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4732 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1443 90),(R (R Z5812 u56 56) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2239 107),(R Z6907 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5056 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1601,(R Z6070 u70 70),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7023 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩⟩,⟨⟨⟨Z154,Z3794,Z154,Z154⟩,⟨Z1107,(R Z5522 u87 87),Z1107,Z1107⟩,⟨Z1888,Z6434,Z1888,Z1888⟩,⟨Z2662,Z7418,Z2662,Z2662⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4420 u87 87) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1283 90),(R Z5707 u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2084,(R Z6725 u70 70),Z2084,Z2084⟩,⟨Z2958,(R Z7652 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4825 u87 87) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R Z5851 u127 127),Z1467,Z1467⟩,⟨(R u107 Z2271 107),(R Z6941 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨(R u64 Z1638 64),Z6120,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2492 49),Z7108,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3599,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1026 84),Z5295,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1742,(R Z6264 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R Z7229 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1150,(R (R Z5565 u87 87) u127 127),Z1150,Z1150⟩,⟨Z1975,(R Z6498 u94 94),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7493,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4608 u56 56) u120 120),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1360,(R (R (R Z5749 u56 56) u120 120) u127 127),Z1360,Z1360⟩,⟨Z2175,(R Z6830 u94 94),Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R Z7772 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z750,Z4931,Z750,Z750⟩,⟨Z1534,(R Z5956 u70 70),Z1534,Z1534⟩,⟨(R u109 Z2319 109),(R Z6971 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5421 u87 87),Z1042,Z1042⟩,⟨Z1807,Z6336,Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z7328 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,⟨Z1166,(R (R Z5585 u87 87) u127 127),Z1166,Z1166⟩,⟨Z2022,(R Z6582 u94 94),Z2022,Z2022⟩,⟨(R Z2781 u120 120),Z7571,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4700,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,Z5781,Z1413,Z1413⟩,⟨(R u107 Z2226 107),Z6871,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u78 Z816 78),(R (R Z5032 u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1582,(R Z6042 u70 70),Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R Z6998 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5495 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1874,Z6406,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,(R (R Z4240 u56 56) u120 120),Z356,Z356⟩,⟨(R u84 Z1238 84),(R (R Z5689 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2058,Z6676,Z2058,Z2058⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7600 u94 94),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z602,(R (R Z4780 u56 56) u120 120),Z602,Z602⟩,⟨(R u84 Z1448 84),(R (R Z5819 u56 56) u120 120),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2243 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3158⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5218 u56 56) u120 120),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1621 u127 127),(R Z6078 u70 70),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3800,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1111,(R (R Z5531 u87 87) u127 127),Z1111,Z1111⟩,⟨Z1913,Z6450,Z1913,Z1913⟩,⟨(R u84 Z2669 84),Z7429,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z387,(R Z4510 u127 127),Z387,Z387⟩,⟨Z1293,(R (R Z5713 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2093,Z6742,Z2093,Z2093⟩,⟨Z2975,(R Z7656 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4855 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R (R Z5857 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R Z6946 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z960 u20 20),(R Z5257 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1656,(R Z6134 u94 94),Z1656,Z1656⟩,⟨(R u49 Z2502 49),Z7125,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1030 84),Z5301,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1754,(R Z6280 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,(R Z5570 u87 87),Z1154,Z1154⟩,⟨Z1990,Z6526,Z1990,Z1990⟩,⟨Z2754,(R Z7531 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4648 u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1383,Z5759,Z1383,Z1383⟩,⟨Z2201,Z6846,Z2201,Z2201⟩,⟨(R u107 Z3041 107),(R Z7778 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z767,(R (R Z4962 u56 56) u120 120),Z767,Z767⟩,⟨(R (R Z1544 u14 14) u26 26),Z5978,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),(R Z6975 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R (R Z5430 u87 87) u127 127),Z1064,Z1064⟩,⟨(R u107 Z1827 107),Z6352,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7339 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z310,(R Z4048 u127 127),Z310,Z310⟩,⟨Z1172,Z5660,Z1172,Z1172⟩,⟨Z2041,(R Z6594 u94 94),Z2041,Z2041⟩,⟨Z2785,Z7575,Z2785,Z2785⟩⟩,⟨⟨Z559,(R (R Z4712 u56 56) u120 120),Z559,Z559⟩,⟨Z1432,(R (R (R Z5785 u56 56) u120 120) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2230 107),(R Z6888 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z822,Z5044,Z822,Z822⟩,⟨Z1586,(R Z6050 u70 70),Z1586,Z1586⟩,⟨(R u109 Z2360 109),(R (R Z7003 u70 70) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R Z5502 u127 127),Z1099,Z1099⟩,⟨Z1878,(R Z6416 u94 94),Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z7390 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,(R (R Z4354 u56 56) u120 120),Z363,Z363⟩,⟨(R (R Z1251 u87 87) u120 120),Z5699,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2067,Z6692,Z2067,Z2067⟩,⟨(R u49 Z2902 49),Z7605,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z612,(R Z4799 u87 87),Z612,Z612⟩,⟨(R u90 Z1452 90),(R (R Z5833 u56 56) u120 120),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2247 43),(R (R Z6925 u16 16) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z908 u26 26),(R Z5223 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1625,(R Z6088 u70 70),Z1625,Z1625⟩,⟨Z2479,Z7069,Z2479,Z2479⟩,Z3493⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3817,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1115,(R Z5539 u87 87),Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R Z6457 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z7453 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z397,(R (R Z4540 u56 56) u120 120),Z397,Z397⟩,⟨(R u90 Z1337 90),Z5723,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2100 u120 120),(R (R Z6770 u16 16) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2983,Z7682,Z2983,Z2983⟩⟩,⟨⟨(R u78 Z710 78),(R Z4867 u127 127),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1504,(R Z5862 u127 127),Z1504,Z1504⟩,⟨(R u45 Z2299 45),(R Z6956 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3268 64)⟩,⟨⟨Z982,(R Z5267 u127 127),Z982,Z982⟩,⟨(R Z1672 u94 94),Z6152,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2508 113),(R Z7137 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1034 84),(R Z5306 u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1771,Z6302,Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R Z7317 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1158,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1158,Z1158⟩,⟨(R Z1994 u70 70),Z6542,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2759,(R Z7535 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4678 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1397,(R (R Z5770 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2206,(R Z6851 u94 94),Z2206,Z2206⟩,⟨(R u64 Z3063 64),(R Z7784 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z804 78),(R Z5001 u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1574,Z6006,Z1574,Z1574⟩,⟨(R u109 Z2327 109),(R Z6979 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5463 u127 127),Z1076,Z1076⟩,⟨Z1850,Z6372,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z7355 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4108 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1209,(R Z5671 u127 127),Z1209,Z1209⟩,⟨Z2047,Z6620,Z2047,Z2047⟩,⟨Z2805,Z7584,Z2805,Z2805⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4720 u56 56) u120 120) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5792 u56 56) u120 120),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2235 107),(R Z6897 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5051 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1590,(R Z6058 u70 70),Z1590,Z1590⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7007 u70 70) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1103,Z5506,Z1103,Z1103⟩,⟨Z1884,Z6426,Z1884,Z1884⟩,⟨(R (R Z2651 u20 20) u56 56),Z7413,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z372,(R Z4384 u87 87),Z372,Z372⟩,⟨(R Z1276 u26 26),(R (R Z5703 u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2077,(R Z6718 u70 70),Z2077,Z2077⟩,⟨(R u113 Z2934 113),(R Z7634 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4814 u87 87),Z618,Z618⟩,⟨(R u84 Z1457 84),(R (R Z5843 u56 56) u120 120),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2251 43),(R Z6936 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1630,(R Z6108 u16 16),Z1630,Z1630⟩,⟨(R Z2485 u128 128),Z7091,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3500⟩⟩,⟨⟨⟨Z182,Z3825,Z182,Z182⟩,⟨Z1134,(R Z5544 u87 87),Z1134,Z1134⟩,⟨Z1956,Z6462,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7457 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1347 90),(R (R Z5739 u56 56) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u90 Z2988 90),(R Z7734 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4886,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1510,Z5866,Z1510,Z1510⟩,⟨(R u45 Z2311 45),(R (R Z6962 u70 70) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u84 Z1018 84),Z5275,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6162,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R Z7141 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3587,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1023 84),(R Z5291 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6244 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7175 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3845,Z194,Z194⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5550 u87 87) u127 127),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1966,Z6478,Z1966,Z1966⟩,⟨(R u113 Z2718 113),Z7479,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5746 u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6812,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z7764,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4899 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (R Z5871 u56 56) u120 120) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),(R Z6967 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1039 84),(R Z5311 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1782,Z6320,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7324 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4012,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1163,(R (R (R Z5582 u56 56) u87 87) u120 120),Z1163,Z1163⟩,⟨Z2018,(R Z6572 u94 94),Z2018,Z2018⟩,⟨Z2778,Z7568,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4694 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1409,(R Z5778 u127 127),Z1409,Z1409⟩,⟨(R u43 Z2223 43),Z6864,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3092,(R Z7792 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z812,Z5019,Z812,Z812⟩,⟨Z1579,(R Z6036 u70 70),Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R Z6993 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),Z5491,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,Z6394,Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4216,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1225 u56 56),(R (R Z5683 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2053,Z6658,Z2053,Z2053⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7597 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z592,(R (R Z4747 u56 56) u120 120),Z592,Z592⟩,⟨(R u84 Z1444 84),(R (R (R Z5813 u56 56) u120 120) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2240 107),(R (R Z6908 u70 70) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5208 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,(R Z6072 u70 70),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7027 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3795,Z159,Z159⟩,⟨Z1108,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1108,Z1108⟩,⟨Z1889,Z6438,Z1889,Z1889⟩,⟨(R u84 Z2663 84),Z7419,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z384,Z4496,Z384,Z384⟩,⟨(R u90 Z1284 90),Z5708,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2086,(R Z6728 u70 70),Z2086,Z2086⟩,⟨(R Z2968 u26 26),(R Z7653 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4845 u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R (R Z5853 u56 56) u120 120),Z1468,Z1468⟩,⟨(R u107 Z2272 107),(R Z6942 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z957 u20 20),Z5248,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1640 64),Z6124,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2495 49),(R Z7109 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3601,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),Z5296,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1745,(R Z6266 u16 16),Z1745,Z1745⟩,⟨(R u113 Z2521 113),Z7253,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1151,(R Z5567 u87 87),Z1151,Z1151⟩,⟨Z1981,(R Z6500 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7503 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4636 u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1362,(R Z5751 u127 127),Z1362,Z1362⟩,⟨Z2176,Z6833,Z2176,Z2176⟩,⟨(R u107 Z3028 107),(R Z7773 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z752,(R (R Z4933 u56 56) u120 120),Z752,Z752⟩,⟨(R (R Z1540 u14 14) u26 26),Z5960,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2320 109),(R Z6972 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1044,Z1044⟩,⟨(R u107 Z1815 107),Z6340,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z7329 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z306,(R (R Z4034 u56 56) u120 120),Z306,Z306⟩,⟨Z1167,(R (R Z5586 u87 87) u127 127),Z1167,Z1167⟩,⟨Z2026,(R Z6586 u94 94),Z2026,Z2026⟩,⟨(R Z2782 u120 120),Z7572,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4704,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R Z5782 u127 127),Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z6872,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u78 Z817 78),(R (R Z5038 u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1583,(R Z6044 u70 70),Z1583,Z1583⟩,⟨(R u109 Z2357 109),(R Z6999 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,(R (R Z5499 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1875,Z6410,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z4248,Z357,Z357⟩,⟨(R u84 Z1239 84),(R Z5692 u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2060,Z6680,Z2060,Z2060⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7601 u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z603,Z4781,Z603,Z603⟩,⟨Z1449,(R (R Z5824 u56 56) u120 120),Z1449,Z1449⟩,⟨(R u43 Z2244 43),(R (R Z6919 u16 16) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 Z3169 64)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z5219,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6082 u70 70),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2435,(R (R Z7059 u16 16) u94 94),Z2435,Z2435⟩,Z3488⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3810,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1112,(R Z5532 u87 87),Z1112,Z1112⟩,⟨(R u109 Z1918 109),Z6452,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2670 84),Z7430,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z388,(R Z4512 u127 127),Z388,Z388⟩,⟨Z1306,Z5714,Z1306,Z1306⟩,⟨(R Z2096 u120 120),Z6758,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u90 Z2976 90),(R Z7657 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4864 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1490,(R (R Z5858 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2276 107),(R Z6947 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3237⟩,⟨⟨Z962,Z5258,Z962,Z962⟩,⟨Z1657,(R Z6136 u94 94),Z1657,Z1657⟩,⟨(R u49 Z2505 49),(R Z7128 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1031 84),(R (R Z5303 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,(R Z6284 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7303 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R (R Z5571 u87 87) u127 127),Z1155,Z1155⟩,⟨(R Z1991 u70 70),(R Z6534 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2755 u56 56),(R Z7532 u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4658 u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1391,(R Z5760 u127 127),Z1391,Z1391⟩,⟨Z2202,(R Z6848 u94 94),Z2202,Z2202⟩,⟨(R u107 Z3045 107),(R Z7779 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z772,(R (R (R Z4975 u56 56) u87 87) u120 120),Z772,Z772⟩,⟨(R (R Z1545 u14 14) u26 26),Z5984,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),(R Z6976 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R Z5450 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u107 Z1828 107),Z6356,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,(R (R Z4105 u56 56) u120 120),Z320,Z320⟩,⟨Z1201,Z5661,Z1201,Z1201⟩,⟨Z2043,(R Z6596 u94 94),Z2043,Z2043⟩,⟨(R Z2786 u120 120),Z7576,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z565,(R (R Z4714 u56 56) u120 120),Z565,Z565⟩,⟨(R (R Z1434 u20 20) u26 26),Z5786,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2232 107),(R Z6889 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z823,(R (R Z5047 u56 56) u120 120),Z823,Z823⟩,⟨Z1587,(R Z6052 u70 70),Z1587,Z1587⟩,⟨(R u109 Z2361 109),(R (R Z7004 u70 70) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1100,(R (R Z5503 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1879,Z6418,Z1879,Z1879⟩,⟨Z2626,(R Z7402 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z365,(R (R Z4355 u56 56) u120 120),Z365,Z365⟩,⟨Z1254,Z5700,Z1254,Z1254⟩,⟨(R Z2074 u56 56),Z6694,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2916,Z7607,Z2916,Z2916⟩⟩,⟨⟨Z614,Z4803,Z614,Z614⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R (R Z5834 u56 56) u120 120) u127 127),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2248 43),(R (R Z6928 u16 16) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3176⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5224 u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1626,(R Z6092 u70 70),Z1626,Z1626⟩,⟨(R Z2482 u128 128),(R Z7073 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3818,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1122,(R Z5540 u87 87),Z1122,Z1122⟩,⟨Z1939,(R Z6458 u94 94),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z7454 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z399,Z4548,Z399,Z399⟩,⟨(R u90 Z1341 90),(R Z5724 u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2101 u120 120),(R Z6772 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2984,(R Z7701 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R Z4872 u56 56) u120 120),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1505,(R (R Z5863 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u45 Z2301 45),(R Z6959 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z988 u87 87),Z5272,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6154,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z7138 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),(R (R Z5307 u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1778,Z6304,Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R Z7320 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3886,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1159,(R Z5578 u87 87),Z1159,Z1159⟩,⟨(R Z1995 u70 70),Z6550,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2768,(R Z7536 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4680 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1403,Z5771,Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R Z6852 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3065 64),(R Z7787 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z5008 u56 56) u120 120),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1575,Z6008,Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R Z6980 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5469 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1853,Z6374,Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z7357 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z348,Z4116,Z348,Z348⟩,⟨Z1215,Z5672,Z1215,Z1215⟩,⟨Z2048,Z6624,Z2048,Z2048⟩,⟨Z2807,(R Z7588 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z588 u16 16),Z4721,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1440 90),(R (R Z5798 u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2236 107),(R Z6898 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5052 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,(R Z6062 u70 70),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7009 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3436⟩⟩,⟨⟨⟨Z139,Z3771,Z139,Z139⟩,⟨Z1104,(R Z5507 u127 127),Z1104,Z1104⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨(R Z2652 u20 20),(R Z7414 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4406 u56 56) u87 87) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1278 u26 26),(R (R (R Z5704 u56 56) u120 120) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2079,(R Z6719 u70 70),Z2079,Z2079⟩,⟨(R u113 Z2937 113),Z7639,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1458,(R (R Z5847 u56 56) u120 120),Z1458,Z1458⟩,⟨(R u43 Z2252 43),(R (R Z6937 u70 70) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5232 u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u64 Z1632 64),Z6112,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2486 u128 128),Z7092,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3501⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5546 u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1959,Z6464,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R Z7458 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z4572,Z429,Z429⟩,⟨(R u90 Z1348 90),Z5741,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6800,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2989,(R Z7735 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4887,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1513 u94 94),(R Z5867 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),(R Z6963 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u84 Z1019 84),(R Z5276 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6182,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7142 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1024 84),Z5293,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6256 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z7215,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R Z5555 u56 56) u87 87) u120 120),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1969,Z6484,Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z7489,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4588 u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5747 u56 56) u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2155,(R Z6820 u94 94),Z2155,Z2155⟩,⟨(R u43 Z3005 43),(R Z7769 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4900 u56 56) u120 120) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1523,(R Z5872 u127 127),Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R Z6968 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1040 84),(R Z5419 u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1784,Z6328,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7325 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨Z1164,(R (R (R (R Z5583 u56 56) u87 87) u120 120) u127 127),Z1164,Z1164⟩,⟨Z2020,(R Z6574 u94 94),Z2020,Z2020⟩,⟨Z2779,(R Z7569 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4695 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R (R Z5779 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z6869,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3093,Z7800,Z3093,Z3093⟩⟩,⟨⟨Z813,(R Z5020 u127 127),Z813,Z813⟩,⟨Z1580,(R (R Z6038 u16 16) u70 70),Z1580,Z1580⟩,⟨(R u45 Z2335 45),(R Z6994 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1093,Z5492,Z1093,Z1093⟩,⟨Z1863,Z6402,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z4227,Z353,Z353⟩,⟨(R (R Z1226 u20 20) u56 56),Z5685,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2054,Z6664,Z2054,Z2054⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7598 u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z593,(R Z4770 u87 87),Z593,Z593⟩,⟨Z1446,(R Z5815 u127 127),Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R Z6909 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5210,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),(R Z6074 u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7032 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3464⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3797,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1109,(R Z5529 u87 87),Z1109,Z1109⟩,⟨Z1890,Z6440,Z1890,Z1890⟩,⟨(R u84 Z2664 84),Z7420,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z385,(R (R Z4498 u56 56) u120 120),Z385,Z385⟩,⟨(R u90 Z1286 90),Z5709,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2088,Z6736,Z2088,Z2088⟩,⟨(R Z2972 u26 26),(R Z7654 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4848 u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,Z5854,Z1471,Z1471⟩,⟨(R u107 Z2273 107),(R Z6943 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3213 64)⟩,⟨⟨(R Z958 u20 20),(R (R Z5254 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u64 Z1643 64),Z6128,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2496 49),Z7112,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1028 84),(R Z5297 u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1746,(R Z6270 u16 16),Z1746,Z1746⟩,⟨(R u49 Z2523 49),(R Z7261 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1152,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1152,Z1152⟩,⟨Z1983,Z6506,Z1983,Z1983⟩,⟨Z2731,Z7508,Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4640,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1365,(R (R Z5757 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2177,(R Z6839 u94 94),Z2177,Z2177⟩,⟨(R u107 Z3033 107),(R Z7776 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z758,Z4960,Z758,Z758⟩,⟨(R Z1541 u26 26),(R Z5966 u16 16),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2321 109),(R (R Z6973 u70 70) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1057,(R Z5428 u87 87),Z1057,Z1057⟩,⟨(R u107 Z1818 107),Z6344,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z7330 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,(R (R Z4036 u56 56) u120 120),Z308,Z308⟩,⟨Z1168,Z5653,Z1168,Z1168⟩,⟨Z2029,(R Z6588 u94 94),Z2029,Z2029⟩,⟨(R Z2783 u120 120),Z7573,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4708 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1420,(R (R Z5783 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z6886 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u78 Z818 78),Z5042,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1584,(R Z6046 u70 70),Z1584,Z1584⟩,⟨(R u109 Z2358 109),(R (R Z7001 u70 70) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1097,Z5500,Z1097,Z1097⟩,⟨Z1876,Z6412,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z7378 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,(R Z4252 u127 127),Z359,Z359⟩,⟨Z1241,(R (R Z5694 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2062,Z6682,Z2062,Z2062⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7602 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z604,Z4782,Z604,Z604⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5828 u56 56) u120 120),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2245 43),(R (R Z6920 u16 16) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 Z3171 64)⟩,⟨⟨(R Z906 u20 20),Z5220,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6084 u70 70),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R Z2457 u16 16),(R Z7063 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3489⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3811,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1113,(R Z5537 u87 87),Z1113,Z1113⟩,⟨(R u109 Z1924 109),Z6454,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2674 84),Z7432,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z389,Z4536,Z389,Z389⟩,⟨(R u90 Z1335 90),(R Z5716 u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2098 u120 120),(R Z6766 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2978,(R Z7658 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z664 109),Z4865,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1492,(R (R (R Z5859 u56 56) u120 120) u127 127),Z1492,Z1492⟩,⟨(R u107 Z2277 107),(R (R Z6950 u70 70) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u84 Z970 84),Z5263,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1659,Z6140,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z7129,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1032 84),Z5304,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1756,Z6298,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z7307 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3883,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1156,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1156,Z1156⟩,⟨(R Z1992 u70 70),(R Z6536 u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2756 u56 56),(R Z7533 u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4660 u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1392,(R (R Z5764 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2203,(R Z6849 u94 94),Z2203,Z2203⟩,⟨Z3052,(R Z7782 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z773,(R (R Z4998 u56 56) u120 120),Z773,Z773⟩,⟨Z1572,(R Z5994 u94 94),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R Z6977 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5453 u127 127),Z1067,Z1067⟩,⟨Z1837,(R Z6366 u94 94),Z1837,Z1837⟩,⟨Z2575,(R Z7345 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z323,(R (R Z4106 u56 56) u120 120),Z323,Z323⟩,⟨Z1203,(R Z5662 u127 127),Z1203,Z1203⟩,⟨Z2044,Z6608,Z2044,Z2044⟩,⟨Z2787,(R Z7579 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z579,(R (R Z4716 u56 56) u120 120),Z579,Z579⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5787 u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2233 107),(R (R Z6892 u70 70) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3105⟩,⟨⟨Z828,Z5048,Z828,Z828⟩,⟨Z1588,(R Z6054 u70 70),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7005 u70 70) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z5504 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1881,Z6420,Z1881,Z1881⟩,⟨Z2628,Z7411,Z2628,Z2628⟩⟩,⟨⟨Z366,(R (R Z4356 u56 56) u120 120),Z366,Z366⟩,⟨Z1273,(R Z5701 u127 127),Z1273,Z1273⟩,⟨(R Z2075 u56 56),Z6696,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2924 113),Z7608,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z615,(R (R Z4809 u56 56) u120 120),Z615,Z615⟩,⟨(R u90 Z1455 90),Z5835,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2249 43),(R Z6933 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3189⟩,⟨⟨(R u84 Z921 84),(R Z5225 u87 87),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1627,(R Z6094 u70 70),Z1627,Z1627⟩,⟨Z2483,Z7078,Z2483,Z2483⟩,Z3496⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3820,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1125,(R (R Z5541 u87 87) u127 127),Z1125,Z1125⟩,⟨Z1943,(R Z6459 u94 94),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7455 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z400 u70 70),Z4556,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u90 Z1342 90),Z5730,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2102,(R Z6773 u16 16),Z2102,Z2102⟩,⟨(R u90 Z2985 90),Z7708,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z4879 u56 56) u120 120),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1506,(R (R Z5864 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u45 Z2306 45),(R Z6960 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u84 Z1016 84),(R (R Z5273 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6156,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z7139 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1036 84),(R (R Z5308 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1779,Z6308,Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R Z7321 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3984,Z270,Z270⟩,⟨Z1160,(R Z5579 u87 87),Z1160,Z1160⟩,⟨Z1996,Z6554,Z1996,Z1996⟩,⟨Z2769,Z7561,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z525 43),Z4688,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1404,(R (R Z5775 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R Z6853 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,(R Z7788 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z806 78),(R Z5011 u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1576,Z6022,Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R (R Z6983 u70 70) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5477 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1856,Z6386,Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z7360 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4120 u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1222 u20 20),(R (R Z5676 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2049,Z6630,Z2049,Z2049⟩,⟨(R Z2808 u56 56),Z7589,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z589,Z4723,Z589,Z589⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5807 u56 56) u120 120),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2237 107),(R Z6904 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5053 u56 56) u120 120) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1592,(R (R Z6066 u70 70) u94 94),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7011 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z1105,(R Z5508 u127 127),Z1105,Z1105⟩,⟨Z1886,Z6430,Z1886,Z1886⟩,⟨(R (R Z2653 u20 20) u56 56),Z7415,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4408 u56 56) u87 87) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1279 u26 26),Z5705,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,(R (R Z6722 u70 70) u94 94),Z2080,Z2080⟩,⟨Z2942,(R Z7643 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),(R Z4823 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 Z1459 84),(R (R Z5848 u56 56) u120 120),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2269 107),(R Z6938 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u90 Z926 90),(R Z5233 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1634 64),Z6116,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2490 49),Z7095,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3841,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1143 u94 94),(R (R (R Z5547 u56 56) u87 87) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,Z6466,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7459 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4574 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1349 90),(R Z5742 u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6806,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2990 90),(R Z7737 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R Z4890 u56 56) u120 120),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R Z1514 u94 94),(R Z5868 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6964 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u84 Z1020 84),(R (R Z5281 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6236 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),Z7149,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25671 ok25671)
