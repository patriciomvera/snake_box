import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31939 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214327) (lf 3589) (lf 3589)) (node (lf 10492234943190538) (lf 7048440515153950) (lf 10492234943190538) (lf 10492234943190538)) (node (lf 31329723081) (lf 8174200038640648) (lf 31329723081) (lf 31329723081)) (lf 16042568028328)) (node (node (lf 13766483841668) (lf 203117) (lf 13766483841668) (lf 13766483841668)) (node (lf 62742187) (lf 8458290652551208) (lf 62742187) (lf 62742187)) (node (lf 15187877449) (lf 6627326216400916) (lf 15187877449) (lf 15187877449)) (lf 15195757105)) (node (node (lf 40185491) (lf 23397948456) (lf 40185491) (lf 40185491)) (node (lf 14970409) (lf 30118297676) (lf 14970409) (lf 14970409)) (node (lf 23374409) (lf 8389845784776742) (lf 23374409) (lf 23374409)) (lf 66973427)) (node (node (lf 10347922430381574) (lf 27701320776) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 17070649) (lf 14525086070822) (lf 17070649) (lf 17070649)) (node (lf 54885) (lf 9023441780922424) (lf 54885) (lf 54885)) (lf 17347428929))) (node (node (node (lf 9710085) (lf 206149) (lf 9710085) (lf 9710085)) (node (lf 14641550885) (lf 30106239006) (lf 14641550885) (lf 14641550885)) (node (lf 54367883) (lf 7331286930716680) (lf 54367883) (lf 54367883)) (lf 61707947)) (node (node (lf 105099) (lf 214393) (lf 105099) (lf 105099)) (node (lf 15183667753) (lf 7260510700989484) (lf 15183667753) (lf 15183667753)) (node (lf 32401365705) (lf 6626366291203108) (lf 32401365705) (lf 32401365705)) (lf 6633810031209914416)) (node (node (lf 20574972553) (lf 25814925356) (lf 20574972553) (lf 20574972553)) (node (lf 8202774043) (lf 7895342573983798) (lf 8202774043) (lf 8202774043)) (node (lf 47691) (lf 9019866489057322) (lf 47691) (lf 47691)) (lf 13238135866576952)) (node (node (lf 5513169417) (lf 34154282096) (lf 5513169417) (lf 5513169417)) (node (lf 34544644785) (lf 17622161227818) (lf 34544644785) (lf 34544644785)) (node (lf 28625445) (lf 9023167439884348) (lf 28625445) (lf 28625445)) (lf 34556985536))) (node (node (node (lf 10228231) (lf 209233) (lf 10228231) (lf 10228231)) (node (lf 49636013) (lf 8458289310373918) (lf 49636013) (lf 49636013)) (node (lf 31864494789) (lf 6203875992292366) (lf 31864494789) (lf 31864494789)) (lf 16317982808236)) (node (node (lf 27829026447) (lf 215423) (lf 27829026447) (lf 27829026447)) (node (lf 13217941772456) (lf 7261198164197422) (lf 13217941772456) (lf 13217941772456)) (node (lf 6128983214411523140) (lf 6627328363884580) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34557254321)) (node (node (lf 95899) (lf 32257925166) (lf 95899) (lf 95899)) (node (lf 50690747) (lf 8952249476235328) (lf 50690747) (lf 50690747)) (node (lf 128667) (lf 6626917657633840) (lf 128667) (lf 128667)) (lf 32303725)) (node (node (lf 14105727497) (lf 7048714587756568) (lf 14105727497) (lf 14105727497)) (node (lf 15696548432516) (lf 15972898492476) (lf 15696548432516) (lf 15696548432516)) (node (lf 29151847) (lf 9023998516062316) (lf 29151847) (lf 29151847)) (lf 198933))) (node (node (node (lf 9808654857) (lf 211297) (lf 9808654857) (lf 9808654857)) (node (lf 14910508559) (lf 25813876776) (lf 14910508559) (lf 14910508559)) (node (lf 32132931275) (lf 6909075267811342) (lf 32132931275) (lf 32132931275)) (lf 34288819943)) (node (node (lf 18969802318852) (lf 30104666136) (lf 18969802318852) (lf 18969802318852)) (node (lf 7395364375) (lf 30113579066) (lf 7395364375) (lf 7395364375)) (node (lf 111315) (lf 9023988852385828) (lf 111315) (lf 111315)) (lf 64349875)) (node (node (lf 25461279) (lf 30112530486) (lf 25461279) (lf 25461279)) (node (lf 66942647) (lf 14525079779342) (lf 66942647) (lf 66942647)) (node (lf 48719) (lf 9023440707180592) (lf 48719) (lf 48719)) (lf 34560931567)) (node (node (lf 31321313957) (lf 7894101596861464) (lf 31321313957) (lf 31321313957)) (node (lf 14112033289) (lf 17624990548084) (lf 14112033289) (lf 14112033289)) (lf 27577929) (lf 202023)))) (node (node (node (node (lf 17732043541508) (lf 210235) (lf 17732043541508) (lf 17732043541508)) (node (lf 25144678027) (lf 6415396690745374) (lf 25144678027) (lf 25144678027)) (node (lf 7614145052117128) (lf 6485625043702792) (lf 7614145052117128) (lf 7614145052117128)) (lf 29153899)) (node (node (lf 11286027) (lf 201071) (lf 11286027) (lf 11286027)) (node (lf 32123997839) (lf 8459665042096168) (lf 32123997839) (lf 32123997839)) (node (lf 15192072781) (lf 8316450967156756) (lf 15192072781) (lf 15192072781)) (lf 17343766097)) (node (node (lf 41758355) (lf 25813876776) (lf 41758355) (lf 41758355)) (node (lf 14963225) (lf 34145369166) (lf 14963225) (lf 14963225)) (node (lf 49753) (lf 6626779413372970) (lf 49753) (lf 49753)) (lf 64868023)) (node (node (lf 10351222040579590) (lf 34143796296) (lf 10351222040579590) (lf 10351222040579590)) (node (lf 17331155505) (lf 15348110221354) (lf 17331155505) (lf 17331155505)) (node (lf 120549) (lf 8317006091683900) (lf 120549) (lf 120549)) (lf 33874497))) (node (node (node (lf 39129733) (lf 214345) (lf 39129733) (lf 39129733)) (node (lf 14645748269) (lf 7471615056047134) (lf 14645748269) (lf 14645748269)) (node (lf 14651005509) (lf 8597924335351816) (lf 14651005509) (lf 14651005509)) (lf 29678125)) (node (node (lf 27425576068) (lf 221561) (lf 27425576068) (lf 27425576068)) (node (lf 10703754299202604) (lf 8458291189422124) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 16520780028104) (lf 8385584908751908) (lf 16520780028104) (lf 16520780028104)) (lf 34557255405)) (node (node (lf 29173822101) (lf 28499290156) (lf 29173822101) (lf 29173822101)) (node (lf 49641131) (lf 8951423500331062) (lf 49641131) (lf 49641131)) (node (lf 6237280849675981850) (lf 8316453919946794) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 13238135594987576)) (node (node (lf 14105727527) (lf 7188490004479000) (lf 14105727527) (lf 14105727527)) (node (lf 11406618723912196) (lf 14526162438192) (lf 11406618723912196) (lf 11406618723912196)) (node (lf 62247653) (lf 8601367288536124) (lf 62247653) (lf 62247653)) (lf 207763))) (node (node (node (lf 18632199) (lf 217429) (lf 18632199) (lf 18632199)) (node (lf 62225069) (lf 8951007962242078) (lf 62225069) (lf 62225069)) (node (lf 58038981) (lf 6626363338413070) (lf 58038981) (lf 58038981)) (lf 15195756079)) (node (node (lf 14179607584394) (lf 21246262296) (lf 14179607584394) (lf 14179607584394)) (node (lf 16518490708136) (lf 8950048037044270) (lf 16518490708136) (lf 16518490708136)) (node (lf 32940337861) (lf 7331290688813092) (lf 32940337861) (lf 32940337861)) (lf 32407659185)) (node (node (lf 79509) (lf 98368) (lf 79509) (lf 79509)) (node (lf 50689719) (lf 8952250549977160) (lf 50689719) (lf 50689719)) (node (lf 25475661) (lf 9019867294363696) (lf 25475661) (lf 25475661)) (lf 30726717)) (node (node (lf 22726658697) (lf 6767377047903256) (lf 22726658697) (lf 22726658697)) (node (lf 54366919) (lf 16247776401468) (lf 54366919) (lf 54366919)) (lf 29150759) (lf 214297))) (node (node (node (lf 9293627408781830) (lf 220075) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 23802500751) (lf 30108860456) (lf 23802500751) (lf 23802500751)) (node (lf 27836386959) (lf 8597925140658190) (lf 27836386959) (lf 27836386959)) (lf 32409231023)) (node (node (lf 40184467) (lf 23126890526) (lf 40184467) (lf 40184467)) (node (lf 24878343847) (lf 27430787136) (lf 24878343847) (lf 24878343847)) (node (lf 111255) (lf 8385997494050854) (lf 111255) (lf 111255)) (lf 59989)) (node (node (lf 20079520534565) (lf 27429214266) (lf 20079520534565) (lf 20079520534565)) (node (lf 48062111) (lf 14522669618212) (lf 48062111) (lf 48062111)) (node (lf 114383) (lf 6909080904955960) (lf 114383) (lf 114383)) (lf 66975479)) (node (node (lf 31319216777) (lf 7261744967225368) (lf 31319216777) (lf 31319216777)) (node (lf 5912387943877872648) (lf 6624850704607240) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 27562537) (lf 199979)))) (node (node (node (node (lf 71303) (lf 213313) (lf 71303) (lf 71303)) (node (lf 16103756617354) (lf 7471065300229150) (lf 16103756617354) (lf 16103756617354)) (node (lf 8177645701662856) (lf 8174887233413128) (lf 8177645701662856) (lf 8177645701662856)) (lf 62773995)) (node (node (lf 87691) (lf 211313) (lf 87691) (lf 87691)) (node (lf 8737021485) (lf 7189592200469548) (lf 8737021485) (lf 8737021485)) (node (lf 11829658509416520) (lf 9023436949084180) (lf 11829658509416520) (lf 11829658509416520)) (lf 15195230801)) (node (node (lf 48049799) (lf 28498241576) (lf 48049799) (lf 48049799)) (node (lf 24878338713) (lf 32271032416) (lf 24878338713) (lf 24878338713)) (node (lf 59093717) (lf 8385998030921770) (lf 59093717) (lf 59093717)) (lf 33877561)) (node (node (lf 12530342776454) (lf 34144844876) (lf 12530342776454) (lf 12530342776454)) (node (lf 50690745) (lf 15349720840234) (lf 50690745) (lf 50690745)) (node (lf 124651) (lf 8177093236006972) (lf 124651) (lf 124651)) (lf 33866305))) (node (node (node (lf 84613) (lf 212301) (lf 84613) (lf 84613)) (node (lf 46488235) (lf 7471889933956126) (lf 46488235) (lf 46488235)) (node (lf 11688645606021706) (lf 8600947992350728) (lf 11688645606021706) (lf 11688645606021706)) (lf 32408721101)) (node (node (lf 9505146761122822) (lf 212349) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 32392961709) (lf 26889195566) (lf 32392961709) (lf 32392961709)) (node (lf 108115) (lf 6626778608066596) (lf 108115) (lf 108115)) (lf 32409244369)) (node (node (lf 14868143221908) (lf 89134) (lf 14868143221908) (lf 14868143221908)) (node (lf 49108635) (lf 7473130642643002) (lf 49108635) (lf 49108635)) (node (lf 114379) (lf 8317828309491754) (lf 114379) (lf 114379)) (lf 33355379)) (node (node (lf 7663276581) (lf 6415121007530008) (lf 7663276581) (lf 7663276581)) (node (lf 30791799493) (lf 16247773255728) (lf 30791799493) (lf 30791799493)) (node (lf 64346853) (lf 9023993147353156) (lf 64346853) (lf 64346853)) (lf 198921))) (node (node (node (lf 52236935) (lf 213335) (lf 52236935) (lf 52236935)) (node (lf 6589011471) (lf 8953344424468510) (lf 6589011471) (lf 6589011471)) (node (lf 106063) (lf 6908250634084366) (lf 106063) (lf 106063)) (lf 14925209135)) (node (node (lf 6040083) (lf 77848) (lf 6040083) (lf 6040083)) (node (lf 32529542323) (lf 25012237366) (lf 32529542323) (lf 32529542323)) (node (lf 7755433910044820) (lf 8597928093448228) (lf 7755433910044820) (lf 7755433910044820)) (lf 8495820645179568)) (node (node (lf 29577262228) (lf 108628) (lf 29577262228) (lf 29577262228)) (node (lf 50687663) (lf 8953351672225876) (lf 50687663) (lf 50687663)) (node (lf 47693) (lf 8316454725253168) (lf 47693) (lf 47693)) (lf 13378873889699900)) (node (node (lf 31319216807) (lf 26883428376) (lf 31319216807) (lf 31319216807)) (node (lf 102985) (lf 17620555333692) (lf 102985) (lf 102985)) (lf 64869095) (lf 198949))) (node (node (node (lf 27022135943) (lf 209251) (lf 27022135943) (lf 27022135943)) (node (lf 32124526247) (lf 7894103744345128) (lf 32124526247) (lf 32124526247)) (node (lf 8389164252632206) (lf 8390117441460238) (lf 8389164252632206) (lf 8389164252632206)) (lf 8460704723606702)) (node (node (lf 28628560517) (lf 25811255326) (lf 28628560517) (lf 28628560517)) (node (lf 33200369319) (lf 32262643776) (lf 33200369319) (lf 33200369319)) (node (lf 114375) (lf 6909078489036838) (lf 114375) (lf 114375)) (lf 32946899156)) (node (node (lf 30781297317) (lf 34140126266) (lf 30781297317) (lf 30781297317)) (node (lf 13219151830174) (lf 14525085546532) (lf 13219151830174) (lf 13219151830174)) (node (lf 33866321) (lf 8386824543696952) (lf 33866321) (lf 33866321)) (lf 131713)) (node (node (lf 8174891678910600) (lf 7473263518194712) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31327621831) (lf 6203737748031496) (lf 31327621831) (lf 31327621831)) (lf 31333388969) (lf 212269)))) (node (node (node (node (lf 68101) (lf 222127) (lf 68101) (lf 68101)) (node (lf 6588487205) (lf 26885001246) (lf 6588487205) (lf 6588487205)) (node (lf 54368971) (lf 8316174478635016) (lf 54368971) (lf 54368971)) (lf 65920747)) (node (node (lf 53288587) (lf 218023) (lf 53288587) (lf 53288587)) (node (lf 15183667759) (lf 28499290156) (lf 15183667759) (lf 15183667759)) (node (lf 30253883081) (lf 8174203796737060) (lf 30253883081) (lf 30253883081)) (lf 17343762993)) (node (node (lf 14955029) (lf 23398997036) (lf 14955029) (lf 14955029)) (node (lf 24878076056) (lf 7894105623393334) (lf 24878076056) (lf 24878076056)) (node (lf 59093657) (lf 6627329169190954) (lf 59093657) (lf 59093657)) (lf 30724665)) (node (node (lf 15829952974470) (lf 32267886676) (lf 15829952974470) (lf 15829952974470)) (node (lf 67470009) (lf 16246161070122) (lf 67470009) (lf 67470009)) (node (lf 30724709) (lf 9021518172430396) (lf 30724709) (lf 30724709)) (lf 34557248193))) (node (node (node (lf 51726981) (lf 215375) (lf 51726981) (lf 51726981)) (node (lf 49633963) (lf 7261196016713758) (lf 49633963) (lf 49633963)) (node (lf 54893259) (lf 6202639041701902) (lf 54893259) (lf 54893259)) (lf 16524545476812)) (node (node (lf 27824823947) (lf 219517) (lf 27824823947) (lf 27824823947)) (node (lf 25950509737) (lf 6767929756511278) (lf 25950509737) (lf 25950509737)) (node (lf 108179) (lf 8385997225615396) (lf 108179) (lf 108179)) (lf 34557254377)) (node (node (lf 15482395) (lf 26889195566) (lf 15482395) (lf 15482395)) (node (lf 17070651) (lf 8458018995867712) (lf 17070651) (lf 17070651)) (node (lf 128723) (lf 9023165023965226) (lf 128723) (lf 128723)) (lf 66975419)) (node (node (lf 14107824677) (lf 7470652178059288) (lf 14107824677) (lf 14107824677)) (node (lf 15696548434117) (lf 15971286831160) (lf 15696548434117) (lf 15696548434117)) (node (lf 64342693) (lf 9023448223373416) (lf 64342693) (lf 64342693)) (lf 208137))) (node (node (node (lf 43855495) (lf 212315) (lf 43855495) (lf 43855495)) (node (lf 14911036943) (lf 7893279110618152) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853485732878) (lf 8597100506931214) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 6597218146260130862)) (node (node (lf 7400970914441363) (lf 26883428376) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 30112530486) (lf 93751) (lf 93751)) (node (lf 45639) (lf 8319476771639332) (lf 45639) (lf 45639)) (lf 124531)) (node (node (lf 41758351) (lf 25012237366) (lf 41758351) (lf 41758351)) (node (lf 66945711) (lf 14525078206472) (lf 66945711) (lf 66945711)) (node (lf 58043085) (lf 8319478382252080) (lf 58043085) (lf 58043085)) (lf 6886012574028586078)) (node (node (lf 24876765861) (lf 30104666136) (lf 24876765861) (lf 24876765861)) (node (lf 14112034313) (lf 16248990390376) (lf 14112034313) (lf 14112034313)) (lf 64868007) (lf 207141))) (node (node (node (lf 11565309168772) (lf 207209) (lf 11565309168772) (lf 11565309168772)) (node (lf 45962919) (lf 7191378370007080) (lf 45962919) (lf 45962919)) (node (lf 10892384841) (lf 8174888844025876) (lf 10892384841) (lf 10892384841)) (lf 123505)) (node (node (lf 8139287) (lf 30106239006) (lf 8139287) (lf 8139287)) (node (lf 94777) (lf 30117249096) (lf 94777) (lf 94777)) (node (lf 126615) (lf 8386822127777830) (lf 126615) (lf 126615)) (lf 65143)) (node (node (lf 30645766788) (lf 30115151936) (lf 30645766788) (lf 30645766788)) (node (lf 17480564694174) (lf 16247770109988) (lf 17480564694174) (lf 17480564694174)) (node (lf 17622443342040) (lf 8319479455993912) (lf 17622443342040) (lf 17622443342040)) (lf 33881665)) (node (node (lf 7931189803) (lf 8953343619162136) (lf 7931189803) (lf 7931189803)) (node (lf 31327621829) (lf 8314800089090056) (lf 31327621829) (lf 31327621829)) (lf 32407655081) (lf 203057))))) (node (node (node (node (node (lf 5637) (lf 219447) (lf 5637) (lf 5637)) (node (lf 10492234943714826) (lf 7259546749259806) (lf 10492234943714826) (lf 10492234943714826)) (node (lf 29180138121) (lf 8314937528044552) (lf 29180138121) (lf 29180138121)) (lf 16524007542952)) (node (node (lf 71179) (lf 207213) (lf 71179) (lf 71179)) (node (lf 32123999887) (lf 8458428091505704) (lf 32123999887) (lf 32123999887)) (node (lf 15192072783) (lf 8316176089247764) (lf 15192072783) (lf 15192072783)) (lf 17343766121)) (node (node (lf 41759383) (lf 86056) (lf 41759383) (lf 41759383)) (node (lf 14970393) (lf 34144844876) (lf 14970393) (lf 14970393)) (node (lf 45653) (lf 8390120662685734) (lf 45653) (lf 45653)) (lf 64874167)) (node (node (lf 10351222040580135) (lf 28506630216) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 17331157561) (lf 15349719791654) (lf 17331157561) (lf 17331157561)) (node (lf 54887) (lf 8601366751665208) (lf 54887) (lf 54887)) (lf 66161))) (node (node (node (lf 18098693) (lf 209221) (lf 18098693) (lf 18098693)) (node (lf 14645746219) (lf 32253730846) (lf 14645746219) (lf 14645746219)) (node (lf 16108059989642) (lf 8175711867140104) (lf 16108059989642) (lf 16108059989642)) (lf 8812479994762410)) (node (node (lf 88709) (lf 215971) (lf 88709) (lf 88709)) (node (lf 10700453750265896) (lf 8456779360922668) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 32405562061) (lf 7330053738222628) (lf 32405562061) (lf 32405562061)) (lf 6633810031208865840)) (node (node (lf 24870465173) (lf 26888671276) (lf 24870465173) (lf 24870465173)) (node (lf 7932237339) (lf 8950873744513078) (lf 7932237339) (lf 7932237339)) (node (lf 63069) (lf 6909079025907754) (lf 63069) (lf 63069)) (lf 13238135866568760)) (node (node (lf 14103629349) (lf 6062590089247768) (lf 14103629349) (lf 14103629349)) (node (lf 17618139443376) (lf 14524551819312) (lf 17618139443376) (lf 17618139443376)) (node (lf 30722629) (lf 8390123615475772) (lf 30722629) (lf 30722629)) (lf 199555))) (node (node (node (lf 18616839) (lf 211285) (lf 18616839) (lf 18616839)) (node (lf 62218925) (lf 8950870523287582) (lf 62218925) (lf 62218925)) (node (lf 54893253) (lf 6626088460504078) (lf 54893253) (lf 54893253)) (lf 16524543891628)) (node (node (lf 11978432910470) (lf 217471) (lf 11978432910470) (lf 11978432910470)) (node (lf 16516476655784) (lf 7472304398303278) (lf 16516476655784) (lf 16516476655784)) (node (lf 6128138514200037396) (lf 8175440747327524) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 32408707761)) (node (node (lf 41760403) (lf 34136980526) (lf 41760403) (lf 41760403)) (node (lf 49641133) (lf 8953348987871296) (lf 49641133) (lf 49641133)) (node (lf 8811378329097370) (lf 6627329974497328) (lf 8811378329097370) (lf 8811378329097370)) (lf 33876589)) (node (node (lf 14107824649) (lf 7259820821862424) (lf 14107824649) (lf 14107824649)) (node (lf 20746823) (lf 16243057796668) (lf 20746823) (lf 20746823)) (node (lf 31248999) (lf 9023998784497774) (lf 31248999) (lf 31248999)) (lf 205077))) (node (node (node (lf 9291426234108932) (lf 213345) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 10633245968061454) (lf 26887622696) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 28105873039) (lf 8175712672446478) (lf 28105873039) (lf 28105873039)) (lf 32409243343)) (node (node (lf 9716662359303172) (lf 32252157976) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 10915271776429078) (lf 32261070906) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 114393) (lf 6204154091426854) (lf 114393) (lf 114393)) (lf 8813030826419378)) (node (node (lf 25461273) (lf 32260022326) (lf 25461273) (lf 25461273)) (node (lf 49110687) (lf 16246153730062) (lf 49110687) (lf 49110687)) (node (lf 65119) (lf 8601365677923376) (lf 65119) (lf 65119)) (lf 67501819)) (node (node (lf 31317117577) (lf 7050088977301528) (lf 31317117577) (lf 31317117577)) (node (lf 14114132489) (lf 6202225919532040) (lf 14114132489) (lf 14114132489)) (lf 27576905) (lf 207143)))) (node (node (node (node (lf 69253) (lf 212283) (lf 69253) (lf 69253)) (node (lf 31590276779) (lf 8456090287101982) (lf 31590276779) (lf 31590276779)) (node (lf 8177095005538440) (lf 6626362533106696) (lf 8177095005538440) (lf 8177095005538440)) (lf 28628523)) (node (node (lf 19682827) (lf 203119) (lf 19682827) (lf 19682827)) (node (lf 62742159) (lf 8953345766645800) (lf 62742159) (lf 62742159)) (node (lf 15192072777) (lf 8386819711858708) (lf 15192072777) (lf 15192072777)) (lf 17343766065)) (node (node (lf 48049811) (lf 26887622696) (lf 48049811) (lf 48049811)) (node (lf 10981929802813464) (lf 30120394836) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 25473561) (lf 7330466860392490) (lf 25473561) (lf 25473561)) (lf 17487962426550)) (node (node (lf 24607806119) (lf 27702369356) (lf 24607806119) (lf 24607806119)) (node (lf 33849913) (lf 14523744937002) (lf 33849913) (lf 33849913)) (node (lf 124645) (lf 8387374836385852) (lf 124645) (lf 124645)) (lf 33866305))) (node (node (node (lf 43324037) (lf 216393) (lf 43324037) (lf 43324037)) (node (lf 14645746213) (lf 8456777481874462) (lf 14645746213) (lf 14645746213)) (node (lf 14654151237) (lf 9020136803563528) (lf 14654151237) (lf 14654151237)) (lf 15195216429)) (node (node (lf 73231) (lf 199555) (lf 73231) (lf 73231)) (node (lf 10703754299202600) (lf 8458840945240108) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 16522794081484) (lf 8596691142857764) (lf 16522794081484) (lf 16522794081484)) (lf 32409246417)) (node (node (lf 29173822089) (lf 30109909036) (lf 29173822089) (lf 29173822089)) (node (lf 33738290859) (lf 8952248134058038) (lf 33738290859) (lf 33738290859)) (node (lf 113363) (lf 8386822664648746) (lf 113363) (lf 113363)) (lf 128635)) (node (node (lf 7661178377) (lf 7469964983286808) (lf 7661178377) (lf 7661178377)) (node (lf 11406619797654020) (lf 15350796159024) (lf 11406619797654020) (lf 11406619797654020)) (node (lf 64344805) (lf 9023579756747836) (lf 64344805) (lf 64344805)) (lf 208131))) (node (node (node (lf 37556871) (lf 218453) (lf 37556871) (lf 37556871)) (node (lf 8316454742348964) (lf 7895889108576286) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 62233285) (lf 6274931931766798) (lf 62233285) (lf 62233285)) (lf 17075330639)) (node (node (lf 14179607584390) (lf 22588444696) (lf 14179607584390) (lf 14179607584390)) (node (lf 15450533427) (lf 7895341500241966) (lf 15450533427) (lf 15450533427)) (node (lf 29181184661) (lf 8175715625236516) (lf 29181184661) (lf 29181184661)) (lf 34557239985)) (node (node (lf 96923) (lf 102472) (lf 96923) (lf 96923)) (node (lf 50689711) (lf 8459669873934412) (lf 50689711) (lf 50689711)) (node (lf 49757) (lf 6909079831214128) (lf 49757) (lf 49757)) (lf 13378873891805276)) (node (node (lf 31317118629) (lf 24467500056) (lf 31317118629) (lf 31317118629)) (node (lf 60658375) (lf 16383604743228) (lf 60658375) (lf 60658375)) (lf 31247911) (lf 220441))) (node (node (node (lf 9293627408781828) (lf 197987) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 32124526251) (lf 32256352296) (lf 32124526251) (lf 32124526251)) (node (lf 32132404879) (lf 9020137608869902) (lf 32132404879) (lf 32132404879)) (lf 34288279215)) (node (node (lf 55913107) (lf 80926) (lf 55913107) (lf 55913107)) (node (lf 48590503) (lf 27699223616) (lf 48590503) (lf 48590503)) (node (lf 108231) (lf 6627328632320038) (lf 108231) (lf 108231)) (lf 32946899156)) (node (node (lf 10280714513697284) (lf 27697650746) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 66940591) (lf 15347303339044) (lf 66940591) (lf 66940591)) (node (lf 130783) (lf 7331293373167672) (lf 130783) (lf 130783)) (lf 66975471)) (node (node (lf 31321313929) (lf 7472851201331224) (lf 31321313929) (lf 31321313929)) (node (lf 5912387943877871624) (lf 8313700577454088) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 6489131342348980264) (lf 203051)))) (node (node (node (node (lf 75399) (lf 215361) (lf 75399) (lf 75399)) (node (lf 16105367230090) (lf 24469072926) (lf 16105367230090) (lf 16105367230090)) (node (lf 20748875) (lf 8315624722817032) (lf 20748875) (lf 20748875)) (lf 65919723)) (node (node (lf 104075) (lf 213361) (lf 104075) (lf 104075)) (node (lf 15179472429) (lf 7471067179277356) (lf 15179472429) (lf 15179472429)) (node (lf 28105874121) (lf 9023986704902164) (lf 28105874121) (lf 28105874121)) (lf 15195230769)) (node (node (lf 78361) (lf 30108860456) (lf 78361) (lf 78361)) (node (lf 25952604825) (lf 34150087776) (lf 25952604825) (lf 25952604825)) (node (lf 56994505) (lf 8597104265027626) (lf 56994505) (lf 56994505)) (lf 31248953)) (node (node (lf 15829952975015) (lf 30118821966) (lf 15829952975015) (lf 15829952975015)) (node (lf 50690737) (lf 14526160865322) (lf 50690737) (lf 50690737)) (node (lf 32542149860) (lf 8317830725410876) (lf 32542149860) (lf 32542149860)) (lf 34560926433))) (node (node (node (lf 100997) (lf 216397) (lf 100997) (lf 100997)) (node (lf 31856089771) (lf 8949633572697118) (lf 31856089771) (lf 31856089771)) (node (lf 11688645605233732) (lf 8601222870259720) (lf 11688645605233732) (lf 11688645605233732)) (lf 32408721069)) (node (node (lf 9505146765057546) (lf 213919) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 25950510761) (lf 28499814446) (lf 25950510761) (lf 25950510761)) (node (lf 43603) (lf 7330466055086116) (lf 43603) (lf 43603)) (lf 32409244337)) (node (node (lf 7612489329617032) (lf 24473267246) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 65894059) (lf 7895892866672698) (lf 65894059) (lf 65894059)) (node (lf 128735) (lf 9021515756511274) (lf 128735) (lf 128735)) (lf 33355323)) (node (node (lf 6587435529) (lf 6766964731039768) (lf 6587435529) (lf 6587435529)) (node (lf 28641168005) (lf 16795918460976) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 9023445002147920) (lf 62245573) (lf 62245573)) (lf 200969))) (node (node (node (lf 39657095) (lf 214359) (lf 39657095) (lf 39657095)) (node (lf 14911036971) (lf 6767379195386920) (lf 14911036971) (lf 14911036971)) (node (lf 14919441935) (lf 8174888038719502) (lf 14919441935) (lf 14919441935)) (lf 17074789935)) (node (node (lf 13380115) (lf 24467500056) (lf 13380115) (lf 13380115)) (node (lf 32528492178) (lf 27428165686) (lf 32528492178) (lf 32528492178)) (node (lf 8600134121530516) (lf 9020140561659940) (lf 8600134121530516) (lf 8600134121530516)) (lf 9023792654426288)) (node (node (lf 81439) (lf 114784) (lf 81439) (lf 81439)) (node (lf 50687647) (lf 8953353282838624) (lf 50687647) (lf 50687647)) (node (lf 59095765) (lf 8386823469955120) (lf 59095765) (lf 59095765)) (lf 13378460767533116)) (node (node (lf 24874667657) (lf 27420301336) (lf 24874667657) (lf 24874667657)) (node (lf 14112034373) (lf 17617452580412) (lf 14112034373) (lf 14112034373)) (lf 61198023) (lf 199973))) (node (node (node (lf 22722974341) (lf 199017) (lf 22722974341) (lf 22722974341)) (node (lf 46489231) (lf 7261197358891048) (lf 46489231) (lf 46489231)) (node (lf 8389164252630158) (lf 9023985899595790) (lf 8389164252630158) (lf 8389164252630158)) (lf 8953355324464302)) (node (node (lf 55913093) (lf 26885001246) (lf 55913093) (lf 55913093)) (node (lf 48064167) (lf 34141699136) (lf 48064167) (lf 48064167)) (node (lf 114327) (lf 7331290957248550) (lf 114327) (lf 114327)) (lf 32946899156)) (node (node (lf 23129574020) (lf 26893914176) (lf 23129574020) (lf 23129574020)) (node (lf 17480565746862) (lf 15349719267364) (lf 17480565746862) (lf 17480565746862)) (node (lf 6345578553394901072) (lf 8597930777802808) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 66175)) (node (node (lf 8175441434724488) (lf 7895888303269912) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 28104298121) (lf 6485212726839304) (lf 28104298121) (lf 28104298121)) (lf 32407669449) (lf 216367)))) (node (node (node (node (lf 5509637) (lf 198981) (lf 5509637) (lf 5509637)) (node (lf 8200149547) (lf 27421874206) (lf 8200149547) (lf 8200149547)) (node (lf 61709003) (lf 8386543223336968) (lf 61709003) (lf 61709003)) (lf 62772939)) (node (node (lf 44906123) (lf 203659) (lf 44906123) (lf 44906123)) (node (lf 8737020457) (lf 30109909036) (lf 8737020457) (lf 8737020457)) (node (lf 32401366729) (lf 8385310030842916) (lf 32401366729) (lf 32401366729)) (lf 15194169905)) (node (node (lf 7656974857) (lf 88108) (lf 7656974857) (lf 7656974857)) (node (lf 13219017609368) (lf 8457055581008950) (lf 13219017609368) (lf 13219017609368)) (node (lf 56988313) (lf 8175441552633898) (lf 56988313) (lf 56988313)) (lf 33870393)) (node (node (lf 86569) (lf 34146942036) (lf 86569) (lf 86569)) (node (lf 67470001) (lf 16383600024618) (lf 67470001) (lf 67470001)) (node (lf 27576901) (lf 8319479992864828) (lf 27576901) (lf 27576901)) (lf 34560663776))) (node (node (node (lf 69127) (lf 216399) (lf 69127) (lf 69127)) (node (lf 62216875) (lf 7472302250819614) (lf 62216875) (lf 62216875)) (node (lf 53843653) (lf 6624851509913614) (lf 53843653) (lf 53843653)) (lf 16524545476780)) (node (node (lf 27829018251) (lf 210303) (lf 27829018251) (lf 27829018251)) (node (lf 32392960681) (lf 6768204634420270) (lf 32392960681) (lf 32392960681)) (node (lf 109141) (lf 8597103459721252) (lf 109141) (lf 109141)) (lf 32408720081)) (node (node (lf 81563) (lf 27426068526) (lf 81563) (lf 81563)) (node (lf 16021037) (lf 8458293873776704) (lf 16021037) (lf 16021037)) (node (lf 108187) (lf 8601227433662506) (lf 108187) (lf 108187)) (lf 65922747)) (node (node (lf 14103628297) (lf 7892864646271000) (lf 14103628297) (lf 14103628297)) (node (lf 14595962014340) (lf 14526165583932) (lf 14595962014340) (lf 14595962014340)) (node (lf 60132005) (lf 8601373194116200) (lf 60132005) (lf 60132005)) (lf 197903))) (node (node (node (lf 52252295) (lf 215387) (lf 52252295) (lf 52252295)) (node (lf 6319525391) (lf 8456229068233768) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485730830) (lf 6627325411094542) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 6597710727469374510)) (node (node (lf 76309) (lf 27420301336) (lf 76309) (lf 76309)) (node (lf 7664854567) (lf 32260022326) (lf 7664854567) (lf 7664854567)) (node (lf 61017) (lf 8389845516341284) (lf 61017) (lf 61017)) (lf 30729779)) (node (node (lf 15277104901262) (lf 26891292726) (lf 15277104901262) (lf 15277104901262)) (node (lf 66945695) (lf 15349711927304) (lf 66945695) (lf 66945695)) (node (lf 113365) (lf 8600953361059888) (lf 113365) (lf 113365)) (lf 13449243308649566)) (node (node (lf 23800924809) (lf 32252157976) (lf 23800924809) (lf 23800924809)) (node (lf 14114132549) (lf 17623916806252) (lf 14114132549) (lf 14114132549)) (lf 60657319) (lf 208165))) (node (node (node (lf 13764332424324) (lf 209257) (lf 13764332424324) (lf 13764332424324)) (node (lf 23533014671) (lf 7472853348814888) (lf 23533014671) (lf 23533014671)) (node (lf 13040393805) (lf 8315626333429780) (lf 13040393805) (lf 13040393805)) (lf 15195757161)) (node (node (lf 6565383) (lf 32253730846) (lf 6565383) (lf 6565383)) (node (lf 8739122729) (lf 32264740936) (lf 8739122729) (lf 8739122729)) (node (lf 8670640303869078) (lf 8597928361883686) (lf 8670640303869078) (lf 8670640303869078)) (lf 60983)) (node (node (lf 30646815364) (lf 32262643776) (lf 30646815364) (lf 30646815364)) (node (lf 17479759387806) (lf 17620549042212) (lf 17479759387806) (lf 17479759387806)) (node (lf 17622443342032) (lf 8600954434801720) (lf 17622443342032) (lf 17622443342032)) (lf 33881713)) (node (node (lf 10488934797694474) (lf 6133646834028574) (lf 10488934797694474) (lf 10488934797694474)) (node (lf 28104297097) (lf 8385168833792008) (lf 28104297097) (lf 28104297097)) (lf 16524007557320) (lf 208177))))) (node (node (node (node (node (lf 5639) (lf 220471) (lf 5639) (lf 5639)) (node (lf 25144679083) (lf 7892865451577374) (lf 25144679083) (lf 25144679083)) (node (lf 31327621769) (lf 8385306272746504) (lf 31327621769) (lf 31327621769)) (lf 16524007018664)) (node (node (lf 11279883) (lf 209261) (lf 11279883) (lf 11279883)) (node (lf 45960847) (lf 8951009304419368) (lf 45960847) (lf 45960847)) (node (lf 13040392777) (lf 6909076073117716) (lf 13040392777) (lf 13040392777)) (lf 15195755089)) (node (node (lf 40185479) (lf 24471694376) (lf 40185479) (lf 40185479)) (node (lf 17068585) (lf 28508203086) (lf 17068585) (lf 17068585)) (node (lf 23374361) (lf 9023989120821286) (lf 23374361) (lf 23374361)) (lf 66973415)) (node (node (lf 10351220965264902) (lf 30117249096) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 17070641) (lf 16246160021542) (lf 17070641) (lf 17070641)) (node (lf 24342023425124) (lf 9023991536740408) (lf 24342023425124) (lf 24342023425124)) (lf 66145))) (node (node (node (lf 18106885) (lf 211273) (lf 18106885) (lf 18106885)) (node (lf 8200149541) (lf 34132786206) (lf 8200149541) (lf 8200149541)) (node (lf 105037) (lf 8316449356544008) (lf 105037) (lf 105037)) (lf 121453)) (node (node (lf 105093) (lf 217465) (lf 105093) (lf 105093)) (node (lf 5480322201191733288) (lf 8457054238831660) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32405562057) (lf 8174478674646052) (lf 32405562057) (lf 32405562057)) (lf 6633810030940430384)) (node (node (lf 24870465161) (lf 27425544236) (lf 24870465161) (lf 24870465161)) (node (lf 11056284680606746) (lf 7895892329801782) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 63051) (lf 7331291494119466) (lf 63051) (lf 63051)) (lf 13237448400220216)) (node (node (lf 7663276583) (lf 21246262296) (lf 7663276583) (lf 7663276583)) (node (lf 100933) (lf 14525088692272) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 8601229849581628) (lf 30722597) (lf 30722597)) (lf 199939))) (node (node (node (lf 10231303) (lf 212309) (lf 10231303) (lf 10231303)) (node (lf 49633957) (lf 7895476791712798) (lf 49633957) (lf 49633957)) (node (lf 58041037) (lf 8314938333350926) (lf 58041037) (lf 58041037)) (lf 122479)) (node (node (lf 14177456166022) (lf 219519) (lf 14177456166022) (lf 14177456166022)) (node (lf 16518490709164) (lf 7894516866514990) (lf 16518490709164) (lf 16518490709164)) (node (lf 6128983214411523092) (lf 8316178236731428) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34557252305)) (node (node (lf 41760395) (lf 93238) (lf 41760395) (lf 41760395)) (node (lf 50690733) (lf 7895344989902920) (lf 50690733) (lf 50690733)) (node (lf 113245) (lf 8316179847344176) (lf 113245) (lf 113245)) (lf 33876541)) (node (node (lf 23800925861) (lf 7470927055968280) (lf 23800925861) (lf 23800925861)) (node (lf 27038279) (lf 16246165788732) (lf 27038279) (lf 27038279)) (lf 27577927) (lf 206101))) (node (node (node (lf 9293627404848132) (lf 215393) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 23802500775) (lf 27692932136) (lf 23802500775) (lf 23802500775)) (node (lf 28105870991) (lf 8316450161850382) (lf 28105870991) (lf 28105870991)) (lf 34288819919)) (node (node (lf 18977855382532) (lf 34131213336) (lf 18977855382532) (lf 18977855382532)) (node (lf 10915271776422934) (lf 34140126266) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 111303) (lf 6626366559638566) (lf 111303) (lf 111303)) (lf 125557)) (node (node (lf 84517) (lf 34139077686) (lf 84517) (lf 84517)) (node (lf 66942639) (lf 14522665423892) (lf 66942639) (lf 66942639)) (node (lf 48671) (lf 9023990462998576) (lf 48671) (lf 48671)) (lf 67501815)) (node (node (lf 24876765833) (lf 7190826466705432) (lf 24876765833) (lf 24876765833)) (node (lf 5912387943877872708) (lf 6483700898339848) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 29676105) (lf 208167)))) (node (node (node (node (lf 71301) (lf 203069) (lf 71301) (lf 71301)) (node (lf 12805221734026) (lf 6767377853209630) (lf 12805221734026) (lf 12805221734026)) (node (lf 8177644761352328) (lf 8315212405953544) (lf 8177644761352328) (lf 8177644761352328)) (lf 29152811)) (node (node (lf 73355) (lf 205711) (lf 73355) (lf 73355)) (node (lf 8385998717799566) (lf 23398997036) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 11829656495364168) (lf 9020138414176276) (lf 11829656495364168) (lf 11829656495364168)) (lf 15195742769)) (node (node (lf 41758343) (lf 27424495656) (lf 41758343) (lf 41758343)) (node (lf 25952612009) (lf 32267886676) (lf 25952612009) (lf 25952612009)) (node (lf 45641) (lf 8174891796815914) (lf 45641) (lf 45641)) (lf 31255145)) (node (node (lf 23532490375) (lf 30118297676) (lf 23532490375) (lf 23532490375)) (node (lf 33849905) (lf 14524550246442) (lf 33849905) (lf 33849905)) (node (lf 120551) (lf 8598481070491708) (lf 120551) (lf 120551)) (lf 33874529))) (node (node (node (lf 51712645) (lf 209227) (lf 51712645) (lf 51712645)) (node (lf 10562741395806762) (lf 7049677465744414) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 5984586550283113540) (lf 8319473013542920) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 28613165)) (node (node (lf 10615537167) (lf 201607) (lf 10615537167) (lf 10615537167)) (node (lf 10703754299201576) (lf 8459665578967084) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 16522794081480) (lf 9018903611069476) (lf 16522794081480) (lf 16522794081480)) (lf 32409246385)) (node (node (lf 12664958429320) (lf 32257400876) (lf 12664958429320) (lf 12664958429320)) (node (lf 49112747) (lf 7261199774810170) (lf 49112747) (lf 49112747)) (node (lf 113355) (lf 8597928898754602) (lf 113355) (lf 113355)) (lf 65147)) (node (node (lf 14107824679) (lf 6133646028722200) (lf 14107824679) (lf 14107824679)) (node (lf 11406619798702596) (lf 15971284734000) (lf 11406619798702596) (lf 11406619798702596)) (node (lf 61196997) (lf 9023992073611324) (lf 61196997) (lf 61196997)) (lf 209815))) (node (node (node (lf 39654023) (lf 221525) (lf 39654023) (lf 39654023)) (node (lf 89647) (lf 8951420279105566) (lf 89647) (lf 89647)) (node (lf 62241485) (lf 6486038165872654) (lf 62241485) (lf 62241485)) (lf 17075330607)) (node (node (lf 7259959083209862) (lf 23125317656) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 21043475932690) (lf 8459665847402542) (lf 21043475932690) (lf 21043475932690)) (node (lf 32939281045) (lf 8316453114640420) (lf 32939281045) (lf 32939281045)) (lf 9023792654438608)) (node (node (lf 96917) (lf 104524) (lf 96917) (lf 96917)) (node (lf 50689695) (lf 8952251086848076) (lf 50689695) (lf 50689695)) (node (lf 24422989) (lf 7331292299425840) (lf 24422989) (lf 24422989)) (lf 13378873891805244)) (node (node (lf 24876765863) (lf 25004373016) (lf 24876765863) (lf 24876765863)) (node (lf 52792967) (lf 16795921606716) (lf 52792967) (lf 52792967)) (lf 27037223) (lf 210207))) (node (node (node (lf 22722974343) (lf 200035) (lf 22722974343) (lf 22722974343)) (node (lf 46489255) (lf 34135407656) (lf 46489255) (lf 46489255)) (node (lf 8389164252632262) (lf 8319473818849294) (lf 8389164252632262) (lf 8389164252632262)) (lf 8953355324476622)) (node (node (lf 40184453) (lf 24469072926) (lf 40184453) (lf 40184453)) (node (lf 64844471) (lf 28504533056) (lf 64844471) (lf 64844471)) (node (lf 126675) (lf 8175441015762982) (lf 126675) (lf 126675)) (lf 64349412)) (node (node (lf 20079519484420) (lf 30113579066) (lf 20079519484420) (lf 20079519484420)) (node (lf 66940575) (lf 14523474927652) (lf 66940575) (lf 66940575)) (node (lf 114335) (lf 8175718309591096) (lf 114335) (lf 114335)) (lf 66973423)) (node (node (lf 6486041818646664) (lf 8950594840072216) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 28104298181) (lf 5851894024521736) (lf 28104298181) (lf 28104298181)) (lf 32407670473) (lf 207147)))) (node (node (node (node (lf 75403) (lf 217409) (lf 75403) (lf 75403)) (node (lf 16105367754378) (lf 25005945886) (lf 16105367754378) (lf 16105367754378)) (node (lf 20223499) (lf 6627324605788168) (lf 20223499) (lf 20223499)) (lf 62248651)) (node (node (lf 40705675) (lf 215409) (lf 40705675) (lf 40705675)) (node (lf 8737021481) (lf 26888671276) (lf 8737021481) (lf 8737021481)) (node (lf 30253883085) (lf 6485353923890212) (lf 30253883085) (lf 30253883085)) (lf 17343765041)) (node (node (lf 7656975893) (lf 32256352296) (lf 7656975893) (lf 7656975893)) (node (lf 25818393768) (lf 34154282096) (lf 25818393768) (lf 25818393768)) (node (lf 56994457) (lf 9019316733239338) (lf 56994457) (lf 56994457)) (lf 33876585)) (node (node (lf 15828877659782) (lf 32266313806) (lf 15828877659782) (lf 15828877659782)) (node (lf 67470013) (lf 14527771484202) (lf 67470013) (lf 67470013)) (node (lf 117349) (lf 8388199470112828) (lf 117349) (lf 117349)) (lf 34560926401))) (node (node (node (lf 43330181) (lf 218445) (lf 43330181) (lf 43330181)) (node (lf 45438629) (lf 7050089782607902) (lf 45438629) (lf 45438629)) (node (lf 11688645606021700) (lf 9023435338471432) (lf 11688645606021700) (lf 11688645606021700)) (lf 32408718029)) (node (node (lf 9505146765057542) (lf 215421) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 32392961705) (lf 30110433326) (lf 32392961705) (lf 32392961705)) (node (lf 109267) (lf 8174890991509540) (lf 109267) (lf 109267)) (lf 34557255345)) (node (node (lf 14868143221896) (lf 25010140206) (lf 14868143221896) (lf 14868143221896)) (node (lf 8809037429298330) (lf 8458842824288314) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114331) (lf 8319477576945706) (lf 114331) (lf 114331)) (lf 66975475)) (node (node (lf 14105727525) (lf 7048439709847576) (lf 14105727525) (lf 14105727525)) (node (lf 30791801541) (lf 17620552187952) (lf 30791801541) (lf 30791801541)) (node (lf 62245541) (lf 8390129521055848) (lf 62245541) (lf 62245541)) (lf 201993))) (node (node (node (lf 43851399) (lf 218455) (lf 43851399) (lf 43851399)) (node (lf 6589009423) (lf 7189591663598632) (lf 6589009423) (lf 6589009423)) (node (lf 6020685853485732934) (lf 8315625528123406) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 6597710796861000782)) (node (node (lf 47000211) (lf 25004373016) (lf 47000211) (lf 47000211)) (node (lf 32529540754) (lf 27696602166) (lf 32529540754) (lf 32529540754)) (node (lf 8600133718083732) (lf 8317827504185380) (lf 8600133718083732) (lf 8600133718083732)) (lf 9023792653377712)) (node (node (lf 10069194215795726) (lf 122992) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 66945719) (lf 28364553770) (lf 66945719) (lf 66945719)) (node (lf 59095757) (lf 8597929704060976) (lf 59095757) (lf 59095757)) (lf 13378873084393532)) (node (node (lf 31321313959) (lf 27688737816) (lf 31321313959) (lf 31321313959)) (node (lf 9816541705) (lf 17622165946428) (lf 9816541705) (lf 9816541705)) (lf 61197991) (lf 202021))) (node (node (node (lf 27017941637) (lf 201065) (lf 27017941637) (lf 27017941637)) (node (lf 62743215) (lf 7894516061208616) (lf 62743215) (lf 62743215)) (node (lf 8389164117101710) (lf 6625951826855956) (lf 8389164117101710) (lf 8389164117101710)) (lf 8953355323415726)) (node (node (lf 14588969297028) (lf 27421874206) (lf 14588969297028) (lf 14588969297028)) (node (lf 64843431) (lf 27701320776) (lf 64843431) (lf 64843431)) (node (lf 126663) (lf 8175715893671974) (lf 126663) (lf 126663)) (lf 64342228)) (node (node (lf 30646816933) (lf 27430787136) (lf 30646816933) (lf 30646816933)) (node (lf 17480565746846) (lf 15971281588260) (lf 17480565746846) (lf 17480565746846)) (node (lf 9022690991124688) (lf 9020143246014520) (lf 9022690991124688) (lf 9022690991124688)) (lf 33881713)) (node (node (lf 8175442375036040) (lf 8458838260885528) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31325523593) (lf 6625950216243208) (lf 31325523593) (lf 31325523593)) (lf 32407669417) (lf 198961)))) (node (node (node (node (lf 9703941) (lf 200005) (lf 9703941) (lf 9703941)) (node (lf 14642600491) (lf 27690310686) (lf 14642600491) (lf 14642600491)) (node (lf 53843595) (lf 9019861925654536) (lf 53843595) (lf 53843595)) (lf 62772907)) (node (node (lf 53302923) (lf 211321) (lf 53302923) (lf 53302923)) (node (lf 15179471401) (lf 32257400876) (lf 15179471401) (lf 15179471401)) (node (lf 32405562063) (lf 6204153822991396) (lf 32405562063) (lf 32405562063)) (lf 17343750705)) (node (node (lf 14955017) (lf 24472742956) (lf 14955017) (lf 14955017)) (node (lf 25818386584) (lf 7261199237939254) (lf 25818386584) (lf 25818386584)) (node (lf 15422343712920) (lf 8316179042037802) (lf 15422343712920) (lf 15422343712920)) (lf 33862201)) (node (node (lf 6587436581) (lf 32271032416) (lf 6587436581) (lf 6587436581)) (node (lf 25953661617) (lf 16795916888106) (lf 25953661617) (lf 25953661617)) (node (lf 27576869) (lf 8389848737566780) (lf 27576869) (lf 27576869)) (lf 34560663744))) (node (node (node (lf 3936775) (lf 203089) (lf 3936775) (lf 3936775)) (node (lf 46488229) (lf 8458014432464926) (lf 46488229) (lf 46488229)) (node (lf 62233291) (lf 6203738553337870) (lf 62233291) (lf 62233291)) (lf 8460567284127916)) (node (node (lf 23529856647) (lf 211867) (lf 23529856647) (lf 23529856647)) (node (lf 32397157037) (lf 7050091930091566) (lf 32397157037) (lf 32397157037)) (node (lf 11967695381) (lf 9019315927932964) (lf 11967695381) (lf 11967695381)) (lf 32408720049)) (node (node (lf 79507) (lf 27694505006) (lf 79507) (lf 79507)) (node (lf 17070637) (lf 8951012525644864) (lf 17070637) (lf 17070637)) (node (lf 128715) (lf 9023439901874218) (lf 128715) (lf 128715)) (lf 65918651)) (node (node (lf 7663276553) (lf 23125317656) (lf 7663276553) (lf 7663276553)) (node (lf 15695473642116) (lf 15350799304764) (lf 15695473642116) (lf 15695473642116)) (node (lf 8601235784829092) (lf 9023997979191400) (lf 8601235784829092) (lf 8601235784829092)) (lf 203023))) (node (node (node (lf 6977933276680327) (lf 218459) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14910510631) (lf 8948810281147432) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853350202382) (lf 6908800389902350) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 34288819947)) (node (node (lf 11415071251) (lf 27688737816) (lf 11415071251) (lf 11415071251)) (node (lf 7664848407) (lf 34139077686) (lf 7664848407) (lf 7664848407)) (node (lf 60999) (lf 8601226628356132) (lf 60999) (lf 60999)) (lf 64875251)) (node (node (lf 17055257) (lf 27428165686) (lf 17055257) (lf 17055257)) (node (lf 49114799) (lf 14522663851022) (lf 49114799) (lf 49114799)) (node (lf 113357) (lf 9023165829271600) (lf 113357) (lf 113357)) (lf 13449243308645470)) (node (node (lf 31319216805) (lf 34131213336) (lf 31319216805) (lf 31319216805)) (node (lf 10890807817) (lf 17623919951980) (lf 10890807817) (lf 10890807817)) (lf 8671741968485542) (lf 197927))) (node (node (node (lf 13766479907972) (lf 199021) (lf 13766479907972) (lf 13766479907972)) (node (lf 32123999911) (lf 8950596987555880) (lf 32123999911) (lf 32123999911)) (node (lf 15187877453) (lf 8385995078131732) (lf 15187877453) (lf 15187877453)) (lf 17343766125)) (node (node (lf 14430743) (lf 34132786206) (lf 14430743) (lf 14430743)) (node (lf 17068599) (lf 34143796296) (lf 17068599) (lf 17068599)) (node (lf 111193) (lf 9020140830095398) (lf 111193) (lf 111193)) (lf 31254071)) (node (node (lf 85543) (lf 34141699136) (lf 85543) (lf 85543)) (node (lf 98881) (lf 17622159654948) (lf 98881) (lf 98881)) (node (lf 17622443339984) (lf 9023166903013432) (lf 17622443339984) (lf 17622443339984)) (lf 33881697)) (node (node (lf 10492234943715371) (lf 22590017566) (lf 10492234943715371) (lf 10492234943715371)) (node (lf 31329718981) (lf 6485350165793800) (lf 31329718981) (lf 31329718981)) (lf 16524007557288) (lf 197939))))) (node (node (node (node (node (lf 9735) (lf 205113) (lf 9735) (lf 9735)) (node (lf 25144153739) (lf 8455815409192990) (lf 25144153739) (lf 25144153739)) (node (lf 31329718921) (lf 6204150064894984) (lf 31329718921) (lf 31329718921)) (lf 120427)) (node (node (lf 19668491) (lf 197999) (lf 19668491) (lf 19668491)) (node (lf 62742183) (lf 7895890450753576) (lf 62742183) (lf 62742183)) (node (lf 15187876425) (lf 7331288541329428) (lf 15187876425) (lf 15187876425)) (lf 15195755057)) (node (node (lf 48050839) (lf 25008567336) (lf 48050839) (lf 48050839)) (node (lf 17068569) (lf 30118821966) (lf 17068569) (lf 17068569)) (node (lf 25473609) (lf 6486041923969066) (lf 25473609) (lf 25473609)) (lf 66973367)) (node (node (lf 10351222039006726) (lf 32264740936) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 17068593) (lf 14523476500522) (lf 17068593) (lf 17068593)) (node (lf 118501) (lf 7331843665856572) (lf 118501) (lf 118501)) (lf 66113))) (node (node (node (lf 70277) (lf 213321) (lf 70277) (lf 70277)) (node (lf 14642600485) (lf 7049402587835422) (lf 14642600485) (lf 14642600485)) (node (lf 14649955909) (lf 8386818101245960) (lf 14649955909) (lf 14649955909)) (lf 29678157)) (node (node (lf 105133) (lf 219513) (lf 105133) (lf 105133)) (node (lf 10703752285149224) (lf 7895341231806508) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 15421268400328) (lf 8315216164049956) (lf 15421268400328) (lf 15421268400328)) (lf 32409246441)) (node (node (lf 24870464137) (lf 27693980716) (lf 24870464137) (lf 24870464137)) (node (lf 49641139) (lf 8458842287417398) (lf 49641139) (lf 49641139)) (node (lf 38427) (lf 8175716430542890) (lf 38427) (lf 38427)) (lf 13238135863423032)) (node (node (lf 6587436553) (lf 7047752515075096) (lf 6587436553) (lf 6587436553)) (node (lf 11428729413) (lf 15349722413104) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 9023442317793340) (lf 26511909) (lf 26511909)) (lf 203659))) (node (node (node (lf 10235399) (lf 214357) (lf 10235399) (lf 10235399)) (node (lf 62216869) (lf 8458426749328414) (lf 62216869) (lf 62216869)) (node (lf 62235341) (lf 6204150870201358) (lf 62235341) (lf 62235341)) (lf 15195756111)) (node (node (lf 14179603649670) (lf 221567) (lf 14179603649670) (lf 14179603649670)) (node (lf 16518490709160) (lf 8457466824130606) (lf 16518490709160) (lf 16518490709160)) (node (lf 6128982939130169364) (lf 6909078220601380) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 34557252273)) (node (node (lf 49102491) (lf 95290) (lf 49102491) (lf 49102491)) (node (lf 25819444396) (lf 8458294947518536) (lf 25819444396) (lf 25819444396)) (node (lf 25475669) (lf 8597654826151984) (lf 25475669) (lf 25475669)) (lf 33872445)) (node (node (lf 24874667685) (lf 8456089481795608) (lf 24874667685) (lf 24874667685)) (node (lf 19172871) (lf 16243057802812) (lf 19172871) (lf 19172871)) (lf 27577895) (lf 211225))) (node (node (node (lf 4758337233296296964) (lf 218465) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 46489259) (lf 28498241576) (lf 46489259) (lf 46489259)) (node (lf 32132931215) (lf 8386818906552334) (lf 32132931215) (lf 32132931215)) (lf 34288819887)) (node (node (lf 18977856170500) (lf 22590017566) (lf 18977856170500) (lf 18977856170500)) (node (lf 48590515) (lf 26893914176) (lf 48590515) (lf 48590515)) (node (lf 126681) (lf 6626778876502054) (lf 126681) (lf 126681)) (lf 60019)) (node (node (lf 20072003291652) (lf 26892341306) (lf 20072003291652) (lf 20072003291652)) (node (lf 66942623) (lf 14523470733332) (lf 66942623) (lf 66942623)) (node (lf 115423) (lf 9020142440708146) (lf 115423) (lf 115423)) (lf 67501807)) (node (node (lf 31321318057) (lf 8457463871340568) (lf 31321318057) (lf 31321318057)) (node (lf 5911824443228325896) (lf 6624438387743752) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 29676073) (lf 197931)))) (node (node (node (node (lf 75397) (lf 209815) (lf 75397) (lf 75397)) (node (lf 16105367754923) (lf 7048852832017438) (lf 16105367754923) (lf 16105367754923)) (node (lf 8177645701663880) (lf 6626774849970184) (lf 8177645701663880) (lf 8177645701663880)) (lf 28087851)) (node (node (lf 79499) (lf 209263) (lf 79499) (lf 79499)) (node (lf 90673) (lf 7048854711065644) (lf 90673) (lf 90673)) (node (lf 11829658509417544) (lf 8601224480872468) (lf 11829658509417544) (lf 11829658509417544)) (lf 17343765097)) (node (node (lf 48053911) (lf 27692932136) (lf 48053911) (lf 48053911)) (node (lf 25952611993) (lf 34146942036) (lf 25952611993) (lf 25952611993)) (node (lf 45593) (lf 8315629286219818) (lf 45593) (lf 45593)) (lf 33877609)) (node (node (lf 24606232199) (lf 32265789516) (lf 24606232199) (lf 24606232199)) (node (lf 11267803901358128) (lf 14525087119402) (lf 11267803901358128) (lf 11267803901358128)) (node (lf 124647) (lf 9020693538703420) (lf 124647) (lf 124647)) (lf 33874497))) (node (node (node (lf 76421) (lf 211277) (lf 76421) (lf 76421)) (node (lf 23801976485) (lf 7190414955148318) (lf 23801976485) (lf 23801976485)) (node (lf 11687544482993220) (lf 8389841758244872) (lf 11687544482993220) (lf 11687544482993220)) (lf 6561189211801688108)) (node (node (lf 9502945590383622) (lf 211325) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 23802501801) (lf 8953346303516716) (lf 23802501801) (lf 23802501801)) (node (lf 16522794080456) (lf 6486041118662692) (lf 16522794080456) (lf 16522794080456)) (lf 34557255401)) (node (node (lf 14863981684872) (lf 34136456236) (lf 14863981684872) (lf 14863981684872)) (node (lf 65894067) (lf 8950599403475002) (lf 65894067) (lf 65894067)) (node (lf 128733) (lf 9020141366966314) (lf 128733) (lf 128733)) (lf 63035)) (node (node (lf 14103629321) (lf 22588444696) (lf 14103629321) (lf 14103629321)) (node (lf 28642218693) (lf 16246162642992) (lf 28642218693) (lf 28642218693)) (node (lf 61196965) (lf 8600956045414468) (lf 61196965) (lf 61196965)) (lf 222127))) (node (node (node (lf 43848327) (lf 210263) (lf 43848327) (lf 43848327)) (node (lf 6589011495) (lf 8952244912832542) (lf 6589011495) (lf 6589011495)) (node (lf 8318658068976836) (lf 6626775655276558) (lf 8318658068976836) (lf 8318658068976836)) (lf 15195741743)) (node (node (lf 75283) (lf 23393754136) (lf 75283) (lf 75283)) (node (lf 25012299410) (lf 8952247060316206) (lf 25012299410) (lf 25012299410)) (node (lf 8600134121530564) (lf 8386821859342372) (lf 8600134121530564) (lf 8600134121530564)) (lf 9023792654438576)) (node (node (lf 113301) (lf 105550) (lf 113301) (lf 113301)) (node (lf 66945723) (lf 8952252160589908) (lf 66945723) (lf 66945723)) (node (lf 47701) (lf 8175717235849264) (lf 47701) (lf 47701)) (lf 13378873891797052)) (node (node (lf 23800925833) (lf 25809682456) (lf 23800925833) (lf 23800925833)) (node (lf 54365831) (lf 17617452574268) (lf 54365831) (lf 54365831)) (lf 62771943) (lf 215327))) (node (node (node (lf 27017941639) (lf 202083) (lf 27017941639) (lf 27017941639)) (node (lf 23802498703) (lf 7893828866436136) (lf 23802498703) (lf 23802498703)) (node (lf 7825252091006094) (lf 8600948797657102) (lf 7825252091006094) (lf 7825252091006094)) (lf 8953355324476590)) (node (node (lf 55915157) (lf 25005945886) (lf 55915157) (lf 55915157)) (node (lf 24878337687) (lf 30115151936) (lf 24878337687) (lf 24878337687)) (node (lf 108183) (lf 8316178505166886) (lf 108183) (lf 108183)) (lf 64349396)) (node (node (lf 20079520532996) (lf 32261070906) (lf 20079520532996) (lf 20079520532996)) (node (lf 66936479) (lf 15348108648484) (lf 66936479) (lf 66936479)) (node (lf 115297) (lf 8316455798995000) (lf 115297) (lf 115297)) (lf 9024756340350174)) (node (node (lf 8175442375036068) (lf 8458288505067544) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31325523653) (lf 5992631513925640) (lf 31325523653) (lf 31325523653)) (lf 32407670441) (lf 208171)))) (node (node (node (node (lf 19632032900) (lf 220481) (lf 19632032900) (lf 19632032900)) (node (lf 88621) (lf 25811255326) (lf 88621) (lf 88621)) (node (lf 11618137542792714) (lf 8175436989231112) (lf 11618137542792714) (lf 11618137542792714)) (lf 62248619)) (node (node (lf 44899979) (lf 216433) (lf 44899979) (lf 44899979)) (node (lf 15179472425) (lf 27425544236) (lf 15179472425) (lf 15179472425)) (node (lf 32401366733) (lf 6626091413294116) (lf 32401366733) (lf 32401366733)) (lf 15195218481)) (node (node (lf 6564361) (lf 34135407656) (lf 6564361) (lf 6564361)) (node (lf 25818393752) (lf 7190418176373814) (lf 25818393752) (lf 25818393752)) (node (lf 59093705) (lf 6626916852327466) (lf 59093705) (lf 59093705)) (lf 33876537)) (node (node (lf 15829951401606) (lf 34145369166) (lf 15829951401606) (lf 15829951401606)) (node (lf 50688689) (lf 15971283161130) (lf 50688689) (lf 50688689)) (node (lf 28627557) (lf 8599305704218684) (lf 28627557) (lf 28627557)) (lf 34560918209))) (node (node (node (lf 51718789) (lf 210255) (lf 51718789) (lf 51718789)) (node (lf 31855040165) (lf 7190827272011806) (lf 31855040165) (lf 31855040165)) (node (lf 28105348805) (lf 9023985094289416) (lf 28105348805) (lf 28105348805)) (lf 32408717997)) (node (node (lf 23529856651) (lf 217469) (lf 23529856651) (lf 23529856651)) (node (lf 32397157039) (lf 32257925166) (lf 32397157039) (lf 32397157039)) (node (lf 124627) (lf 8315628480913444) (lf 124627) (lf 124627)) (lf 32409232049)) (node (node (lf 14868143220872) (lf 25815449646) (lf 14868143220872) (lf 14868143220872)) (node (lf 96829) (lf 8953348182564922) (lf 96829) (lf 96829)) (node (lf 108235) (lf 8600952555753514) (lf 108235) (lf 108235)) (lf 66975467)) (node (node (lf 7661177353) (lf 7259545943953432) (lf 7661177353) (lf 7661177353)) (node (lf 28642216581) (lf 17622162800688) (lf 28642216581) (lf 28642216581)) (node (lf 64342725) (lf 8601235755161704) (lf 64342725) (lf 64342725)) (lf 206089))) (node (node (node (lf 52240007) (lf 210267) (lf 52240007) (lf 52240007)) (node (lf 14911036967) (lf 7259960408300584) (lf 14911036967) (lf 14911036967)) (node (lf 6020121941324106766) (lf 8385994272825358) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 6597710796861000750)) (node (node (lf 47001235) (lf 25809682456) (lf 47001235) (lf 47001235)) (node (lf 16655125669522) (lf 28501911606) (lf 16655125669522) (lf 16655125669522)) (node (lf 48729) (lf 9021514951204900) (lf 48729) (lf 48729)) (lf 9023792384942256)) (node (node (lf 41760399) (lf 130174) (lf 41760399) (lf 41760399)) (node (lf 50683551) (lf 14522662278152) (lf 50683551) (lf 50683551)) (node (lf 115421) (lf 9020142172272688) (lf 115421) (lf 115421)) (lf 130687)) (node (node (lf 31317118601) (lf 28494047256) (lf 31317118601) (lf 31317118601)) (node (lf 14114132551) (lf 17618526316100) (lf 14114132551) (lf 14114132551)) (lf 62770855) (lf 204069))) (node (node (node (lf 27022144137) (lf 202089) (lf 27022144137) (lf 27022144137)) (node (lf 32124526223) (lf 8457466018824232) (lf 32124526223) (lf 32124526223)) (node (lf 107089) (lf 6626776460582932) (lf 107089) (lf 107089)) (lf 8953285932850350)) (node (node (lf 77335) (lf 27690310686) (lf 77335) (lf 77335)) (node (lf 8668024526163094) (lf 28506630216) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 102039) (lf 8316453383075878) (lf 102039) (lf 102039)) (lf 126583)) (node (node (lf 15691170269828) (lf 27699223616) (lf 15691170269828) (lf 15691170269828)) (node (lf 17480565742750) (lf 16246159497252) (lf 17480565742750) (lf 17480565742750)) (node (lf 15491736383696) (lf 8598480533620792) (lf 15491736383696) (lf 15491736383696)) (lf 33881697)) (node (node (lf 8175442375035016) (lf 8951419473799192) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 29180138181) (lf 8174062599686152) (lf 29180138181) (lf 29180138181)) (lf 31332864681) (lf 201009)))) (node (node (node (node (lf 18092549) (lf 202053) (lf 18092549) (lf 18092549)) (node (lf 8199099941) (lf 28495620126) (lf 8199099941) (lf 8199099941)) (node (lf 61710027) (lf 6909074462504968) (lf 61710027) (lf 61710027)) (lf 65918635)) (node (node (lf 88715) (lf 213369) (lf 88715) (lf 88715)) (node (lf 15183667757) (lf 34136456236) (lf 15183667757) (lf 15183667757)) (node (lf 30253882057) (lf 6485628801799204) (lf 30253882057) (lf 30253882057)) (lf 6633810031209926736)) (node (node (lf 5047131659050690568) (lf 25009615916) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 95803) (lf 8950598866604086) (lf 95803) (lf 95803)) (node (lf 48733) (lf 8597654020845610) (lf 48733) (lf 48733)) (lf 13238135866576984)) (node (node (lf 7661178405) (lf 34150087776) (lf 7661178405) (lf 7661178405)) (node (lf 34544646841) (lf 17620550615082) (lf 34544646841) (lf 34544646841)) (node (lf 28625477) (lf 8600954971672636) (lf 28625477) (lf 28625477)) (lf 34560655552))) (node (node (node (lf 6033927) (lf 206161) (lf 6033927) (lf 6033927)) (node (lf 31856089765) (lf 8950595645378590) (lf 31856089765) (lf 31856089765)) (node (lf 29717011141) (lf 6625951021549582) (lf 29717011141) (lf 29717011141)) (lf 16524545464492)) (node (node (lf 27824823943) (lf 213375) (lf 27824823943) (lf 27824823943)) (node (lf 32397157033) (lf 7190829419495470) (lf 32397157033) (lf 32397157033)) (node (lf 15725791765) (lf 6626916047021092) (lf 15725791765) (lf 15725791765)) (lf 34557254353)) (node (node (lf 79499) (lf 30110433326) (lf 79499) (lf 79499)) (node (lf 21723960603692) (lf 8459668263321664) (lf 21723960603692) (lf 21723960603692)) (node (lf 104091) (lf 9023989657692202) (lf 104091) (lf 104091)) (lf 17488499299514)) (node (node (lf 14107828777) (lf 6556133374842904) (lf 14107828777) (lf 14107828777)) (node (lf 15696547383940) (lf 15971287879740) (lf 15696547383940) (lf 15696547383940)) (node (lf 118375) (lf 8601373730987116) (lf 118375) (lf 118375)) (lf 206095))) (node (node (node (lf 70153) (lf 207763) (lf 70153) (lf 70153)) (node (lf 14910510607) (lf 25008567336) (lf 14910510607) (lf 14910510607)) (node (lf 28105873095) (lf 9019862730960910) (lf 28105873095) (lf 28105873095)) (lf 32409245391)) (node (node (lf 11415071237) (lf 28494047256) (lf 11415071237) (lf 11415071237)) (node (lf 15986880039) (lf 28502960186) (lf 15986880039) (lf 15986880039)) (node (lf 6165082517612825622) (lf 9023439096567844) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 65923827)) (node (node (lf 25443865) (lf 27696602166) (lf 25443865) (lf 25443865)) (node (lf 49114783) (lf 14523469160462) (lf 49114783) (lf 49114783)) (node (lf 49759) (lf 8601228238968880) (lf 49759) (lf 49759)) (lf 13449243307596894)) (node (node (lf 24874666633) (lf 7893826718952472) (lf 24874666633) (lf 24874666633)) (node (lf 14116229701) (lf 17624968783955) (lf 14116229701) (lf 14116229701)) (lf 119401) (lf 200999))) (node (node (node (lf 13766483841670) (lf 200045) (lf 13766483841670) (lf 13766483841670)) (node (lf 45962895) (lf 7895340694935592) (lf 45962895) (lf 45962895)) (node (lf 13040393801) (lf 8597101312237588) (lf 13040393801) (lf 13040393801)) (lf 15195757137)) (node (node (lf 14433815) (lf 23129511976) (lf 14433815) (lf 14433815)) (node (lf 7664849433) (lf 28507678796) (lf 7664849433) (lf 7664849433)) (node (lf 25473621) (lf 8319477040074790) (lf 25473621) (lf 25473621)) (lf 33353271)) (node (node (lf 7394316839) (lf 27432884296) (lf 7394316839) (lf 7394316839)) (node (lf 8740172337) (lf 14522670142502) (lf 8740172337) (lf 8740172337)) (node (lf 52837) (lf 8601229312710712) (lf 52837) (lf 52837)) (lf 33881665)) (node (node (lf 10492233332577802) (lf 6766965536346142) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 31325522569) (lf 6626087655197704) (lf 31325522569) (lf 31325522569)) (lf 8460291869348008) (lf 210231))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79dc8ce064508b262908a4259166434913e45f917238f8eb233d8e9579cdbb644f5e6f37c9dcd708c96a7085e6b4599015799c9661d38981798ce5a7805e5f01381513ffd17a3ff5e1b2ab82762b6820628c9bd62bc872a1cc9e1a0a85e072ad9e05796de0a44e509f45e909e26f5e573808e0a2c95c1f25a9c1d40ccace2528a2e2ba502f40c902d794c66e06d82a1793d18641dd13241d5e4b2868bca3935e4728389162b95e4325b8a8578fcbaa2ff5e3b6e4802d78dcaaa2518ae9755c96a755500345190013e4d1463e45e3333288d939ace6e39a8b25371c96e39a8dc578bc4be6a949a725a89a5267c75e2675e2b2d48c75789c96a26750cf43490cd040c79a27d40ff03f80160405e2339786723a75e1f32e8cc22c95e1b09a811a0259df9785caae0a8500b40c9009784ddde4225e0f30b8421782d17a45d5e0707782a1780cac637f8eb577fcdfe7735dfb07681d200b5df71e4881d77cd166458508f4238e9e451916977bc7d677ad08a413d1664135de7451908d773cac63968ef27738eb6778d162777d16645f5ddb0818261775cb9e3b75dd343390d24535dcf3bc9dcb3968e9d321cace3215dc701282d5770ca262ad89a176fcab21d789a176ec122700c4fa7005db70328fbb3ee91563d85db32ed8bb227d5daf30e8cdd740cbb67405dab2c69da70278329768cb522fe5d9f2d58bf9766c42e31d5d972c78dd9764cb223765d8f16c8629742cc2e0489d09728dca23e95d772ea9d75762c1362a15d8730b841d760cb162fe5d7f30e841d75ecb2231d5d7702a833175ccd7a2d48baa0e88bf975bc1221065d6b3b38f39759cc1a12f810a0ff5d4f1378baa0e89ca53f4c08a12d8fd20c28afe2c182d27539d5d3f4cfba3ef91564568fa23f482d22c09d5d758c1aa1675d5f04284b60ff5d5b35a87361635d572a989a5752c12e7525d530488151753dc2e3e8504342f9041752c4d21085d472d48c71750dc923e85d3f21e889a2a15d3b2d88dd974dcb563765d3304b842974bc72e139858d74ac4621095d271e6802d748c97e1d54fab3f591363ea82dd747d1363ea82d1746cb1a2c8833200985ad745c02200a83322c785ad744cc3a1968429743cb4a0b4551b1459519742c4761095d0728989f5740c0b60cb499b01b899973fc11a0615cfb3fc90ef44d90ed6e7cbae02a9b9d73dc30a00283fd73cc9be391909e45e913973bcfd63d38f9973acb223375ce713d80aa1088b1a0cc5ce32d79c45737cb9e3579cb1736cfba4558fea1514f4b3d2801171ecc3a04b850671e5cd701a8b7211a82f5734c6fa18b42b30ac8185733cc3e2a15ccb44d9101731c42e7115cc322587813fecb4625f87593e5d1563fe4f5f3d78f9572fcb5e0bc5cbb2da82f172dc0b627d5cb33b38cdd72bdca243f5cab018848a0b95ca702a8329728d15a3fb5c9f04b8ce9726c3220c980222c68429725cb720ba510b04884253d6cf5a4425c934558fb9723c46a7145c8b10b9c51721c0722dd82f1720cb7201882f171fcb9e2fe4fc336c8de13d3cf4e3f050e32c28f5a4385c7b11a842171dcc160fe5c7331c9c6f3098c2a2a14fcf3ee91563fa4f473f38f4671acfea1535c672dc8dc20bd801e1695c634568fd1715c38a7155c270e284ca71782ee2c38b127095c5f005801a0ca9c5b2c68421715c47a714c0620b95c4f2dc9c45712cb7211e9c4701882f5710c3ba70c5c3f139858970ec0722dd877970dc0722dd877d3e2cc2e1094f533d48f8970ccb5e0ba5c2f4558fcd70acb6a0bd5c270ca80221085c232899c1f2ad89a5706d13640f5c1701c8b760bb5c134409c0f44d8fa9702cb4201082dd701cc2e32050df3d390de2c25c0330e84216ffcc5e6fbcfce45590f9321caa62888aed124c49231fcc7e2c48c853e6c08a12d8309065d17a3e6419306480220655b7f6df9bee24388f24ca5b7f6fb930e23e93014d8c60a17e860e4d85b776df9b756fecf066fdcee63c396856fcc27a0a085a96dfdb7e6db8cfa6de5b776df9b756fbd3164c789024bf5b870208b8e0c25b7f6df8d1e33d9b856dfdb7e3419b816fac9c6270827e6f9c13a2a1547b2d58dd5409d1424519025302cc0a5008bce51e5be3452905744c90556f7d4322f29445302cbd22f2940d301cc0a2c38c056f6cd961635bd709d82b56eacad26ea575730e8ce15d4d7565d489f5191cc3e1084643191864268c5bd319a8e7739e8e762c948232e3830d205c8222728815266c99a2db87816f3cb760bd4c3330d8c322a15bcb20f8a8630c88e96f1ca360995bc309e827e00b5bbf28d82696eed0c66edd166422485f209885d6eccad627d8ed22a15baf2b4879220c89262375bab1e488e56e9cace24f8aaa2ba4ceb30e8429339ccea2c68ce51bbce0e1bb426f10684220a08c3e3108a85096c26e27482596e8cb823068cb16e7c5120cc5b9b2d58bf56e5ca1e1818e4528fcd0a33f9b3526bc96626b8a3e2625b9304781262a15b8f2c4806a0bd5b8b06a85a5) (ReplayFast.packedGroup 6 0x2b68ad61bd605737ca055824c1b617c92ae4a88df281760772f295ed81cc69e81c861a17ca075823c74e261608b7b19dc981dc1b681da0872a792a181dd2a2281a08637ca075821ca06815a075820d61650f82be4eb607f3969ede3ad607b3919dd37748ae5595cdf237d965581dcdd27e260731a7a04d217c74e217606f04284a20fd606b24e8af5819c47678360631cf9ea9402d00a463605f2818dd22a79f89816c05e07a605737d95b9814c9462bd604f3b992ad7baca827ba604b1c882a1811db96810de5a777603f7188fed80ec0ee188820e6ef47671d981e677060373d68c5d45dd1764305413181941180ccdd2391602f2ea833180ac01a03d602704b802d739c12e73960233618ae9807c122108601b0279ed9805c7a6392601319b8e9d803ce6a3b7600b3088b25801c4e233860031848bce3945fff0b79ffb4118fb57fdca327fb5ff32d987790a2c28a05c82b57fbcaae7aa5feb2609f1621a485f2a6885e7c589817f9d06a4625fe3397901d453d05a4535fdf26f9181765cb567659b997f6cdbe3765fd708280f97f4c7922365fcf036820a0975fcb09c88264075fc727389f20975fc301987757efc0667eecb6e1df51671e191657edc16e05e802d7eccaba6f082a17ebcb761e05fab0819bd57e9ca560a85fa327c82697e7c20609a5f9b0829ef57e5c09e0f75f931d28dca7895f8f25a8a86268806621d9f4d7d0cb0e7d05def1d38a9a77b89857e2de8a2625f8701987797e0dec63a55f7f22a9e4e3ac5f7b05f9bd57ddc11a0545f3724d9f357dcca2e2bb5f6f2188a4a3a55f6b01680f57d9c09603d5f633c18e5a7d6cdf27d65f130a08e727c4410302981017d7cc9a3ae5f5b3258eb17d5c89e019877d7d4ca4a3ac5f4f6e4815144dca2244d5f4b20f8cbe23650bf3048b2e2f58c5e42f90e97d1de027969b957d0cb1e37547d71f59f3f77a89817cec04e054802203d48d730c88d62115eaf1819ead7cdc7922375f33050802d7cbc78622b5f2b01687757c9cb6231d5f2320d8a85085c2220855f1f3968e956eedbba2605f1b2169f1741990917c4cede2308a85413c7ca41388597c3c21200b5f0b37c9f073968eb57c0c2b60a386e57bfcb6e1de4deb20c88d9377cdea2c58ddd7becaae2bb5ebb0b59ca21565e9b2ce82d57a5ca8e3c28dd22b99bba2625e9308481b178cd09e4215d5b6ed89856f3ce663ad5bcb2d6877945ed17a38f5b873c28dd26e5517b26e87c9459c82622a515b01b87791dccb5a1dc5157014805a2685147088914302889f544dcaa62ba4217085802d44cca967ae511f3bd9e95446cdfe7a4508b3bd9089443cad26f250ff0189bcd43dc93678c453714d9e99436cb4e77150d713a9d59434c35e6e1498f259898d22bcac222b498b2598989260c9662604ae72af8ae53adcac63ad42ab2b282a93aecac63ae4eb32b18eb122ecac222e48b72b088b522acac222a48b32b088b142ad0d242a505b43490593dad1363da50af45690ad3d2d15a3d2503b45690393e9d15a3e950bf45690fd419d13241949bf45189bd429d14645050a345990a1418d1664184fe34598fe1407d17a429501345e901120bd01e20b50bb407911d42dd01e43d50834079081411d01e411507f42f907d3dfd0be3df4f6f42f8f6d403d11a4034f874468f852c2d1562c250b3455910d3ddd1563dd4b0b4358b0942bd0da2c24a5342d8a5142ad0ba29450a742b8a51428d0b229449bf42989bd416d0aa26f4f5742889bd20bd05a20b40133d58011791cabe791499f2898ab22674ebf2b18ebd6e5cdf66e55dd72b59dd5770c96a7704ffb0118ff96f5cada6f541b325c81b12bdcace2bd4aef2b38aed2bacace2ba49ab25a89a9268c96a26848df2b488dd2becace2be48e32b488e1236cad223648e72b488e523acad223a4edf2b58edd0adcada0ad493f28b893d371ce023715c271179c256e9ca2e6e95ef700b9dfa080825d7bccaae2bccace28b8af17bbcaae2b38a2e2528aed7baca5e0a85ee71e589f57b8c02607a5edf7968e457b6c04e03c5ed72d58dd62c78bf97b4c1fa1725dd73829dd57b3c9f20985ecb2b4879227d5ccb1fa89f524fcace24f503f732903d41ad0d241a5ec7425917178dcace78d504f413906124fcaaa24f8aed7aeca123c29eb97b0c60237d8e457afd1623a75ebb7a18e9d7add13e38f5027409871d414d1464145eb3393913a45dd17a2b191763ad5ddf3999e01405ddde4055eaf37d8e4d261c9662615eab2b38af17a9c7861f4512b352914245191297a8c25a097820e18a5e331e49e317a7c9ee09750974349095602cace28c8af15fdd85e5fd8346602506f45e906d7a6c5424965e972b18df23268d463af9dbf7829121267c96a26759d325a9dbd44bd13244b59c7671988212f99d17a4c2fe1724fe744c8fe57a1ce46458de864585e8f77c90217a2de72391508b2a790897a1d16644f508b3968df22598a0637490897a0c1de79fc20e28a826179ec9663748989)) (q (ReplayFast.packedGroup 6 0x3ac612f28c826184acc2231c5f0b3b99f09849c7fe2d6805a1df612328388fe2b9611f28399db2a58ae526cd186462907643388aa26c8ae5661c12210a59330168b5a1ff877960bc4d6108580307789a15fbd80266199320d597ed600d82e0cf836e600582f60b834267661171e88bf5843d4d62f294c581ce072693999610c9a9d81ce07210d844a652607365a843e686604b30ea01d7faccca2538dad774ca122449dd17c3c3460d49961791cd4e7685dd33c6a0794b6d2da46a82be477513b00486313e4c10e18c4f8f65599ba10e9975393c4d675f4a177748e4d265c0e6036802d1ecc3b60b9476f2da82e91d7caa62889ea908fcba2385421b471891246d410f7fa810e83ca071043c61a4a29f0e475810e84590c1043e0f24a987b2285801208f875e4a5a0f24a98a96004876a1db82762b68ab683c92a625a85f22b99e4623b88fe4aa929e15f88322a1810e0869bd61cc8896841421b27b8212086a10e237410f37d8bbe2f78e4e39d8e6a44e810e4a3423f83c92a6285823e3e4929908fc1fa3e380121ec899609d8ab683c92a628585f24a692962a48ae623b88f6244929e4aa87922fc881e02f823e06da0493e3e1163e3499709d8ab6265a049846cdf26f347b37c380121868ab61ec9e26372928a4759b9644ea11778286b61a692ae777928d5ebca922b94abf2a489122b947b318680127c3928a2898ab683c92a62858abe17c91d64a582761ad869a1c887320a892ae4a381b677787b24604f932a4890a2b947b337d81fa4298f927ab823e1f087b25eb89bd844c17e843c17200b610b253a10736b88ce367610337d942583fcab678960fb314952f313952d7c3e0f27c392a583dcab682060f30048aa628887327aa5f632a89f617e4ca4a22a5f633968c4e2888aa67aa8ee232188ee2099f6245f906277c885a7e48e957f9c82632588627f98eb183bcdda2db89a183ac95a6748955839c84200b59d328999d1827ca262075fcb01780662685b8706f8b520f841bf018a09d004c01206f92a5670c11a06341bf3c281bd20bc9363328da906fd2a22a381be7fa861a20b9fea0af8a167f28ae6244929a475872281441bf4a89fea18681be20bd0ca4299b864a241bf3749fea0af8a162a3861a17c81be2609bb644f9b96391942637c86b656e41bf3748dde7f281be1cc992506fcdd27fa8a162a38ae6377833606f822e1cc882e61b8b361ed83a60ef9a0a6708b8e0b6a0d72f5a09342d8fb5814c2762ae82a17fac6264685f0f189a0a97a4c9d227b881973ccb22378553f7fe875150ec9ce20653ab0a19e914d2ce464588ea9453c2760a8505b2f580ca407cf6e43c500723389553ffc21a7c34f4b31f9b81392ca0628693d520bdb7a08b83d661b47ab15c8c7d1e3d14e393478b3b98f064d045cb2aaa051171d62a2f295f906ece5e3138ea1065ca2e2528af9004dfca17ca09237d92a2281a0ea0048ee23cb810e44ea031043de0a77792ad004c6267f2a0924a8861a0cd801237787222ab8af22129fc22ab8af623b8af228192961d38dd26c69b623a39fe9004e0ea2818df617c8dde0048ee23cb8f322a78dd23978e4644e913e7829df27778e9658a9606314814e54f40138358aae17c934a37481fe2b28aae2bd8a062598df617c810e00493a6814892a4ed93aa3c1878673c410f2bc9295004c27207f8aca2ab8a062598df682085f21ea81be06e819644e90863928bc22f18a9e39789821e98f5626f905a79a90a23e790060aa85c6172808a04385960048f4a50e90e1065c27207f8aca2598aae17c81963ff909e0aa85ca1e1878a1e39012259a0822a78e5e407810e0048f4a20b943b3ef8c0e307830a192849a12a866e0a8827e10a872e689534b2bc8af6281896637d934a50c943637481fa814892a6f7943a8398ac21e1914d83acaae820928d838c27a2118a85835caae09da049824c61a4a260830a086820a85feb2a6874e7fa5fcb7f2a0d6186a082509861a189a0824b082be4e56083189a0d606da08237d85f2817a0733c292a542ad0aa45c5fcb8248f2e1898aae835a07206d861a17c9eaa27e8af283aa06a81492a24758a9e374898a42189662b2a0e24e693aa4e98e5e7f260eb4a88a9e374898a6ed913e8399bde83893a22f293b5839ce523928f0637d95b5838caca07c92964a28df61ea60df37da05d836cc5a3a860d71ada093813a091834ca1e4eb60cf3749615832cee63c29625831c432113844a69460c310f84426a85ee30059ee182fc06a805cb720bd51532f292953d7c01a00a81e926bca1282f47ab25987aa421909a6ed909e3d7913e08f87b2392498f01b87811eac96626b898e1ea823e3e38f5e427915280547ab1ea87c2427913a39260bf2818a1e4f960bb20087e227d60b72e98ba227d60af82b88dd82cca8e26260af14588d97c5ca9a2189f1626260ab0af91a1829c43243660a310f844a68a517745d8ae5827cb6a12382f5826e09a3c68efa58a609b5888ef65896097) (ReplayFast.packedGroup 6 0x3cc875e7bb8aae81aa0822bd88ee4f4868a1c893994f4cdd24a8539b3778e4a2a897be6499b0a08c939a457917241a90964f488264f8a3024df53e32b2a26d4f4d3e279993d18d3c82623d8ca626c8ebd8d2e2ae391539b4e6a3064de63472dc82f18d0de1279e633f18494d168ada5e68a844a656633b1e788e98cdcab62a163331ec99a58cbe31a4a960ef2ad9c1f83b9c1d8caca5a29f82a18c9c3ee0139f977e583ed8c8c09e03d631f24292958c6e0aa475508f08c908d8c5d39a4eb93ba09c8e5e8c4c7ca45f9f098c3cdd256b6307397a3057e5df9603d5feb7fa8d9d8c2df0a3969de28c1629b8a69a698c1c6768365b676cc9a661119b657c7cdd23169f1d8c0cc5a21862ff077980228a9e06019a29689a9bc18bec39e8bac09e03e47cb77c9bb62a88a0637489828ba87c96eec90a1d39bba2b962d38b491f5376cb7237662f74579e0a7c262f33358845571c66e1a0868a5718aa23978ea231695398bbcdd258662eb2138e958b9c46a71162e3242930d8b7cdca898ca2a89862db0fc86498b5d3b618195b58b4d33a0af91c58b3c1de8a5a2cb455825d8b1d16226d502b14c8c9e1c78d4644b90298b0c60e4e855635599dee55862bf2f28bce48562bb005801a06162b7150853e47f62b307581e600b62af4588e952f7cbde2fa8e698aae05a0a85a1f65ba0c268762a769d9b4a10f99b98a8cdd2576629f19d81b98a6da3a38c9a75838c02a25ca0e18a5d80228a9efe8985f9b2749f993e3cf8e8a5844e10c9a758a5dabe1109a258a4cb122c68c0106cc20206c628f27089de0985ecf2739ecd8a2c9da25b85aa17b5e9f2729e9d8a1e2861c0870e6ab62876a4870a6ba628320788122d6878189fcab628aa26589ec09689dc04e03e627328d825e09880ee18a5f3f4a993270b091d5428ca3660081de1fd825d390c91223e93251f2c9662a690a1035df3e1f240d3034800203549b739089b63945def2438bca77b5e5337d85fa3749e5189bc2727f85a032819a0142acaca4ac92be4b1a242397827220990a989ac20a037825d899d8028988b6e7f28779104c4121028151898c1de7075cf32c49cf17b7cdd22818df28989f0a1c09edd898cdf22a68dd27735e53281934a794a05d897ca2e24c8aed896cc4e31694157a2caa21d39e896f8c9ca2bb49a72698eaa372874a3949be21f262577c292c9823ca9a823536b2f38bca4da625346482c247061a70daa1a5852c35285241bb2a881b9800ca1e80048d729688d577bca0277b421308482b5830c432830624f3bfa1197e0ca8e7e0601b0e7a019791cb9e791582f30e982d1ecc0561ec4e4b2878e4943dcad643d4ac72b190893aaca223aa612f187820e84b4eb737c8eb5839c8e6238879e8395d0725a9d057a2cdd27a2898122ac8fe1e188a9235c1322355e8737c9e86772624b0a382b5891c82684d624319c81b9423c9fe2a78dd23c2908e2625fe745f9df23a5593723e9fe5600cab66004aa72888aa6789585f3c19b815fdd85e5fd835e0dd9935680cdd27ab59b70ed82ed617d85e680834266d5dd32a49dd188fc526447623b7a49bbd88dc6622a162331a8863188bd986125621b15e8745810ce0e810614f6a598c21289a45600ca2a600604308389f574ac12274a5f8327f8ae57abca9e7e089893aacaa62684e9b3a68a463aa4d433148d417a5d24e05692315c8ca127a5571304b8c3a85356df287a0427ab56d75b797125c8844a5b5571310da2195b7d74e5b7843e5c46067048a0661a59d09884c0165d8c02205456f388496f211284565d856f35b784525bc5cc30198b66730576f5be97aa112976d5d0d74210f97a988acbaa0e28b5e0bb80160ca57bb5ee97aa11596f9889c12281962233118b25851c08a851621f02780f1886c4325b96217018802d884d7925d3844e5b9620f0ea8da1882c5d6881cbaa0c9459b36d8599880cb5e0f180560bb61eb0eba1e987fcf6e3ec61fb0f48d9216461f7229932935ccd7276861f32ea832d87bc09e025851951dc13e00b546b51d874e51a61eb2ea809e0cb61e730583fd6fbdbee75961e32eb8325877c0aa0c861db3048c5d875c8a66e861d35b9974e0ce9705873c05203e61cb0278321871cbaa0ca54af3268c9652b550752d8ca654161c3750a199066c4f606661bf020a19186ecbae0ca61b73fb854d86cc0820c361af1f18bd585dcad22b6811a85d61ab30683fd869cb3a3438b8283582d1868cd0e867cb822f5619b02284c2864619708e80c5864cb920c2618f042a151862c0ca861cf6a3fc61830c2a17f2f5a17b42d8fc985dc0960626173473a16f48982be465603f80f854585acbae729419b2b48ada04b80aa0665823608985e3409859859c12e13d8421858c03a0b5615f02d80aa237615b7048c5d855c7f670e615330684a6153a03f80f83fd852c08a852614f1418421852cb8e851c4aa1538fce0c261432bf8b06317613f03290463dc613b3298eb984dc78623f88ad84ccdf23accef6))) (q (q (ReplayFast.packedGroup 6 0x1a0828221a9062449886672189ae3528c2a66c9b36112867e4069c0e743833a0d999fe61687f68c84c2b30a8b662a18e7a31c48673138aa23728aa61d28c8623b886a41891264179e0a21290661d78f2e2ad8cf204393c22198e3234f8d4a322851e4b698227c2823a4ee53c34198c7e85b848e4b683ed0c6c84a0798c863728aa6419875e3cb8ab63d78c4e0c69c864f089ae66c92064f687326bc53db1d783621cd9ab126bcbce8afa25e26b53c32128ace2ad896a33c963526bd4da7d894c90c6c84a0798c863728aa6419875e3cb81d63d78c4e33c82a6043831a26b8e321cd92da616933708e91a14b6d06685587f67e550671fc9bc926bcf5e2ad88671d78f2e4ab8df27d89f0a4a7918289790a679292951eac73e3d78c4e2a8964e1ea906621989ae1a785f206d8aca4b68df2396908a834a3494b6d3362819e7a6ed922e472913e8004f4b19a86926e249af37790662ab8f5e33c89ae3cb8af2301a2be6de49af2a881b63d78c4e6478f49219cdde3d78c4e06d8aa226b9b826bf8f2e4b6991e2ab81b61a4886526bc84a2a88f5e33c8c4e377829a41981b631f99264f08f2e4b6828211d869264789ad4f0caae33c8af26c28c0603f9b7a61b823a4da50673d78c4e06d8aa237790666e08f2e4f092d9219caa221953c30049afe1a4991e56e52db3138aa264793c1419c84a2a88f5e33c8c4e004829a31f992615c87463cb991e4f982821a4847626b48674b68a0679e9a024249bb6292906644f8866218874e23b9f724f649af06d9b8a19a8e5626b53e72a88c4e64781b64f0cc4e3d253772819e794b6d3ee18196513d2d2e239789af68093351eacaa21cf81b63d7964e1ea8c4e4dd8e5e26b8f4a17c869e4b649af26b96664f094e279e9e7280053776808e964f9950e45a90a680052db4b686926479656817969d4cfce5e6804f4b59b87aa1cf8f5e3138f4a8cf9afd3d2d66e1ea873e3d78c4e33c8aa2212933e1aa93766c28ece1cd9b066a38d0e6bd8b524cc8d711ead64e1cf8f5e3138cf206d8aa2212801259b87aa3cd8f4a31f9afe1aa869e58c4f4b33c8f3600489ae15c86aa1a78ece58c9a8e6c18d0e26d913e6ed9df279e8e9639796651eac0123d287461ea9b8159bd64e377563358c966e3979a02592566f58c86063979a024f9533f647933d593c73e59392a559ac8c62a153db58f9b964f6564f1d78f2e3d78c4e81856372d98c2a31c8c26571c2922a14c2b2d98c2a31c431b31f8b6615c813e1de87f21fd831a00b55bb4ee860656e555f2a18c328bc555715c87454facb522fd93332c68c713d7d3ea5ef8f5e17c81b644e86aa4cc4f5f5ef93ea58d82a68cb8aae3cc9eee81a8f5e04f857a4f4801203f82a661b9aca0049ee244e818a17586a26399a0a0d384aa4804f5f0a9a32e2ab8f327aa89c25ef93ea81a96362b393d21c89b5a0a98f5e7b8913a06298e61cb86a26b2826e7a5843669f53eb0a9a32e4fa868a4aa95473cca2194fad7be58d82a68cb81b6212964e31f955e3cb86aa1a795465718dd255593ea31686066c055c72128c7e6c29b821818c5a4e3555f5ef964e8bb97be01781ea0a9a32e06d96365ef964e8da95c601781aa557554b2a8954a374955659aa30a5a855c72128c7e2a88682571a2ee45c954a4258f2e79e9b823169555593d6360a9a32e2ab8f3281a8af60a6874615b8d8636498be5938e326d08e926dc564f0a981926e09d9263956375ef8ddd551d54639796354ccd34237ca05e4cc555f212954a0a09d5219a86923959f4689b554b2a88aca59b964e316954a09c955d593d66e680991e5a85547593a076551626f4fa938e81dcc5a68058bf0a981926c098be764cc5a7a55d3b2c49d915efc2a68cb875e3cc92a94e6d92674e473f89b97be8d5a36e1cf801217c8aae82086321aa9399648c09603c539b4f48c4e2a88aca8c58a1e4ab8df2396a3491cfc73e313939a212a0763cb874685b992181dd3d2818caa27f9d2ae647ce5a7f9473f3138aae820939a212868a31f991e004a0621cf8a2e6e08c06374a0766dc591f313991e3cb99236c099226e0823237493ad647d91e374961e54c95be8bda29d647cc4e2b2991e8c5555f557a312555636f4e692a9647d91e08c9afd8daca0628793e98d9d9b20db98598d8daf2662837660c57d708c823a5f5635f08c99118d6c3626ac431b0fa831e0c686f58cfe33e4ec4f4b1a2a0ce3d2635789b8ddd8d4c46275463032db80661e0626f5ef8a227558eaa32188ee1d78f2e83da26d7d1d2c67d1934159bce5e396966d89bc74a372939a2a892aa313886a419916e3a58e5e39695c958cd3c218196317f9dfe67c2616f1218c7d537c9c62a152db0a992da85b8e5e2f3a2c63a5537753793be1809375799cb622d989a9649cb162c88c71537c60618494dd641d90608b98315efc2a68cb539b0a9a32e7bb8f321d78aae2bd88ee820a06a37793d264997be4e6801203f986e08b91a14e6d3d21d1857a4e657bf0a9a32e) (ReplayFast.packedGroup 6 0x80ea25e1b088f9394c5422f38e5123ed20e23e921d72ed8da4a99ff63c992a9424ca9a1d38bca4245be71a182a16f2ca062a6898144ac1b200b4e5344a8e516e5c6225344e133849ee56dac46a7545b072a181267e6509328690916bdde8e1c759ff37d9349671caa219ea0d9649caa278858db05d98d95dcca2e24c8ae945edc3a5dc8779424c9824249bb6415913e45e58e72f389b562fcc4221148fb23e8c4e2098aa262f9e21636d62a46858bf45c906a218585b6a1846268c57b32889d553a6ddf23a657732d984955d6d06277c9f6d5bacaae2889fca40654db5368aa55b1c3ce18e562b0ae9291552cf2681a550f3838edd53ecf2640c54f73728aa5536c74a216511f10c99a5443dbe609b508b17ea05d3f4cdf617e8e45395cb522fd4e172a8a3052f8cf6e032473f3748e9d19fca860498845171d0421d5427f33a89ae09f8a850c6d07642441770c692a67fd87327fd87361718aae05da08207681b61a0884a8bf9ff63cc8f2e28c8aee2b2869619f873e04f92aa2f880de77e4be302f88ee44790891cfc1b62b2884a054802287392aa897880a4228bce62f467f05d884a1a0a2fe1718aae82081da06d910e28c9ff63cc8f2e09a89de08294da2b38aca2128c7e4aa908a83e8e5656b86021cf45c721281761a0a2fe2aba08206d910e7fd8f323cb8736171869602f80ee0369dfa04f92aa19f9dee4a545c728c826a08286828bf8aae82081da2bb9ff63cc8f2e2b382a61a585c65439e922fb8be20cc83da53d82f5171c69609a820a27b89de820828225488422a18e7a1719cfe23a45c73379cde2eb83e905dd10e2ab8a322bb9ff63cc8f2e2b3884a05d85c606d81d207781da3f4954a09080de1f9880a385a16e53e94762b2884a0b9908a83e8bce5ba97b25c24e172b2884a58a908a2f394760b9a0fa5b18e165c2ddb20cb554b17181da28c826a0829ef604f9ff63cc8ace2ab8a323cb85c609a81de08294fa27781da06d9b0553ec1de53e54f704f9f993f4c5c607781da06d81767fd8f323cb884a3018fd255292aa5c280fa027a16e11e8aca53d908a31396e95c2caca7fd8f2e17181de06d81763cc910e3f481da28c92aa53d8ace0908c06212908a87380a20278aa23138e1672e9fe66bc86028c34e175b196ea38589f55bad9b26bc833e67f4e17649933238556c75dc975a0d896e94cccb0e4cc554b301884a31f82e655287362b294f6212908a83e99b28d69af13f4dff63cb8f3205d85c607781da06d8a3209a820a5368c062b2884a31f82e655294f6422a0fa8d9a361171ca327fd8262096820a17180ea61645c705d8a32098820a89d825905dd10e2ab8a322bb9ff63cc8f2e2b3884a63699c66bd80ee0368952536873621295ba06d80ee5528c7e09080da07683361be82a61bd9dfa2109bc205d9d5217183ae0f198e62a1a0fa5e2975e5c296ee5cc96c61128fd1171c2a61bd954a2b29b6a552884a31f8aca83e85c65ec5b6b126884a05481067548c7e0cd9f4e39f82f60f7850e83e85c66ac9a6a6daa072306a03d6bdd8da07681b621295ba2ab8a327fd8f323cb8ace09a89de0829af65529b074a88e57212a0fa7d38e566805af704f9ef5671c29a63648432109df9639ca7263959070f69d760fb58db7fd8a320969fce039985b1ca95636f09e15443c6927fd87366169ff63cb8f3284b829a18786a2443511f2f38dde301956214b911e6ad9633374961d58ad61a58a8aa258c510f07681d206d9e820838a3209a8aae2bb8ace2b2884a0a4910e89780de20294fa4228bce53698bf0a9819231f9d520b9a0fa81c9e96636510f02f81b62b2884a301a1ce89e895200880a2027a28a451910e384842a33792aa53d908a558852e67198a612d9a19616ca327fd8aae3cb8f3284b81da07481b6083861e09a9e822b3a03a03687361a8985a53680be2b2884a31f8152754811a62f83ae83e85c65589a6a6ac84a263658bf8a298be6e498e782d8e7e2fd58bf8a283de6e48e7e0bd585b7fd8f3228c861e7a08f2e84b820e09a80da53ec1b655294db04f9df9422d4ce42294d953dcbca2f394f642294f9171cbca171908a57b58232f495f1263cb0e26357d718095b15efca067e256a3005815159bc11a58d56677969ec11f2caca09c8e5e1f2564f11e87b158dc09606156337c28a068d055bb0779802189825a03b805a8a555570049555543c7f61fc83ee538c0727eb54cb3558edd294c9be294513b1a891394fbcb122c68bf94f9c06a0bc53db2028c0539fcb122c58e7d4f0cab626a9c227999f854b6e0be70e8aa5494c3220c980b276c51276d29abe11299b9406ca227559efe3aa4f5f1fd91561de4d4b6bf9a8e3499af531ccb6e7e149af04e842921ac79a741486711299bd1ead7d6641431b1ea831a4f4473f6c09ade7549a3a1cd9a8a10d925119fd5ee54c961e5598bca243a23d0c6c7aa372873e3d78c4e33c8aa21be884a25a8ab607992a62b3875e3218aa63cb88ee1d290660c6863e)) (q (ReplayFast.packedGroup 6 0x680f108fc5da0f5a3ee18a85da2e883d61ac9d8208f880a2c58c01760c5da2e887321ac8da6760823d8fccd0287663ef17683d61cb86298faccfe876590b8fa804201299098fad8ea011998d8f9c5e287a63e309382a18f7c25620380fd8f6c80230163d72d280420b661ff00fa1fe03263d30429d660588f7e3f663cf2ce82d98f2c33e0b663c73f28fde73d63c33329e5680363bf2d68c018eeca36749802e03788118edcf3281a63b302599c17f5c2627f582598ebe2626008b6e0778ab628a825a3d78c85451cad638391458eac20e0778a2a2ad827677682b617386d209781e2025828583dc1de83d63a7173859d8e8c1a60705f3f7cf9291894e25246b639f61587c26c7639b0128fa640e90da315875120fc83e23a45434a0854249b6397009802a063639334d87c64c35d635a996863be967d5a9cefe3c78f225a941af1679d6206b825d8e3d332768618786180d187fe1fe4364a172848a158e2dc860bc8b5e20663872818a1258563830159cbd8dfc12e10662cb3c286b63b99625843e2be8438bd257d41e328a81e28b242ab09c81fe0aa637b2cb8b8e1f18d222f563772cd90d28dcc7528dbd03a3ef636b2d3a3673e982d90a1c11a03c802e58d828606c635b30f842522cd06e78288b18d5cf2e1d7634f1879e818d2d14e1c89dd98d0c2767dd82b58cfc8da238879e061633b02284aa0c2632325f95fd3e4cc3e1074de725a896e37948b73e4862d22cc8b622c89ba7d463171b08e0e10a8c3e3b75e4f3af9e4e22e631339c8edd8c1c5d68c1630b1f0875111bc46e70a6307142838e0c84253094862d89acc4210862433c4a241235ca7e23560b327fa0b184bc9fe84b608f280a08d746ca3689a42130a1821126bcc4226b5d1717984f21969d1674684297e3cab67e35f132b49f111f5ca021f562432a8a2418bfc3a216349ab80589aa0bd62f73968ea18bcc97225b85a58adc5fe446629f20ca3398a2d4a605694e57a4c0ee7a4626f18393a5639cbe663962670189b697a4ca367a4826588fcdca898a2a1639cbda2c9460b18298e5764db4a696843a6aa54cb35f94c91dae262600876a7f69d91873d14603e5bc70379bc5855c832238612f2a389817b7ce5e3149edd764caba25a9d916c0daea6c0844669060db223887a23660d384f875181ed03a43a60773748e3d818ccd6249c8322499fd1790cb2639d9e41131c3f2131464b192917d78ec9de0829e3980fca928d35fa30778259371cdc678750532739fa11f3d07241487cd192de6a19260334e78612530600300e8b420b653bf17e860e4ef5fe742e8fc97ebd0ae86d5f9705d94fd7accdf27ac5f8b01a82e57dcc60a183935d7dbc34e86f536f8ac9c214d6d35a056936d7d8c06a8d147cf1e188f21f35f472d98b627895f173958b527b9cb1a31d5ee346090a638f5e137c29e124525edf19d8ea17a9cd8e3d05e8f025802d7a2ca0680c48fb37488f979fca1a7a2505728c905579ec03a0b65e732219fc1799cdd278849ab1da89a93a6ce9a4315e5b2aa89462bb453714da2b648a5e532d382dd77ac1b6817537702a81850c6c74e0c689a5483d54a332916724e8a5a29788da27a8edd269c8f245941ef0a99f3e1be920e07b92ae2698a324a690572aa9055452ca9e4dd49a737c81ee48386fa45289a677a8a9e3749dce0ae867a053937977ac2ba4eb514b0ae93a5415d80a1e38aed269cc861d7878f2518f3907bc1ee0a99f3d07bc2ba4838aca4a691a224f8aaa28c980a4a58aee3c98a1a23b892a4aa929e2f2878626992a2259905607b820e4a28df617e878d415cdd22a78786286905626d85f2098826a06d80be4dd9dea1f450572a78a1a44f914a6ed90564dd9ea606d80be09749a728c8aee23b8a1a07789a617c85fa79f9289792ca9e7885def77b968e2f4950177bcbce2f294f16f8caaa24a9be237a5d932a188766005d5714c92a9737c92a2bb5cbb28c8aed6c1d0ba3ed5a03284a079636c3ce301516f3c985c9350c53e350512f44b916d483c2c205d48fb24390911d8c5fa183939505dd2a62ab98da28c884a05da26623e417705d98da4a98a322ab8aee2b380ee23e896a1d998020779d5642887627f39fda6f09b0505dd20e6368176212862a68088fa6f2d8028a581de0168259680c176483862a63692a628c8aae2bb88fa60081de1fd82594cfc6ca163520f21292a62ab98da28c820e483a2ce23e520f63692a628c8aae2bb820e42888fb4a8817623e92910c6c31a6f248fb23e9ede4ab4e531d39bc923ec1764a48dd223e8e5242ac5fa4a24e534a998da28c8aae2bb88ee72e90924a59cba31388fa4a998da7fd8f262a68a062598aae8978e5242a8df64d286724a34e533138a9a0a09e524a248fb37492a6636820e2818a322ab8aee23b9cba31388fa17c826206d9a022929f1523ed8da4a98a322ab8aee23b9cba4248c4e0838a0639488fa1b0921618882624b381b64cf48fb63692a628c8aae2bb88ee2819cba3138e52) (ReplayFast.packedGroup 6 0x1a386ce194864e1b29a2606c818606b84be48ca2163e344732b597662ab9ff63b19b927be8a323c984926af829a63f80de7f3833610b84721229a2665d80422d082d63e89c2e75981ae23196bd22fcad605388729048a85091ca327fd8f2e0378dde2ab862242297667be9e1607681d20918ad63b38eca3b189f66e48a8621c88be21198be2c48b1a2c8802e16980b602b9bd21469f8d422c27617d4f5f4788e1305d92e9352c132063467f509a102422943d17dd292171c1ee47542433d78c09071cad63b09b925248a85037c0de7fd8f2e28c8aae2b59ea207681c618a826a3b1988d071ca327fd8f2e0379ea207481da07182e6090a38a04f9d25090dff63cb8a320379ea207681c60b981de37781d23c99efa04f802e05389521e7867e45041c77fd81c628c80de3cb9ea20778f263778c064f4a10e6ad41c728c9ff63cb80de7a881de37781da3c98aae7be893e19f8e0e0838ad64508e1282e87da1e69ef604f9b9231f8b7a39a40df7fd8f2e3c98a327be93da09081b607187a21f987f624f9dc237780de7859caa12485f60838e0e45097525d996da5d7a2ee8c88c5617145f737781b689c862a0819146509943e4fe944650b85f63748d49451c1ee4a440df07180ea0379bc1450cad68104f8308291413d7c17677b41c701380fa09081b628c9fd67fd8f2e071862a377914619fd3d25d942437fd8f2e28c867e0718dde090804e8a880fa08280a23e0824e5d1424319f9ff628c8ad65d998fe07682423b289f602880f919fdefa1fd980219f8dde0a493d263f467f28c9efa1fd9802377893224f87e67fd8f264f68f2e2ab8ad63d796ce63c9e1663f84928bb98f633d98fa3b08c3219f4f5f37782420938f5e8a897470a68ad63b289f65d187025d24f5f2b597663d756bf67086de062412b04a82760624f835b38ad67f580fa09280a23d7ceca27d4dc32c39ee5195dcf27c941af7fd81ae3b398ad0a5caae62341c72ab9efa28c980245587f6221a29506bc6561269ff63cb8a322ab9efa06b98b2377897660081de83b8b6e370989607188863d741c761c81a608997c67a8825a00d83360718f823e19c923eba1be62083aa0e398a68f3987906bc6567fd8f2e3c98a32372a2628bb82961b597c6372a26288f98a2626822606b81da5af41af06b825d0a5ca321958dca8989ff63cba23e628989a09386d618a9fce0399bc20a59e15628c5fa1b5a30d5afcc8a126862a0cd96be620851a86f8fbe3e998a261e83c211b98a633d98a9628cb4a79e56bf0cd83aa0e398a661e8bca00ea3ce3ec8f6e03441af1268226083a30e17e989a091824a18a98721b297c606b833600d98968e88f823e19c923eba1be8f598820e39879195d6be7fd8f2e3c98a322ab9efa2b586560a0829639c8a866279e060a88dde07681d278e98b221c81265afa23e1c0989a7c089f622f9d2625446575af9ff63cb8a322ab9efa2b586560838e0e6f598a237798b288f81ee873cdd250f58a308390a27a081de0788622873825d195dff63cb9f8d0a5c66e7fd8f2e7be8aae28c829619598a21a35f8f5579bd61b858a30a696be2b581463b2955e6f5826209789f61b8862245187e603e555f08382061b8449322384910a5d6be52882960a68ad604f814e11c8146557851a3b18eca1b5988e76c826209783a6901588f0809e39557cad63b0955d528c6ca1a3549330c88c22114657627868639c8aae2b582825af8a867fd8f267be8a32195988e0a688721249f8e61c9f4e62a8dde019806262c98a261e897e1109531210c1d207680ee036802e210883a254548f523949232794a1523cca6326948d914cd96162566b0ab966975fc6c23e49d7e3b7644f9138a3e6c88cf66c9644f6ca9b3a3489b45830e44e831a0c2684644f658999a10e9941912daea669833e67e644705d9595910e44238d8e2e6cf64436d68e326d0643f0db835664b5b8b06a9b8a1a485a91f5c74e1f56433093a43190ec03a86ca43775082d5195c282195910d90cc0520f2992190bc4ae32c642b081a249737caaa73764273cc81958b6cf3217250176a490166f3613b8e5a2a96a4ce5e19da2d91c8c72a1c987226a45f5f3969f5d26ccca620989b284e49bb26e88b97c8df222c9642302d8329907c3ae03e5efb28c9ef96efc20a0379bbd906db4e6698442697641731a8b253acce5a3ac641339c868d903c54a3fc8f4e866622310886961095cef73b9d5d4c1c4f62ea9ca5488c96e29b8a7288851bf46f92220309305758cb5a1df5c0b21487ba1d445c72d080421719c09246ccfe22989195a9c9d2177a4053c6d6a67588f1a3bd9681100cc16100640b2039cc9901dd020cb80b227d45c73ec897e171640335e9da18ffdc120b7423f13984ea08f63bf1ffa3bd8fecf0a3c39589870e1c20b663f722992797c0c5da27c8eca1cc86f37c086f18fbc72e1634ba32e4833a85141ef3c381ed006c02200680f908fc5da0f5862a8f9823e0f58ba27688d7a8198519760c022)))) (q (q (q (ReplayFast.packedGroup 6 0xa8866e17d48ab3bf8a8a2ae831a4a792624a58df222a431b25d960e55a960283395f2329831938fc0ea1dac20614e9bd506bc1ae03a82066f5929614edd1a67041af06b86da4ab41af4fe80ea0819bd64a799c24a288fe0258f2237d85fa0978a2a4a88a8e05cd3d268040eb22b82066f5827606081ae05c942a3ab80ea1da95b277e8dfe3968ee67c1917e4609df24298e3e1b995de14e960267195361a19e068e1a0ce3f44e3f08188ae50a876a6f5817206b9dfa03a8ee656c8dfe7c19182429917e77c9bb613196162a7a3868339e8a7729ec217c866e534825a81480ee39196011dad42a3be80ea50a81e238f90aa513453b0819bd605c81ae09d8ada2ae883214e814a44a41e308182762b68ab6077a26260081e2131a2721da9efd38fd2923f98e3e4a84fe750a8fe63ad918a4338a126764fe71a68fe650a4e3f284942a37c869a03a82066f5817206b928e4a29bce77e917e46090a64f49e8a38f9ec217c920650f9bb684b543f2ef874a1ed9e924a544c72ad81de28aa34903ad43e50a8efe13186be50a82066f5817206b88ae09d94525709dfa3999dda09785f218885ce6e5a3aa06ca38600b9eb203a9821514c4c650a82066f5817206b9dfa77685f2188a3aa513d2a22849425131d43e50a8efe1af942a1318fe7399928d131d42a28d8a2a272943e1af82066f5818222b81563ad91864628fe643392a64a392a24989f8223ba31e4a6814e37a923632285221315447053868e814543f1a9929150cc6ce1a695e550ad2ae1ad86ce1b693fa4a4928e4a286723978df617e913303991314fec8ae4a9416f0819bd61b4816e05e9dfa89c48af7be88ee2ab9ff628c82064fe9e5a24e894a3cca2ce22b943250a85f277681b6784543303792ad22bd5da22b95fd50adff63b88a06509cdd237ca07d0a1c09601382854fede1a4514e472628e5239181b657c85f228c9dd922bc8ae3c38aa258295ee1e1882628693fa5878e5a37c9f7e3299566773917619c817656f86c650f53fb3c3884a03796165eb90c64329df242993fa3f495be1b095ad22bcaa2374960a57b88261e18f0e07ba1ce0819bd605588ae41b907643091868489f0a83380de58c53fb6499e4a57f48ab8488ca6430906e7829f5222a533f421906e269485f2868dd22174c3730d88454bac75e3779b09451dff60378f3926cca9223d89b1428df9a09a50933b89ff5422c8ce3394f8f27d87ea09a4c0b2cda309278cb9230684ba73d48bf7249c2e3e68b06757467f27889ca27b89d682d83d21fa8bfd194da4e67a84b6631460b6d59a5e12e99f917dca9e3749e6d14ec6be197a2f22a1449302a84f60c841af0829f79039cdca89893d1037c1ae09e80e60379ff63cb8f2628c814e05282921649fce7cc41af28c9ff67be8aae3c98f2e03780e606b849218285f63b886de07781b61b5867d06bc53a0a889de22f40e718281ae03986ce50d40e73028ad60398651302c60a06b849217e9436210c6da569465306b8492037851e7fd8ee2194867257f8dd22a79af6788465318281ae0379ff63cb8ee27be8a3251796621b786da6f6962e2108df677a460b07b849106bcad60399ff63b88ade05d884a12480de7be8f2e3c98a322ab860a24c8dde06b9bda30186de8738c0a3e381da1dd86513e3e1ce2129ea27ca86536d7847350c874e50f41af3b88652914847206b955e09783ca09848430819dda0f2825d11cc8ee3b881b642284723e38841422c1d2076820e188826a03694753e3c5b219f465321288ee1b7855e1b5884289685fa19481b619f46531578c7e33586de1948f8e0f284e67a788ea29f94a20a84f8f6f79af1182dff67be8f263cb84923b8908a182909237d85fa23b8f8e4a8509337d85fa16c884a2548ee28bba27206d961a2a697bd182c60a7fd8f2642486da56d50931829ff63c98ee22b78176511460b4a88a067fd8f263cb8492422884a7be89523b88c4e374860a1b386da89c81b67ab8e5e568460b3749ff63c98f2e03784922129efa2548ee22b78176509a03a4cf93fa50a860a458a241422dff63b88ade05d820608394260819efa7fd8ee22b7817623b944650f8df617e8f8f2a68c4e7a28dd25d6913d210d45251394563749091194cc060f383d2096453b09782620f2853917dc14e914453b0538591037c0de124dff63cb929111ccad609d82060ad81723b1966a05f897277e802e013825d037c0de11c853212485371b79261124dff63cb85f511cc0de7fd8f2611c86de755956d11cdff63c9829707b91f5091c536490921214e92f5071cdd258241af0a09be5037cad603993d203740e72ab9efa28c9802077a2627f2a0ee2218c7236f829642840df7fd8f2e4228a3237781ae7fd8aae03997660378f267be8ad678581da3b18a86623884209a40e70379ff63cb8a322b5829a0969fce09880e6080829600b813e90441af28c9ff62ab8f2e37797660378f267be8ad642282460a684927f388be0719ac63b19b922a18472) (ReplayFast.packedGroup 6 0x2793f961cc6e64e186f560dc06673088968279ff1144c51285a58232d082d5604c4a2042a1e5470c8f64ca421b08691c15f4cb4285857cb5f29a0612c98895f2c4ae12a98e15f1cee648b57bf1419c9d5d9c232185575b3fb85493f3c54a3f383055d4cf127d757470bf9a093afcca63af56cf37c8a123998efa45d56bf6959a2211299515a8da4a685844a65151634589e655a0ca2683f56333749631458d1627a2514328d9141598da5e6ab843a6d356573aaa0be2a956333a79df27ad53e3144818d282c9fe6ee47cf2a889661d38a024f8905e421885a3a18981074c74e28281d2269822e1f3562f3999f59589caba22746eb0a086e9268ca2a268561b0f1a381585cc2e85956133c38f0a5a056032aa8ae9557c4de72955531f180d12cccb321f08eb9552c45e22a55470efa345550c8861d2553711f9c41515cf0623e54272aba3b5504c9d27fb538f04696a2670538b1a295454e1c6ae49853833b99425438cb92438537f5fa834e64b53474d1990208e97d14d1c23208b9829495c3da80b83ed48ed18641d89a548cc7862408c967e4a131483c176554519b2a188727d351673c9920d424ca323cc9fed3e7c4ee1624e3b6ef99c1388c94a3214acb7bb91450aaca0637499fd065dd4285840d72a8993501bd55e51580d6388806d035d60254d8ee2065924501bc6b647487a258082aa54d86b64958ee20358a321d79e364a8924a01b86b21d381927a598b9035d24e2b28786286960254d8ee21d7a2da46692a249281f22598a9a37480d63948e1e78c4e235808cca459406f01b9f2a09642ab48c94124e3909238e8e223b886aa1a795361ad81964d18aca459923a4e181fe181815a4e0937e0aa87863e789be259875e4e2516754d8ee245995494e1d5421819385582caa2035538f3c1938d581caaa602538f424938d504d412580538f4e386061aa92c5580cf0649652331ac9231424d09254d541354d8ee27fd8cce54d86b633281923b8941225d86aa4d19e962ab8af63778d6238d8e2e637541354d94128d59389504c6061aa92394d1d4124d140d7280874e23c878603555ff134a37d57ed24a242924557bc80a25755c32a795c1577c6a276941fb07ea2b5576dc1243655d725d8ddd302c03e30255cf32e8c45572d83660484be5f255c3280898956fe43e5ff55b7673989e12d9a1156cc97225a8a768aa55af143a1e1559c5d687854d301481e901bc06e1dd52573c292563b8956653495a37fd863155bc2768d0956b01782a1559cf0e49086aa557cee649755373c29255534c10e51554a32ab8af5515cf0e49054531d78011513cb523538c75193c64e16854478cf81913c5d58e3c5959950fd4a63c594b150ccc5a4e95067221906550acb5a7e153fb138a1b94cfc23600d80cd44ac9f617897093f9cb8e3f950ab2e08bd64399c9212e90d13f9cbd685e8f993c8d0b232c4f033658f41315c35e3154eff7248f7286c86060334c572e387c200f8b3e8dd90d2315a17d3aec046748424b026824a03c4e470f2804e027a01a09282565c285d244a4e3f0d18b8e022a181293c4e20ca4a4b1fd8a471d280f5290c3a278f459b069859926ed0463dc80cd261c0661de9c221e048b37fd895d22be36a43a48ab01599b51dac05a7fc474b8a5877514ec4de4dd44c72d387560c6dffa43641e301380f5074d33e82341af3ff89f505bddd630040eb22b92a606b929605b81de4a8816e03a81b627f8a8e13188ee23d929a078874a2619bb644f81d21b6816e4a2831a4a48f0a07793d23f444c705b81b63c29f824319bb682c81de4f441d307492ad0c6c1d21ad92ad074c1ae4a58eee14e81d20c68a8e27f80ea4a486a61a6928a4a38dfe399a03e45d88ee1da41d305b81d207682061319bd514ec0ea06b8f0214e88ee23d92960c689fe2a3876b0c6816e07481da06d82066f581567ed92624a68ca6078874a261908641b9e0a3ae8ebe29289b914ecf0203a816e07481da0819bd6055831a7e090c222c8ca6131dfb6498431b05b81de4a840eb03a929d078c1d207681428ee41af03a929e23f816e07781b65c892a105bc0ea22b816e1a686b613181ae07895fa5899612572961e2838a9623fa2ca58c8e5e7e09bba431960677ca01281441e303a816e06b82061ab86b61a686a622b9bd6055853a583956a57c95c2078831a3b987865958ca60539e4e54d8a4e405453b08180ea6f5815614e88aa4a7453b05b80ea4a581af1ab876905bc0ea22b82066f5815606b95d65778a4222a95ce05b853922acefa28488fe22aa13641b907643091862b98a463ad4a4322b81ae5778f0a0819bd605581ae03a95d622b95de50c95e61b6a2725738a4241b90c223fa11d290e24651195d106bc0ea22b82066f5815606b86de1b486c689c92ae3bf92a64a7929623f88aa84d9076461a24e4a348ab2848df22928a4245d41af03a82066f581ae67080960978a2a4a841e322b961628a81e277686228ea41af38f81ae03a88ae09d88aa)) (q (ReplayFast.packedGroup 6 0x75f8c920e794e633d973275f89d629b88da1cd8c9f121a451324c7366f64c8f3be9d7e324941a4ff96ae0db8c8e54294ba3288c9e54594e6363972d323d3fe5ab836e3be8c925069d7e12096fe1cd8c8e5cb8d8e88186da4fd9406327940d323d3fe5ab836e00e8efa324941a75f920a5c78b3a2e094e68f38fa23ed90b61c08c8d4ffcefa324941a75f920a5c784825bf809e769a1ca2ea972e0dc94721b687361c093fd51cd50a52e8c9e5458d965ca88a667096b9506dd7e12096fe5cf941a7698baa522541b3228a722768ede5ab836e48b4c9312096fe0e8972e32493cf38d973d324c4825bf83a25cb83360e796ae00ea3ce3ed90b63e88b822ce8efa75f920a5c794e61c08736323cb8225b89724f38c92560941a3238b0a1b686ce55c85ae5239575324c96e25c8c9232794722c286da1b3963a16b965a523c5965c553cf2e0959259e8c9e5a18bd636587c65ca539308e86153becefa3229d7e482971e12096fe17c8a6e27589de27087065cf948e2368d966f687020e796ae09a823a4e48c9a4f3548f3be87065cf9d7e482971e12096fe523972e0dc8b8252b95063259dea0e787025295deb0dc94e72ce896a539550775f920a5c7870256054af523972e2e083722ce84825bf896a3298c9a52b839e539d6ae00ea3ce3ed90b62f58e321e887c25ce9fbe5c954af0dc921d523dd7e12096fe2ea83a23639da65ab836e52b95051c1dd7e482971e12096fe1c1948e5228baa0e89da65ab836e5298ca6539548f32284825bf8a6e275948d3becc8a12096fe29b89d61cd973e3be948f52388e93bec7365cf84825bf8a762778efa0ad948f753948b38d972d3bec9c229587367aa973e3ab9d7e482971e3be8ca6523948a15e8ae201b972a3619c9d3bec9c229587367aa973e3be927d75fc482748c4da5bf5d13202a2756f3d6ae00e970e0d885f20b283ee7449732800844e3ec9bce3db80760315d1312096fe2ea803a25a9cc22d497262d382da3ec8f6e03487a21ee8bf635d97296f3c36217c82ca0b38fae3e9900e3fb861615185b2126925551dc7a21f087c65c99e725ca537b01e80c9482c29a5b282320a685f28a384825bf920a5ab829a5b2896a4eb937a0e7935e0dc972e849972625f87265ce537b12096fe48296ae02789725c383624d783ae5d99bce5cc844e01394764de520b0a696ca17c896a27789c202f836e08d82664eb920a5cea3d625f8fb25c98f6e5d9896a0199d621e880d15d9d73a51ece325cb520b270829a17c89de02f82665b282360db935e01084825bf82ca6f397328008fb23db920a5ae807a031520b02f897227589c202a811a00b80665c9920a753972e20687c24e8520b25b896a51e83ed1c9cb56379448325a9d7e12085b65c5896e16c9d11120dd2277a8fa2724833e0be85f20b297665c79e3278e9e365ab808286c83022e497361c996ba12a84811c9d20a120d70e1c984823598589482c51e0f69e4e79d88ce3588ce61b69209793d6ae5c989d6270972a20487ba4855e3778d970e79383020229e21793c4aa7885e3b12683060c08b92022973614596b978dc72612083d2160849a13a83062e4973578cd72e2e3882286c808a5ab9e2373d96b95d9dd223eb900e0cf896a25c87025d986165b282268165cb33089cb15d9c7025d95deb3ed90b63ec8f6e0cf896a0199e225ca9dea5cba12675896ae1e8803a020823a0335e23019896a41988865cba30277bce325ce5deb25a9cc25cc80662e38d222f587a238c9fba5ce5ddb0109dd70a696c9748c33e25a9d22773cb2a2d28de65ce5d7f2d38b425c99d577309731748e3ca0b4804a01097265b29cc2727829a5c75d1325c85a573dc04e25c9cb70469e8d727c45610f9731537c9c25375c230d09c1141ec85241e5c132e4a19a702dfe632c5be70ae80c56f4e19a3f18f7e05858972e0803a0dd87c66255bcf2d88de56eecb0e2c48cdd6e5c96a8cd5a0b6829b7a0d7986d584cee65845b5f4bf89124c25af727a8eda23648d32b489d62348a856b1c74e4a55a233c395e33c195e1685e2ee3c7a2a1681cb9290e46ef30684ba0fe46e31bb86e1680d0da6089b1167fc66688d587b0e7987941ed8f61ee9c1a41e8919676c7b654f59c73748e5166dcd7a85b552f54b92594f8c11a23380aa4f8595335b90055a9c9f25a9593712fa3d1647c4b28fd590300fa37563fcb4e8e64ab33b98ab154fc04a54f55cf39b95cd131c04a13158fb3839d7d63dcb3e7024a0b2a48a09629cb4e629581310e9811559c50e559544f308944d193c5ce1934ebb0f5a3dd2d1cb463ae58f30eaa209638cdba74d58df1409d11235ca6e235554701595451dbc47a710448f123876d62fc13a62f58bb04ea26962cc4f67298b1a859427f30e827d2accaa27c749ab2ac89a9350cf1235058af3b9991d62adf7280c58a70128759628e0960cc80b272d55df2ea83ae577a1e9626c176512589783582cd622c23603358832ae8ab61e0553f2d3953e436587b) (ReplayFast.packedGroup 6 0xe83661ce8fa272484825c68b625cd459b13a842e35c432f0d9803a1ce8fb23db937a5ae8fb642d8b3a86897364f88d810b2d6ae00e82ca166970e0d9873a3ec8fb63db90b6185832e5cb8b3a357937a26f96ba0f893e2868973526fd6ae166970e0d99216166970e5ab83660cb972e185896a27589c2252881a730973234994d50cbd70e26f803a0d9873a3e89c9235a973622e96fe120971a0ea8baa3ec8f6e4de96ba02a85d60cb4d6b0d9803a1ce8fb23db937a5ae84825c68d6a360d6fe02080c935cc84a221953e5c94d6b0ea851126fd70e18584825c687a226f807a02096ba5bf891e0ea85125cd49bf1e889bd2d8c8ba5bf850a63c49bf5c3861600e83661ce8fb23db80c624797362e78d6239584ea0b2849608b9dd5248cd62120971a0ea8c05247c03a0d9873a3e98fee3e89c9213a842e120971a22e96fe0ea8baa2479732340854e12684b272996b9247cb5235d8bfd22ec4ae7db461700e83661ce8fb642d8fb241f8f6e2b796aa258896a29589c25ca8aea07d972e18587a21ee97260199d61185c4825c6803a0d9873a3e98fee3ec8f6e13a842e4de80ca5ae80825bf83aa2ea85127298d725cd849a5cc8cfe15341f70d9803a2ce8d361f1937a2f5891e03280d22488b822e28b86287882607d89be41c88b9166d6ae120971a1858b6216683360f3839a5cb96fe020803a1ce8fb23db8d5e0324b6329589c21d09ea9185c03a33c8b625cc8b42360972e0dd873a3ed90b61858d6a36597365ca8b8286b46172d8973225a973e3a18615360ca562708d8e3648ae9166d6ae163859a338c03a29d89de1ce8fa23ec9c923db864e5ae82b601e91ce6f992111cec4ea10b9dce0b5464f12684ee137973686f96fd166c34274844eb338833619384ea1ce859a29589c236d8591338c4825c68d8200e80425ab8ce25b24d8313a873a16684825c68d825cb8efa164858a0f2839a12696ae5bf90d23ef8fa68f34efb19384ea1668a562708db73658aed360c3ce3638591357c96a51d4ce325a8b4b25c870709394d1193c59a1ce84ea1938d823d0464f5cc87063a4971e120971a166873a13a9ea65cb8b4a25b8f423cf8cf235a8eae5cd8c122e0864e5c58db62c290ae3e891121ce87062d2859a32b849a160833677682d913ac73a5cf8ce25848706166873a29c89da3b784ea5cf858a3568e865cc4ce329589c27aa4c931f099011cec70616684825c687421ce973e3a2971d2d8ca562708d8280847075ce896a377459b25a859a185cdde5ce459b5c384825c68c921139732166836a0ce83665cb86165bf459b1c1896a7309726120971a166801225a94ce0a6897e5b2459b2d88b4a1c184825c6896e0b68fa23e5829a1a396ca18f859a1939715324c96a323cdd254c47071c1972e0da971e112896a120971a47f80121c292411c1d71e112806e5cf84825c6896e25a87065bf833a47f83d600496ae00e8c8e5cd84ae7db8fbe3e982d67438b2a3789739323cd5e75a47075c7844a120971a0ea91fe0d986175ab85d687a44830b284825bf920a5c787065c386fe11283623238baa3248fae3e9900e3fb854612686165ae84b25cd8c9e125924247f95de5ab823a6f34c9f25b8b5280246172ea971e5c386fe75d9ca616c83ae185823a5ab4c931c1970e0d8920a5c7844a0b382d22d88b425cc4c8f1c1970e0d8920a5c7844a1bf972e2ce82d23e98fee32397323498559323c7065c38362482971e112972e2ce82d23e98fee1bf84825bf855a1518cf23438d3212697365cf8bae72c4b6325a804a73097251c1c4825bf896e1c197362eb8b6232786fa12096fe1c1973661e96ae0db803a75f920a5c79c9e0b38fae4038c920e88c8e8814c9312096fe1c1973661e8c925cb8ce25c99dee25a89c28c080662219df67ee4ce312096fe1c1973661e96ae00e836e482971e72782ce3ec90425cc87c263d972a4f896ba01ea1fd327d20a5c7870212096fe1c197362eb896e3278b633088b262d48b625d94c9f75f89d6482971e72784825bf87065cd987a5ab836e3278d6a8bf972e00e82ce3ed8f5a3ec90425cc896a2708e925ce8ce2539a142212a3025c9881a1f09671338c96a3488c4e5ca8c0a5c988868c04c9312096fe1c197362eb9d7e4828c923278ca33568c223384c9f5cf971e3a39731324c7065cd9d7e35a8ece3394c8f16c93911c1dd7e29b89d63228c8e0a987063248c9e3289bda2368191328cc9e3248c8e3229d7e482971e12096fe29b89d65ae88ea3be972e2ea9da65ab836e3284efb2758a6e32288ea5ae8c9e3248c8e75f920a5c78372328c7028a24c9f324870675f84825bf83360e783a25cb8b825398d0a33d972a3279731324c7361c1cc8e3229d7e12096fe17c8a6e27589de270973e328870632483a275395de5ae88ea5ab826a0db823a4d64ca35cf948a12096fe0e89419324d48a5cf4c8f32284825bf8a6e2758c8e23a9d4e5cb93ce12096fe2758a6e3228c8e23a9d4e5cb8b820dc88da))) (q (q (ReplayFast.packedGroup 6 0xe0800e5b481ce01a971a018848a3579caa06f829a0bda01643f838e5cc96ca2ca973a5c996fe3498b322e3823781e8bd501ad6ae00396d227789c217c806a5b2826608d84825cb84ea35793a1120c00e5b48b5e073806212282f50cbc8ba12b834e73641cf5c78a7629c896e25c81ce19a85a616c85e617386925bf81ca5c3971a1bf834a00396d206f9732114832e5869cf65cb96ba3498b8e12a8fcd0cbc00e5b48062072970e5c686fe25a89725ab81f607a96ca08d939d07dc9de2708269073c96e25c85aa07397165c7800e5b489da27780620cb96ae166971a17b81f60e59cbd07dc00e5b4806207d8481166c00e5b481be5cc806216c81ca5c3864e175972e5bf83823498b2e35780822e3a17e20841cf25b897216a97160cb96ae00396d2018971e072970e166971a193972e0e081f6073464f0f09cbd166c32e5ab800e5b48062072970e0de859a72f81cd166d71e0cb800e5b481f60e596fe16d928907dd6ae072970e00396d206f9732114972e35784ea54a82e237981f513ac96a27589c2206881e22194e10cbc1ca5c3971e00396d206f973211480625869cf65cb96ba349832e5c686fe0df84820e496fe2e384aa16d8fcd120c00e5b4a3465d9432f5cc971e00396d255181f73a4973901ac96a25c89de270806a09a81e9073d72e02f800e5b489d62709c865c9881a1f094c5072c00e5b4847a00396d20739c9607296ae00396d2073a0be5b280360cd838a0ec83ba5bf971a5cb80822e381f65c987c26228f62724830e16c85b6719971507dc00e43f96d1073c00e5b4973a07381f60ec83ba51e971907dc00e7e296d1073c00e5b481ce5c683b207d9c325cb41f75b2800e5b481ce5c683b2705972625f81ca27789c209789d627081ca2ef881a5ab97261f0896a08b93d5073c1ca5b2800e5b489de27085f209981ce0ee9479073c1ca5ab823600396d225a9c165c9897e4dc83560e196fe5cb84da88a41cb00396d21ec800e11e96d1003c96a25c84825c681f600387065b2400f0cb972e2ce81f6120971a25c804207296ba003970e0da804e1ce8fa23ed9c9242d82de5bf83a6027802e00687a286895665cd400f00384825c681f60f281ca5ae80420cb972e13a857a07396fe0d1808a1ce8fa63ef9d8e20841cf13a8562120971a07d83ca175a1c9003c00e5ce81f6120971a16696fe136809e0f2896e25a81ce0ca459b120971a07d83ca07296ba010832e5cb83462e3808a1ce8fa2724830a126a3ed0b7cb8e8ce41cf2c38de1072dcf607d400f13a842e010832e5cb8b3a0b78fb642d8fa272481f6120971a003972607296fe16683ca073459b0cb972e2e3834607d8fa2724970e8ce9e21073c32e5cb8b8e0d181ce5aea19a8ce97365c390d638a973d073c1f6016832e5cb896a02580fa1e887f6069972a3489d55072c97207d805a027802e04f84e9069cb3a0d18b8e2f5400f13a842e010832e5cb8b3a0b78fb24108fae3e18fa272481f6120971a25b897225f8b461e881ce0cd83a65bf81ca00381a6208971616c85a50cbc1f613a842e120971a25a83d684997260128b4e0cb96ca1c9973a25f82de3ec90423d48b461e881cf03f8226073432f07d896a1208b4a5c642cb29d9fa507dca6e2758a5627096ae0cb859a5ca81f62d48b5a5cc889e5c9881221487ba4bf41f70cb96ae0b283425bf8baa07d970e120971a0f38bfa35e8d6648842cb166972a5ab864e5ae807a2758a6e23781f65c384825c6832e0f382ca00e873a48792263ec88fe2f8464f5ab832e07d970e75396fe0d0877e00e873a3e89c921938fb63d68fb2410859a5ca84825c683ce13a842e29c8a6e25b896a1638d7a35997325cd8c462d098f68fa98e65c9884a1dc477f07d970e120872e5c6459b07d970e120971a1cb96ae0cb81f65c38d92120971a0f3858e33896ae0d096fe07d970e120971a0cb83ce136858d0cbd72e5ab803a0dd873a3ec8f6e07d970e120971a0cb973616680ca01e80825ae96fe0e68bae557459b35796ad0cbc4825c696ae00e81f65c38b3a0dd873a3ec8f6e3ed90b63e89c923578b820cb972a0328bd601e808234196ba5bf973e193839a1d09bd90cbc7c6032807a02096ba5bf839a55785122df97363428bd507dd6ae00e84ea10b84825c683661ce8fa23ed8fa672490b63fb832e5ca81f65cd8d1a22e854e5bf849a63c972e2ce87c686841f75ab832e5ca803a0d9873a3e98fee3ed90b63ec907e3db84ea10b96aa258859a5cb8d361f181f6185c55a0b180d1166cb9e32796ae0cb972a00e83661ce8fb241084ea25a89d6270973263d97262d680661df814e8a0432f5ab803a0d9873a3e98fee3ec8f6e3e89c920cb87a2357972e16686165ae807a031891e24896fd247c22613a842e120971a12a830215185b273446175ab832e357972e1668d621e882ca2338959166d6ae0cb8d5e5cb87a224797350cbd6ae0d9803a1ce8fb23db937a5ae82ca0cb972e166861626fcd6240146175cb96ae) (ReplayFast.packedGroup 6 0xe69b4261599a667e8b3a858a092069424325f9b1d074c24207493554bbd1e249b815a4bb53634d886366ba540305d96994d5d1f27bb875e7f09b1e11c8e13384946911cc75e7f09b1e7fd946211c51ef18e9ae944ed69e1d39691074d1ee09091f22ab9ff67fba06a28881d24d3856e44e8745074def27fb8a227f09b1e27e8aae81a9ff64d5945a39981d215b9aae1d185f251480fe7ac98568e7838250041d30749b1d47bc24247c91ee45986b24d3c192635817649d815a4c551ef4599ff67bca3567f09b1e1ac81d34d3819263581d25089aad074d2a247991ee47a941e12c81d1508c57e1cb80fe6ba823a615541f507874e50851f34d491f1518c2ba526545b516946111cc47247a53cb05d93c9526c17646d548718b9ae94d5d486526874e51f473b12784a21298739090c2424d59ff651053570909ff64d4429727899f9090c2964d5824247c53570a582424d4c1764c6534f4d493561d3934d23ecdd28b14297357875e5b296d27bc91ea0a592a223e91e55b4c2ba54c56cb35796af1d78e127bc9fc25ab56bb6df89526cc56af51a9b1d4facaa28bd4cdb2c48cd9090d6aa6d38c7e1d795567bc93ea0909b415aac75e7bc952e55596aa03f8c066ab98566d083823d0552f54b931e316923554bcc5254b56ab3d4875e5559ef25a9c0fe301847a50156a3125a22e5a5c9ae733555b6ba99a6912836e61e9855553d67a5568c4e55348832a9888232156332c59d7951bcdf2396963151ad46a51b568720da22159ecc5231696954f7cc5231693dd59ddec667156733148c5a59d511b48480c24b950034609002446512f3cc875d3a8d12e3a8566b3779b591cedb561ce98d5596c396368564330680822e484ba58ec30a7f98cad49ace326a7523382e8bf5351c9022f28d4514ccf0e3748a0637d85fa409916249a85324b7512337d9161409c5fa4098fd1351cc96351912241b9e0a48c55430199541458ca9e45856232e4a42d524c34290e4a6f29b9491327cb2e327507b00f907955cca9e55c5567342956556cca5656c53832819381277c9de5a94d530d7a37928ac03a28a44833548481577c03e63d506702aa305298c06641948d729888d5565c4ee79d559304f8c7d3e3ca363e351633c391610aaca9e0aa48af01088ad42ac35e42a49e7279988d2b4cad259a557712aa40d524ca5a52455733c39e6538fcb3a38f556712fa1d5217c8f22174c472e08c4554cc1ee464552b22984c2704523b43f96553afd2aa3139299329cca648e8ebd545c82654545ef6b89a3212f98b50c7c75e4a84223088831e17b551723c9f2d544c4fa33b4e7739d9f21542d98624754ff56596420bf94fd4a1dc6e31d525f49785224a155070088331517c4f20f6545b516874e51746ff2aa86fd539c9f676ca4212ffcb5a2ff498b8228989535d89e78b9a11534c8722228a85533d47a12554c70db996152ec532499428b0a2817e00b54af0ce9991035cdf23138e5a3ba80d536dce5e36d54a78a48425523dade1139981522cc629054d4b03f9839275d8be67f420728c8205234c0ae2758a862348d490c6c31a629547b0189cbd51dc346675540761599a60dd9b414ffd6a2501843e4ff5407501999151cc03a416c0822e39059506d81e10f980d503da5612c98912bfcafe2c08cb1501d6a210d99654ffda4a10c9a99447da2a4ff911e6ab53ff828843665e53f783093f64ff8436114994d4ffd96e11199394fde0c2831845668753d70f09c314f3c12288853a32d3a1c14e7d39e6609a3210c9a854e7d39e683844a64f539f10f8436657539312a99c94dcc05670a535b01583920b9522382d8c01482e35a2a1515b0de9989435c39670c50bf01582e542bc10e0fb507f3d491fd41cddb2769500f7bc89513eecee65454f972c79ce93d4c5724814f4348a8c4e4864efb48a89124864eb33c28f06544420b0829bc53a9ca7a3b588e9379cf3a2bd4de32978edd36dda9231490124578ea5265c6262658259081c2060974d3f3ac9dbe34f4d832a78e5a3bc860e37c8dd27af9e8935cda3e6908e2a68d4d6b2a9915a5ec4d5f8948d5e0b182ba47c4d5f4bc82be4784ce314180962338be1327ccf68764c4733d90bd2f8c12e0634b6323389512d2c0c63eea1bd28acb3a0dd82d50acc06662040a702982b1258c396144492310e84a23d19811247c496830806d237cb8e73b489f61498563a19849208cf06207cf0a58847071c197fd206df463678b5a2d59e25204c01e03e477f76c98a11c1c70667a477328a9c1d1cedb9e67e472712d84be67c47070dd992d1bfc92a20c9f55179cb428ff8c5d16ac4fe8df45a713da37d072c4ae072459b12c854d13ad6e20da977d0b7c3520b7448b0e39565120cc227c94307175850a87741cf0e49da5072cb920c1406b129a1a9003c00e5b4806a586800e5b4806a01581ce122a0165ce972e72a83be38c971901ac00e5b481ce01a971a07283c272a4267410910643ca1422f541cb5cb81ca5c396ae)) (q (ReplayFast.packedGroup 6 0x1f799fa6baa2822ea89de74185e22fe92525c285625d84a4f23b8b42615803a5f48fb23ed8f6e42d92422c38b5a2db9b426d687c63488d522f58e3203299fa2e09aea01d9b564d58a4d490c0666159f861e087a228980ca01d807a02098d667e9d4e1379df66704b076698b42615803a7ff95dd2c0e1526d591ee1538ff23fa90ee70b83fe2c08b062f551ef128849e63599fa0e4851146fc42e43f511b2da847e22a4f4710b87b131ecd564014c2b654987a63599fa0d188be3e890d92e6c42e70a4a431ed87511bbc056025a1060f180f911cc472244a2e118fc42e31f44734c789164bf440b6cc9b4e36b885210244172d99f85104c7c61ee9b42102d42a6c7440331e8c2e44743fb6359d4e67e43f761599a650183422d48a4267e42971e883d20e787f66d099fa6cc8d2206941832e69ff62ab81820a5841633c903203f985610083f60fe9aae11c91fe102848e44782822ab956a10444730d9837a0e099a66ba93d66d0440b6d39aae126863e47f945a3d143fb0fe8d8652843fb0fd9ff62ab903203f98566d383fa10284da67e440b0d0835e669876e6d043fb61591fe0fe9a5e11099a670c9c166d0a39e31694f10fed1fe1268cf213284d213599fa6359b56304a19a7048fbe2298fa66cc8d926d08c566c79c1680099a50fdc49a7fd8aae40c80fe615863e158840a6ab9a5e11c83f60d9848e66943f710b8cf271a9c9270ba06e0fd83fa635800a2c18c1a0c29b5614499f911cda5e6ab842e7fd8aae40c80fe6158cf218f9b4e71d9c2e3fa86ee15344032e69ff60a58aae060841640c80fe615840211c9aae30a91fe3d0a226123911d3d0d7a25ea8e1259844737fd8aae40c80fe1609fee8ed875e2bd9fc22748d9255b9b424d3a39e47944032e69ff60a58aae060841640c80fe61584026ab847230ac3660d3838266999fa6d08baa2facb5e30044730608b9a0a584167fd8aae40c80fe615875e81a91be4869216217921d100c48615e9ff62ab903203f840211e98567fd99a60db91ed100c46211e9b4e697857a10b9ff62ab903203f985618f99a65f48fa270b840204298d62bda06a44681921af9361105c41631f9b4e11c85920919aad11cdff65aa441710584727bc8bea6ab9ff603f985630a83660d3838266999fa6d08b6a78f4c2b2fa9ff603f8aae0a097a25ea9c6e7518c2a6d0a39e4854beb6ab840a2fa4473105840a126863e1219a5e10b9ff66d39c763f59c0e7bc842e03f985611e99a65f48c0650144177fd84161619aae31f82465aa9b4d105dff62ab82821059aae11c9ef203f98565e897aa71b9d4630a9b428e78382485447311c84166ab8beb7fd9b4e7bc80fe6158f421bbc3825339b4114acf421be852a150447311d84166ab9ff66d39ef211c846a669447303f98560d98f41105dff61639ef25a98f510a5cb9a2ab81820a097a25ea86ee0a5856a5148472507924210596624479c6e4ef441715a9aae51492425169b4e2ab841640c9ff67ce8c8210480662fa9b428e792e5516c44e669806210453bf2da8c813d1db4e6ab9a5e5988f4671d51d304698d50a5c4722ab97a25ea8296384c12209b429711c93be0a58e1259881be4474e13474817649244732ab90320a584721d7955638453bf0a5857e11c96ad1bbcb9a06086ee1a593bd4f2d9fa3049c111bbcb9a1bb93ca514d4521d153cb0608b9a4efc2967fd941e478962a4f246ef0608b9a0a58aae4ef941e1bb941e0608b9a4ef8296384c75e7f08e126c7541f06084722e645330ed83ba14c53bf15c8c7e54b9b4d1bbd77206492ee63544730a59ef211c42970cd9ff62ab82827fb94a21b389d22888a2e1af82a27f0869a89286c6046805e7d981520a5893a8e581e90a5c42e6159b1e18f97a25ea8952422817e2319b5667f9a5e5169aae11e82966698b4e4368fa23ed9c2e42d86ee67ea2fe0cc9b422dfa39e2f54b9b47c81821af818247c869a2e680ea4ef94852e6c69a4bc40932e680920c245170b799f9074d41e4ce41830608cf207482764a99fee5288aae7fd9eee2748a2224e82a26f5811a0179f66054985610ba13a1268516139850a6d59aae67e88ba0d393677249c69446d85615e8d9215d847a44694064d9542310b81512d8ccca3a98edd2b4c42e16445338e79b41060c1d25e882764a99fee5288aae7fd89d22888a2e0a882b67f0805e0469b1e7d996ba2d8815261581822b49b5610b853249b9a5e50886e616c945a6ab858e11e84860a583366699b4e2d09a0667ea2fe6d0a39e57d545b12992764a8874e49c54231a99386555a1de182526f30f9d3114cc2762ab82a20179fee27482b604694a2054842e28b8b626d597a25ae8ad205f81822289ff67d998562888eae1ad86da39b9d326978c1a14c9aae163847a12182960cd99a66d396425f499fa3e8833242c8b7e32a45331ce92a2499853249b429710b858e11e84860cd99a66d397d233d8fa26d09c9270ba2fe0a5541f4c6890e6d753570cd83ce0f283b2) (ReplayFast.packedGroup 6 0x6ab9b4e257894e22886ee63580ee6049b423678fd63318cd23d381ce14540ef33c83c68809d12358846a0279b5618293c9038daae01f97a25ea99a603883360d8836a0ce9aea6d099fa027a1ea8f985de902a275038db4e6ab99a6113807e06086161e881a26cc8d2e08a9b1e64c8dae4969b4e6699aae11386161e89b3208a9b1e64c8dae2b78efa03b821a0389b4234b849614198d68528b0667e9baa2eb84fa0cc8c3a76b86c288b45076ab844e6cc822a6c799326d08d2e2589b5614197be59b869a0b192f5258c44e869422b214953d068c7a21138b425e797a623b87f62029b1e6d0804a43684c63498fae3ed89fe7e08f8642d90c24328bd64298b862e2909e5c89e8a08a81a207046176d39aae669844e1859b321f88dae11c47e32d08bbe64c9b1e43688523ed953e0c68f5a23f8a0e2a3a3ea11c93166d58cca51b9321185db4e6ab99a6113804e2b7895e25388a21f8896236798d633486167549f3a697874a60084a26c79526547874e54846172b7895e2539b4e0139aae66988a21f88d9e32f88c23318cd22588cf25e897aa125a22e1859b1e1dd8ab667f46176359b426d39aae669844e2d0804a4368fa272482de67e9da60e986151f8ccf211399323589b1e6d590da3048fa242c962267e809e907407f01f80621f8847a26f8b5b0cd82e526fd8566d3876e6d0847a018a3520549a5e0468c1663589be71599fa12d8c56289d0fe6c749bf47f838a237c8de67e47e301f806261581826ab87e20cd838272f9b411f8c0621f8842e7549661213c42e73847e36ab98566d38ade1f89b4234989be6cc8dae21388165388a2677d8b07470931d26fdb4e6d08b2e6ab8d2626f87a22a498d6852892267e9a5e048846a7009b568689cfa1664a936d39b422cb9aae3498062046815211a9a5e30589de67e93e26d58d9e8688b82129895643988a23c849df1278b8e2f590b68f149bf6ab9b4e2778963842895d1f8daae6159b4e2d787e26cc8d2e213896263589228b99a5d258c11a6d39aae6cc8d2e018815211a9a5e4aa9b326ab8da62fc896248699fa23d849e4878cd2480484f70e84126c787fb21492fd1f8daae01898562b78a626c7803e1fe87a21f898d64de8f6270b981221347e32b798561fe88021f887a22989b1e00f806226f9b5629399fa0e5a389293c08276d88b91fec7fa277d8d6018895e33c8922213db6a69747fb2d78062257894e26f8cf22289b56304808667e83960bc408722e9fe6588407f6159b4e06099a600e8b4201f9aae0d9844e5f48fb23ed8f6e42d80861e8937a63587fa6d08d2686881a66d599fa4f88dae4aa47fb00e844e0d997d23ec8f6e1e88b421fe9b3234b80d20b19eb91fec03a11383665f48fb23db87a24de98d60468fa270b8ade5e797a623b8a626c7953e1318a9221389fe7e090c243290a626f9b561fe9a5e01a84a60449fe271d47fb2ef803a11383665f48fb23db87a24de98d63e89c925e897aa22e99fa2ea80aa13d93060619d762fb8bf2087923237ba075021d8566d399a6060807e6ab844e0d997d23e98fee3ed90b63ec8f6e2d0803a2b780861fe9b4234989de8e7937a86881a66359b564f899f9277db4e6699aae11383665f48fa270b80662779a5e12598127dd98d5277c0661dd8ab604897a25ea895e2538d9e2308cd267f8ce9246c23a03447fb06099a66ab83666d3844e5f48fb23db8fa63fb80862b787fa697895e33c8d626d584a615347fb6ab844e0d997d23e98fee3e89c922d0803a0608ade2578cf23589b5622e99fa16698d64c183aa185e2867ae40876ab9b4e6cc8d2e104861501fd9a66159b4e01f8442697808650183420db99fa6ba84ca63c40876d399a601f8442697812210b982e6d58b426158ade02187a21fe9b328d4805e019991a6c7891a6d088ae0fe491b8d480666c787a2048982e6d58d921f88956228891a62e9d6e16288ea1a6a2b9246cc1212684d213298d667e9c2286698fe3ef47fb1e88442697812210b982e6d5803a23b87fa635807a0328f724208c5a24647fb048982e75284d23109fd24e340876d38b422b780866cca352257805e019991a6c788ae1fe47df3e9a001021c12260b80866c780668d440871049b566d38cfe23b885257794f25a390463668f728d48086017991901fd9a62d0985600e8ade1f79b3227797d201f8fa23ec8fb6298806642c8f6e42d9b428d49a5e29387a20fe9b56654937a6354a4f3059b322b79efe257894e6d68cf235b88a26d58a963a08b820fe8caa2838e1a45d49df66998565e897aa0cd94060d0836e36499fa6ba89562578baa8f689de1e489f617884da49443fb33da19d021c3a20f399fa6ba80824cf407f6c79b322b798562d090da3ed90b61fe895e1e884c67e090c227f979e5e983fa6d0a1fe01f807a02198d642799522e19b5633d8bd50fee1fe01e80820fe47fb33c8d9235b9b426d587c286747df66998565e897aa23b8b066c78066293833650183420db942a2d687fa))))) (q (q (q (ReplayFast.packedGroup 6 0x6c78b3e615807e2129ce26d08382099e39e302a07a0fe41176d39aae0459b3234b80e24968dae7388181045db4e06098566ab807e21288866c78b3e0389ce26d08d260e0a39e0998c09044cb3e3e88fb27249c2e41083028799c761d685be16e81120458a9e3978a510ffc39651e4183615807e0609aae669836600e884a22388966cc9b1e2d387ba54f875210b911e4118f724de80ca635808258599f9060c07e2129aae6d399a62d0844e615803a0d998223ed8f5a8fc9b563e98fee0609b3234b8c5e1538c161269a5e053a049060c07e2129aae6d399a62d0844e615803a0d998223ed8f5a8fc9b563e89c2e03881826359812697821b140a049060d9a66ab844e5c493e269799fa1279519038c14e01fc18201f83fe12180e20138152049811a0868416356a16d105db326359b5623888a64a7421b0ff80e201382190ffc1be0ff440b6ab9a5e447a18d0ffc0e20ff9b32013840a7548152447811a04995fa49288f6244924e7cd9259102c0e20ff9b326699aae013842e11d813e697840a6d08d360da8b3a14184c61e884166c79cc22d99882177851667e45df0da849e0b545170279bc28ac82a10b5cb3a2e381a643990ea7248fa60c280020b544176ab804a105849e1ce9eba67e85d68a144c72ce836a34d84721da9b1e01287b6131953e23d93027ae85f63329311141db422ce9aae0da9b326d58daa11c87a286890e643a9c2e3e9806a00182d5102c476697842e64c9b1e1029b5635385060cd9e45141c4721e899326c7953e3be89120eb841612799f9102c04e5e897aa34684a610287ea20384160cd83620ce9aea67ea3e609289f5105e0a6104cfa686d440b01384020cd833a03e809e67e44038298fa27249c2e2789d6667e98d60eba2790ffd9a66ab804e2b783fe7549a5e1029b563558c7d0ffcade1009b420da88ee312842e11d9a5e1029b56355900625798d61e887f6128810a6c7a0a6131953e3e88a8e7e09c2e43183fe4188c1e218440b1009b422ce836a10287a21fda1a26c790ea3e9a0a5102c4a61009b42343836a253876a2289b1e6e89b06829440335d95ed038c1be03842972299c11086c486361959205440e366982966d08b3a501821a6cc985603884865e897aa10088160198b666209f4e3098c81100c7c62b784726d78d5a6d58b822f590f23db80d2485857e0b192e50a5d9b6038421b0388d8685b40e306f80e103bc03e2cd937a407a1a1038d8565e897aa03880ee08688160199cc22d998362ad87961e4879a6f09c6e2c98c8204f9d264db8dbe838421b6d09aae6159b32669803a34d83662ce87c641699fa11c92164bf8daa0fb88f64c08cd2889927269785d61ce40ef6ab99a62d480ee0868b520a5a12a6cc82962d497a25ea9b563468b067f48a5a29f9c710a5c7a20d9803a33c8d4e2fc9b5647f847669784a6854854e002a18903bcb526ab9b32669847250a84123539b1e6d580ee086c42e701911d03bcb4e0d9a16287f92463e8800a11d9c2e01a9a5d038d8566ab99a60d9803a2b780e26d08b3a03b87a20b68b3a0d9803a3ec8fb63db90b64dea1a26358c7a6d540ef6698b3a6159aae0d9803a2578d566d584166c7a39e86890e643a90f27248fa63db90da4de842e44798d658588ba67e40e36699aae2d48d76038842e10040e32989b1e2d38ade35d895e1e888ee0d9803a312a162131953e3e88fb22a39f827249c2e3db90c64de9062635886231e882a6d5806a22e9a5e67e84f6889407f060807e038964e013a3526979b4e2b797a25ea99a6110821a03b9b320a59b4234883720d19aea67e987a806809e366824e6f08e4604f95390a5cade66980ee6cc8336013a35269784422d08c165e899326c7804a21482961e8880e1d49042441a3ea3179b56241955a4c5824a7b298e26d696824f4429764c9b1e214804e8d49a5e305847289e8cf235998d63179bee6d540ef0cd804e5e897aa03b9b420dc83466ba99fa092a01a027825603e970a1f985e227d421b6d3804e8d49a5e1108b422b7821a6cc840a6d08d2214187a20a58efa366987a67e851606942970869b32013a35269784421e8822a6c78b420a5851743a8fa60b445076d09b326d3804e8d49a5e30595fa11c8576366a27a61e88de635440b64c9b1e08a87a21f8421b013a35269784422d08c1603b9b4208687a21fd9b1e30a90da6d582433ed90b60fe421b03b9b42013a352697895e35b9b562e0821a89e80fa635809e73b99f9086c04e8d49a5e0e7857667e815273b91d103bcd9257b40e301f804e0609aae03880ee0cd961a6d083520df99fa6ba809e5519b5a03ca26209394e264682424a840471d4804664641a309280fa1f9880644a40ef6d39aae2b780ee6cc8d2e0139b6a697966230581a21e8821a6d08dae2cb89de3be839267e421b6cc9b4e64c83c66c7885248641a32b780ee6cc847236b840a0f1921903bdaae0139b4e6da9a5e59880ee1e8880a2a49b426358d260428b0103bc04e6da9a5e) (ReplayFast.packedGroup 5 0x6ab9b563468112635821a2e899f9086c0e26cc9aae66981126359b5634681162eaa1ea0eb9da6086840a0d882971759ae9086c0461ae9d09044daae6d58046045807e212811267e833a225821a6c79a5e54f87a2100421b13fa225044c046045807e5e897aa0eba1ea2ea8b52013811a89e82161fa880e2fe89f63188e0663940e31058045024c3ae4c140470119b326d385166d08b2e6ab8d26024811601f884a044829667e83522e3821a14180e26359c7a69742976d39aae0e485122eb98d676984fa69796620c6411314580466cc9aae6d39b423498092045807e6d58c12044842e598935a67e835212b82966358aba13f8f41044db4e011851636b9aae6d08d2604440471458092045807e6d39b42212888a2218872011850e086c42e0869661143cb2e6ab8d26212850e67e83522e380e269785c311a8219143c3922eb808f1439da5011db1e6d39b426ab8d26015979e5e99b563678c1201199fa023842e5988f4217083be0b945c30489b566ab99fa12b9b420d497a25ea9aea13f98d670499fe91088a21099cd673c965683a408f12b83522e08c122cb8d263118c9e1ef87a643e9c9242c8b0a072830a32b8dfa398808e7f78eb5011c0566d39aae027839203e80f21e8804616fc42e0b940472cb8c46327837e4409aea706824e011451702484c758681150c0c09603e40e3305849e80da3c5024d9a6038809236b9b4e6ab9b3234b844e04440e36d39aae0249b3234b807e669844e2d0884a0c099fa0ce84c66d5850663580e26978c161278c5e43e910270b9c0e879800660840e30389711141cd2e12aa1461539cae85044c70ce844e2d0a3ea12b90fa4409c92703a19200098210c0db4e6ab80926cc8d2e669844e2d0811601f884a2ea83ae769830214484fa6359a5e0c6cc166ff98110c0db4e6ab80926cc8d2e669844e369811301f814e49640936d39aae669844e045807e21288866c780926d0836a0c689763749669024d9a60129b4e6ab844e2d0979e5e98bbe06099fa0ce982254f831a3e88fb62809c9270b8f5a8fc9b560c09a5e125849e47fa1e602483d600281126ba430323b80be5e797a60488ce263584aa022a33a02483022e587d2412909e17098de6b3418302783ae744411704581be0604417223807d045db4e06098566ab811610b96621319b32105a04a76e849a67e9ce26d090d285e8d51105db5643f8415131d85601f884a2219b1e1059b568129dba12699fa3249ce26d04417)) (q (ReplayFast.packedGroup 4 0x1ff9b326c7a3ea012903e1d441136698b42304884a5e897aa11881222ae826e12684d213298d667e8b920449b3233fa3ea2298f2243e41130f48d924f6408f6698b426d580460239a5e04499fa18280820d08b920658309044c03a2d09d4e6358faa759408f2d0804601f884a5e897aa118808e67e83428588fa23ed9c923d6a1be866a3ea12698d66cc80e362ea37e22299fd023c04611883a213291fe881836e0a540470389b320869b420238112011811601f9aae34d884a225848e6c783360e48b361ed99fa1708b8e6978bd647b831b43990ea724903a0c280021d4421b131808f04480e26cc80466ab807e669808e6d08d36086842e4479dba5c4889688999fa6359b1e12687b638f421b6699aae0239b420da80e26cc804601f884a086408f6698046044808e10b944d023c07e04580460449aae02399fa0ce8d4e2e7884a2259b1e54f87a2395408f2e783ae0234113011811601f811210b93725e897aa447889a21e99fe74241130389b326ab9b563468046045807e04484c66d0831a6978c1a225848e6c783360e487b62cd89de67e431b0448046045805611b41130389b320119aae01f884a66981126d0836a086c8966769b1d044d9a60389b32) (ReplayFast.packedGroup 1 0x1db8045023db4e6d5804601f808e61583d26698b42304884a0449a5e04598d67598fde3d6a3ea3179b3233c93d9045cb42025a27a74487a2))) (ReplayFast.packedGroup 0 0x23c08e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,55399466),(4,28504847017),(6,26887657097),(17,17617465180220),(26,10492577332614666),(27,45154860),(31,17619615809596),(33,2021525393110224393),(35,2365478987828796880940),(36,16034633162377),(41,23393541770),(52,18151616032777),(53,17075314253),(55,66962073),(56,2051378983513409803919),(57,78453),(58,81561),(59,1025688345957397175817),(63,26887663753),(64,4439367835581750919),(67,50688681),(74,27689557638),(91,4620675244511826088),(92,3823564205579083832),(93,17205074463),(96,31327604361),(100,27694546063),(102,29975465615),(104,1050306038854765380963460),(105,12674084645129765),(107,2272956331817458013316),(108,12252776573075),(110,13378872673597499),(111,121509),(113,28508219982),(114,10351840516657191),(115,15828877396617),(116,8459669897003089),(120,26883461766),(123,33311),(125,28368253576),(126,10915890115400217),(129,15483263068296),(130,13837351069831),(132,41756302),(133,24601498756),(136,8668024526164615),(138,1966424328747634725),(141,5858627394517110824),(143,8706576420789897),(144,5282131733122158632),(145,16518489395249),(146,12735691428484),(148,14937944845461),(150,24736245896),(153,42599020829460636567490313714561732617),(155,4006951485453719178),(159,2310156276534583319723),(161,6274798008213129),(162,7294111590194820),(170,4511032755122231),(172,59882181),(173,21381065870),(178,55408788),(181,1034911716413032910373),(183,20217631886863),(192,13766481482372),(193,24874405519),(198,1705716888382521411653671),(199,67224148),(203,3909869936594441),(253,317494055499396165696829290537),(254,6489096433257451560),(255,61165221),(260,10316724192172072),(261,9023513871581244),(284,16520107311697),(288,17693851638444),(290,32126619301),(291,62214309),(292,12529940123279),(314,4186777297999651369),(324,32122162831),(330,4330645233947935281),(332,1210736993480042124186172),(333,66928174),(334,12185803234954),(336,8457466807606313),(358,5480325431006613519),(361,12804953034383),(362,25009673871),(367,22591899693),(369,80961),(370,34423030477),(377,2021455024096299524),(379,2198555737317069320239),(381,17067967036),(386,2365477294646656792623),(399,32274487341),(400,3393192534491555355),(401,17271987721866),(402,13484006354736154),(403,31321311876),(404,2143215012239865051183),(405,16868546291884),(415,8460291593298569),(440,16999529405598),(442,17480564685979),(444,8950049123413134),(447,4259435575464794824),(449,2143214871364120891942),(456,13288259743792),(457,4294052922707957263),(463,13378873885502012),(466,14045668520580),(471,67224277),(472,24467505721),(473,55939717),(475,61170341),(476,16659697185428),(479,1163753641889716965559958),(482,66707585),(483,9059868627802816),(490,8316176096614425),(492,23801711241),(498,14680690682787359),(499,1191349036678690141727),(501,1071787896534285455880),(503,27021394594313),(510,7191370452471877),(516,13766482530950),(517,15970888681608),(518,2365533101122509712048),(519,32271041136),(520,63029377),(523,4620674625896813232),(527,16386830994574),(528,17550888704054),(531,61164077),(535,11429255753),(537,2365440418530687476269),(538,8670639898832007),(544,16799421016781),(551,4620287248282187784),(554,15691842407049),(555,24817002629653),(556,9023720034242713),(557,48589976),(558,20218437193225),(559,13689750181400079),(564,4511425703014118543),(565,32131618447),(566,16383207118022),(568,16383207117966),(569,16383207115918),(570,16383071587470),(574,26199327812152),(582,18151620497417),(583,4258024827678425660),(584,3948146684874767),(585,31998188233),(591,59087561),(608,11970670340647492),(609,16798207543956),(610,1182883537049303152660),(611,15902706862741),(613,6802217978897546),(614,32936921749),(615,32805067465),(616,15146924716692),(617,22967089928777),(618,7508381876430980),(619,27295046827),(620,2310319821285005871),(621,25855733583928),(622,5857215542374697988),(629,4006951489757083307),(631,271300924698901486188122151),(632,5378642594998538279),(633,17209437269636),(642,4511584128113225),(645,2310001924989034552),(649,4618312522309601340),(650,20080191621641),(655,4259573757019726396),(656,5840366358980758020),(657,7191382278343812),(658,7367579016694916),(659,2002134881976193540),(664,61186757),(667,4313266564174263434),(681,32808217284),(684,26130469132845),(687,12393710260367437),(689,17075317268),(690,30251778201),(692,16518490705965),(697,12393708111573072),(698,17622442815696),(699,30256771280),(700,34418833609),(701,34418833616),(702,34418831568),(703,12885191690591278),(705,8458432923353681),(716,11407790846519817),(721,22280832846357),(722,1024624368480483019780),(726,23128770601),(728,4620674970702154894),(742,31852922925),(759,17557218513577),(760,14179610992262),(762,16042560671909),(767,8460291862006440),(769,32273436840),(770,22279223282185),(780,8425243860378778),(781,16451657373322),(796,32936923333),(799,32274487468),(801,59091664),(803,28499307052),(804,3699591022661129),(807,12814753959548972),(808,8425382369387182),(809,2310319543990653487),(822,8953355323427534),(825,17487022103726),(826,16448965138058),(847,1182883608864115183696),(848,12955629014516269),(849,4512342188266032),(850,2364792606626490118152),(852,12673878489058825),(855,30115183768),(858,8600685085300936),(860,4620286972876320810),(864,8738799122457),(877,1071950024400057424410),(880,32274501292),(881,8988814844217522),(886,64349349),(887,125652),(888,17626476174557),(889,8953353441747136),(890,16383207119558),(900,7826077120026795),(901,26130601244205),(904,32405564105),(910,7261818006876815),(911,2021311946117892623),(912,15420841304653),(914,28506665049),(915,16448965925035),(916,23380213668425),(917,16524545215688),(922,34291436772),(925,1144938179531868030203546),(927,34157218490),(934,24275185621052),(936,12991845796722748),(937,17557209582734),(938,30254925972),(940,16522783293992),(942,31329710729),(943,63019117),(951,17626477227246),(958,8458290648621608),(959,983485708171907896944364548),(960,17691025178801),(965,4331350159150866478),(966,17487018164353),(977,23799861805),(978,2310209297181206721685),(979,203559),(980,25950509608),(981,7498148007314492438),(982,208749),(983,7190827285659712),(986,203529),(987,207625),(989,199439),(991,207631),(992,4439367835569164935),(993,204565),(994,16311525660298),(995,2273154701307704062614),(996,17273598859435),(997,17487425035950),(998,10351220562611727),(999,8460699072551055),(1001,201509),(1006,8953345767432232),(1008,32943220851),(1011,529846984853993590640679),(1012,13238135590781495),(1016,213805),(1017,1034912703362023575055),(1022,22280833894933),(1023,21380273284),(1024,6903986900071895574),(1026,196407),(1027,9023722183040204),(1028,211771),(1029,2310319541298420250),(1030,7931148401453188),(1033,2309930452429860400),(1034,605507027165111508824111),(1035,222017),(1036,17624591612105),(1038,201541),(1040,207685),(1041,208709),(1043,261619953289292855430646852),(1044,33200091784),(1045,17484999917721),(1046,1034912703361620644356),(1049,24874142351),(1050,219981),(1051,211791),(1052,2051487102957728377993),(1053,217935),(1054,3912966614556169),(1055,13286659610664),(1058,8953355317894287),(1059,4299170608345625),(1060,32405553817),(1061,219989),(1063,7444104811786046486),(1064,7612489326465156),(1065,215929),(1066,1035020967602979360265),(1067,8176060850325640),(1068,199535),(1069,208745),(1070,208751),(1071,23129574025),(1075,220001),(1076,20217631100425),(1077,31317905061),(1078,20075359784997),(1079,27296960924772),(1080,14327888386508839),(1083,203625),(1085,17555867407561),(1090,31455795371),(1091,2309849960699147671194),(1094,31856085641),(1095,4618312797868064813),(1096,5849895170103),(1097,2254760801819425822765),(1099,32405564097),(1100,5391608568903736),(1101,34418830032),(1102,2346779195474951838277),(1104,8986473002528409),(1105,32271335577),(1106,89172500),(1107,29577264788),(1108,52486761),(1109,15147331818117),(1110,2180036227688785266697),(1112,8120323831352),(1113,34288812751),(1115,34288812749),(1117,1182883749943451889744),(1118,1885177719484501546116),(1126,2309849960703845282948),(1135,51726893),(1148,15420584689760),(1154,1050398291188904394306698),(1155,2217290286664230393887),(1160,2153160793249573589142),(1166,30254913701),(1172,4006810749039628455),(1173,1700385279739406913670),(1175,8948810818028081),(1178,4185967226499658288),(1179,17273598858895),(1185,2217886738614036551834),(1206,4060747981550340757),(1210,9022685866682424),(1211,7261198185168911),(1217,16034633436815),(1225,41468481),(1228,32274501324),(1229,39875081),(1233,6627326236325913),(1234,1182721408562767099960),(1236,15420576808991),(1238,23129311881),(1241,10387092936349736),(1242,7048439720628760),(1245,11979644804746),(1246,9293627406422532),(1247,1736990112672209195556),(1248,33335864),(1249,50675246),(1250,16591643570349),(1251,14183638325391),(1252,1737062235410834150415),(1254,32946379468),(1255,3393192961734897709),(1256,2002028710249897476),(1258,23932512403),(1264,16799417866388),(1267,31457630379),(1268,108661),(1270,16524002021513),(1271,8458288504265240),(1272,32132910735),(1273,30645766805),(1274,13378874560780860),(1275,32273978024),(1277,8316454741559341),(1278,16447755603590),(1279,3753621669412905005),(1280,4583552556742524959),(1281,2365369207839256508457),(1283,2198555242800705986090),(1284,67224215),(1286,1737170467761924885000),(1288,27416660013),(1289,32405561025),(1290,31326310597),(1292,14039202945560),(1294,8706509854312584),(1295,4041992645336390696),(1297,4294759099380866698),(1299,32140284588),(1300,9022687090401449),(1301,15188925001),(1303,3320853824136366216),(1308,1034912703361620658697),(1309,1737314440083822105125),(1310,61165733),(1314,16662522088653),(1315,2180108992820036002349),(1316,1840990801943611913),(1318,7188074471636504),(1320,67224272),(1321,4204404532080103562),(1323,1921853866328222618151),(1326,6415528092789809),(1329,1737170251434220868105),(1330,8989227832695505),(1331,4259608949863830696),(1332,8811376986659482),(1333,2198555455842092605487),(1334,1570080235831084737141322),(1335,17209454072986),(1336,28507736741),(1337,2272956331814239162006),(1341,30254925941),(1342,17555872135369),(1343,2069716689086887008295),(1345,15829952974475),(1346,1116640152277191303955004),(1347,17626477223095),(1348,4584082397619377831),(1349,22962928652814),(1354,2021525393510518287),(1356,21246280216),(1357,31870771877),(1360,28104034969),(1362,15691842144905),(1363,8459669889669728),(1364,9295900658642953),(1365,9021793737202345),(1366,1211133598724467105757225),(1367,15829280312975),(1368,15487154064516),(1369,12885122160547343),(1371,7754605910900374),(1372,51025052219),(1373,1035019521535271521807),(1381,16452052925583),(1384,17622433623208),(1387,32125833383),(1388,55408792),(1389,1737170469836129591343),(1390,14664679641753),(1391,1736990112672211292710),(1392,23380213666324),(1393,8811378329097365),(1394,2198483185216870440456),(1395,8988608013636778),(1397,125525),(1398,25091881586725),(1399,22279761463817),(1400,32262652480),(1407,12805624387215),(1408,17622441763021),(1409,34418825881),(1410,4088545417140809),(1412,34150121601),(1414,61164169),(1417,16245767640260),(1419,13449243306270267),(1420,32677943980),(1421,11978432910473),(1422,596053197844496596880902),(1424,2273762495512464905),(1429,15490522110117),(1430,2227128405556388515493),(1433,13484426195398185),(1435,23395376777),(1436,8458293872984109),(1437,51159276105),(1438,8459669873147949),(1440,32805065412),(1441,7226772281185930),(1445,2171499380147937171098),(1448,292691653196186262622231152794),(1455,2198555455845058501162),(1457,16037456470680),(1459,8740416823355),(1461,7859057904404525),(1463,4512340975054361),(1466,15490524221588),(1468,8318861535430701),(1474,2051487103507484191878),(1488,4619545075515415077),(1489,2365584604088579677737),(1492,26267915420207),(1493,8460704180427947),(1494,7065589270026147880),(1499,4619545076330201133),(1500,17622442811081),(1515,12393708110520397),(1518,4620004879959654445),(1521,34135409192),(1522,4295741783590068783),(1524,10281332988987913),(1525,15417615610409),(1531,4185825808144715817),(1533,4295601049061874729),(1536,55937177),(1538,34418833561),(1544,10281332988987908),(1549,8354667072948872),(1558,3393192740784201770),(1559,9023998512915052),(1564,17479759387694),(1566,32124522121),(1568,30659676804),(1573,1035020967604187580937),(1574,8947705400836173),(1578,25813921849),(1579,17076115548),(1580,11842745355919),(1582,27291900075),(1583,27702433451),(1590,16523999670961),(1596,31321316519),(1598,9024747328854187),(1601,1700385279739406917256),(1602,6909078241572869),(1607,7259952758678031),(1608,11565310743172),(1609,13378873076253243),(1612,31326309001),(1613,3910831337905670),(1648,27694538374),(1649,45656349257),(1652,28642218644),(1663,7826077127374507),(1664,1381111266239533025348100),(1666,2365586928871181183017),(1669,16521178972789),(1672,63012993),(1700,21585846884890),(1713,26865867333),(1725,17556672978634),(1728,2365441266812247371821),(1753,2365441970774567067693),(1754,27425327748),(1757,4620287392188786801),(1759,16520376848465),(1761,8354456611933320),(1762,32531375765),(1763,31586339477),(1764,17209723298955),(1765,17209721459866),(1766,16868545252552),(1767,32125832847),(1769,34418825929),(1770,16383207117454),(1771,27836912270),(1772,2355930651352679134358),(1773,213845),(1774,17487022115502),(1775,27026076295),(1776,40701060),(1778,14664681484441),(1780,1025201040409753293830),(1781,41757838),(1782,9056771813760168),(1783,16519559434782),(1784,32002907853),(1786,17209454057099),(1788,63530651),(1789,17487009743472),(1790,34154315905),(1794,5318195852086909998),(1795,203557),(1796,1035021001272032513551),(1797,26486067365),(1798,203589),(1800,529930752651280512196105),(1801,23801450149),(1803,199467),(1804,31317905573),(1805,28506688165),(1806,27432946341),(1807,16518490708111),(1808,31319218341),(1809,59857061),(1810,64316069),(1811,64313509),(1812,45174949),(1814,15897598187146),(1815,6133923488812677),(1816,201515),(1818,13659239540611112),(1820,2217886738614036568218),(1823,16524813650088),(1824,64311461),(1826,44124717),(1827,44912805),(1828,199463),(1830,6556823552086183),(1832,156453),(1834,49631397),(1837,19633345156),(1838,30256767129),(1839,31316855428),(1841,59853357),(1842,2273154701721233337481),(1847,30255718093),(1849,12530075127439),(1851,1913118077396995599),(1852,64345812),(1853,55385737),(1855,23395376774),(1856,26757124263),(1860,16039733695110),(1861,47011495),(1862,27017947271),(1863,27295065591845),(1866,31455797931),(1867,16517551181967),(1868,16105367754383),(1869,64349417),(1870,125675),(1871,8812409389685402),(1872,151333),(1874,16104159270543),(1875,31319215759),(1876,27425592964),(1878,14678217186379796),(1879,10492233063878159),(1881,20493313791503),(1882,34556993216),(1883,25010198699),(1884,31870771879),(1885,16036111404687),(1888,22588495497),(1889,16311526185131),(1890,4511425704497862283),(1892,2254760801820231104557),(1893,32946377416),(1894,16524545476653),(1895,16868545252520),(1896,16524545215656),(1897,15828877659785),(1898,16172475043465),(1899,8953355323399339),(1900,8142874722520726),(1904,28641167508),(1905,10280717870190629),(1906,13378874562885692),(1908,4159742557854264),(1911,26268053304887),(1912,196477),(1913,215893),(1916,213885),(1918,20574442630),(1919,4476399079684151),(1920,26268053337143),(1921,28637738137),(1922,211839),(1923,16309915047562),(1924,33335828),(1925,30248350868),(1926,30249664153),(1927,17556010557156),(1930,16524545479340),(1936,2162420405603339433626),(1937,32140284584),(1938,13378873078350395),(1940,20075359783428),(1941,34290390244),(1942,32405565645),(1943,27425576073),(1944,51304791607),(1946,213819),(1948,28509049029),(1949,16452052139151),(1951,4511719954354744),(1952,28636704409),(1953,2310319408299407416),(1954,25855734098488),(1958,10281058111080964),(1962,34418833624),(1964,4512343402786872),(1966,1034821363151667218948),(1968,13238135590776361),(1971,33200091796),(1972,10915271776422937),(1973,16868545243304),(1974,22588494470),(1975,13378872677529133),(1976,13484426471198808),(1978,65894548),(1979,63292105),(1980,67224265),(1982,59089049),(1983,16863704746628),(1986,195711),(1987,3392910653373043239),(1988,2365785583556799864507),(1989,16524545200300),(1990,6146716136868451396),(1993,16868546303148),(1998,14045661966473),(1999,58818718),(2000,64343764),(2002,16592989691590),(2003,4511425704498387076),(2008,32927468181),(2009,13764333998724),(2010,13770376155782),(2013,27425578628),(2016,24206461151824),(2017,30655221957),(2018,23129574037),(2021,4042414440107233311),(2023,14868144796296),(2024,28636689032),(2026,41759374),(2027,539384709837193783826472),(2028,14112764529796),(2032,28507738309),(2033,33191962760),(2036,16383207118025),(2038,65923812),(2042,1211282129273552777613488),(2043,67224280),(2045,67224217),(2047,22347263265284),(2049,4331880818486633127),(2051,9024755801378020),(2053,32928516740),(2054,23800393865),(2055,31452649643),(2057,11770663865476),(2058,13764332950150),(2065,4512342585667097),(2066,32123738283),(2067,130177),(2068,27563998868),(2069,66677879),(2071,8811953025044),(2072,17551303479983),(2073,62227115),(2074,17624591612111),(2076,4185967233640484909),(2078,185157),(2080,29578589844),(2081,108637),(2083,23376050819604),(2084,185125),(2086,34154332289),(2090,39895583),(2091,14321487285423),(2093,8213862748890262),(2098,66699393),(2099,30120405600),(2100,923708835994003573764),(2102,16387099433670),(2103,8807516237332),(2105,8388202029718660),(2108,30249677481),(2109,28639065753),(2110,27425563245),(2115,32264769641),(2116,14246310649476),(2117,16524007557193),(2118,51304791611),(2121,31328406153),(2123,23380216818244),(2127,11439874102266884),(2129,2021204812185488911),(2130,3947871807229455),(2131,1811173830294194124847),(2132,2021521471535075338),(2133,16383207119502),(2134,5282166917628467244),(2135,14321487269511),(2136,10280714513697289),(2137,16103487917711),(2139,32274487473),(2140,15415752863784),(2141,58531465),(2145,20969114578953),(2147,2021521471535075343),(2148,10351839440555526),(2149,9292596612697092),(2150,20218434833935),(2152,6489096157701104168),(2158,16447352950406),(2159,10351839440555529),(2160,2003119425784651268),(2161,16035036089990),(2162,12530342776457),(2164,4023837646518253609),(2167,12530342776463),(2168,16448428265639),(2170,31320526473),(2171,8385998717784711),(2172,16036109831814),(2173,8458420575052303),(2174,8212346883627145),(2175,1299467443392221702),(2176,31317904009),(2177,16036111405223),(2179,2227128405557598311079),(2180,53565575),(2182,9023786602033325),(2183,11567326368388),(2184,16106306754186),(2185,62217387),(2187,2180937797416389270180),(2188,13287735251096),(2190,8176613294420616),(2195,51304497723),(2197,51337849910),(2199,30256766665),(2200,64072345),(2201,53565093),(2203,14039194305081),(2206,26887659145),(2207,28641955993),(2213,14664681468548),(2214,4403832715785852970),(2215,16383072345223),(2216,28504549952),(2217,2254760801407108962349),(2218,7755155661992082),(2219,13273320775538780),(2220,28627506310),(2222,23395376773),(2223,26887643753),(2224,13764315349561),(2228,16522780684400),(2229,16517141946425),(2230,32405560001),(2231,55915125),(2234,13766487773828),(2235,32267889264),(2238,13767695733380),(2244,17626476174523),(2245,4620674413153048202),(2246,41496673),(2249,4186389996668012696),(2250,53311636),(2251,58801304),(2252,2364576187826636355620),(2255,4294759446740548746),(2257,32927468164),(2259,28639063705),(2260,27426903684),(2261,34284612289),(2262,17273598334602),(2263,4258022895184278041),(2264,2180901626364667392041),(2265,27020186634756),(2267,166695),(2268,10386271933336068),(2271,12805221734031),(2274,3898195765886259332),(2275,16524545202344),(2276,8458007310787081),(2277,27694540431),(2279,2364720687567690043964),(2281,25013085842),(2283,15490524213401),(2284,27694538377),(2285,16591650660033),(2286,3754080438353204356),(2287,16042559885449),(2288,4620674626171291855),(2291,20080190573060),(2293,20081801185813),(2296,7753505991897737),(2300,6561154026617987628),(2302,15418978271790),(2304,16317849100968),(2310,2365441265849369393197),(2313,32405557953),(2314,25140474510),(2316,12736898866825),(2317,10386267629963780),(2319,3392558803611570697),(2320,9023997994891321),(2321,4042414852424096799),(2322,2364576433708547995689),(2323,4295746327954907708),(2324,9056771813760172)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31939,get4 s31939 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31939 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3187de3d945e301e803a01b844e6b79b46123c71212c848e15545df627844e6324533673844e67b407f754812213d9ce64e3807e8ae40e333c804610b80e213e853216445c3630989e63398ca2d3a3f1164d9ce64b99ee67c98865f49ca21664533011891e13c8531156d0da6c44533011891e88181228c597c601145176a8850f3a19aa9141d8ca3a198d113ec42e247930613e40e310b8cf201180e213ed9ce13bd92e67b84e35f484d73e98fee105c71a15640e310b8cf229880460ea80e210584c7658998e667998261f803e166807a123cff23daa195105c42e33c841611fc03a6c49ad26a58b420a5441710b90da3ec8f6e2d3803a33c841601e80c611b823a6a1446f4368fa63fb8b4e00e859a7ae87126b8441700e842e62d989e0a5c7127ae4267253a3c258440e3011891e023c12213d80aa75d99c2061807f8c5893a1a99611011c04602380e2099911a11f8b6a6159c426d0807e0cd835e0bb99fa00593f901fc046038826601f911a615884a225876e1239b1e6d0838a0ec853200f8c0a67e9aea40d90460208b8e3bf42670238046038807e66982660cd8296615987a67e83467919b410fdc04e09242976698c2235680be0d094060fd99fa2e79d4e6eba005099c0e2023804601f8266615846e697987a67e99a61218416635944e6d08b8e0a5a36e3e644171218c2235684ee59b8f9e1ad9bba31d426766980e201f841667e82666cc808200e884a2259b1e2d387ba834446f038808e01184d68894417669803a02380e2011807e1388bae3288832099a15e0ca83a26d082964108fb28f3426710580e3023804601f9b4e0389b4209999a6018847a2d68266669847a11b87b2615446f09999a611e884a11b99fa13184fa6cc44c70659a5e21288866c78c9212d84c663544fb35490ea40e8c0a28944c713b8d6e565908a1ad858911bc0be1388bae0e2832a70580766c7a39e302803e84f42670659a5e305884a1108266615987a67e834661e99fa2e3819669784423058b2e73b98d613b809667088ce6cc8d223179d1e44042672cb884a28a8fb23ed90423d68c0a3179b1e34888866cc40e3023804603899fa2e78d666d3876e66981966978c16110846e0cd955a0d0985613e98d67578fd609984c66c74267012826513ecd6674b446f1db99a60659a5e1108b422e78d6611b98d622f8fa25f490da6159b1e0f484c71ff8bfd11bc76e6698d6613b84fa6ba846e61583d2131446f00ea1623ec8f6e11b44fb0f384c741f858d11bc08286541971358c3a04440e30238046359807e13883a20538585023c04601f9b5602380e244698560659b4211b99fa0d78b82615884a22388966cc9b1e8e78d0a2cd823708d8c0911bc04602380e2102c38a1234197011808e54d80e30239b5601f99a60389b4206599fa22388960a59b326c7904234287b643c81a50a5cb3a212888e2259b326c7804a29041976d580e26d08b826698b3a023804601f884a0a59a5e22388966cc9b1e342804a1ed875240d904242c90f25598bd663581965014297102808d038d9a6038808e6d5804601f884a35e8b5275c99fa0a5860a22388966cc9b1e11b985619f83d237a8402161a44a13998d6229921d11bcb4e012834202087ba8dca191102c046132a225100c72e1644297011808e35e80e230b9e29099dc0e79440e30238486011408f011807e6d3808e10b80e20999a5e110a331099caba10b81225e897aa133826d045c04a87040e3023842e6d59b4e011807e2129856038811669780621db9b422cb8cf60a58b5a09942971db9b4270588860e29b3267e821b1f190a9045d8566d38c12011807e2129c2667e821a6d08b2e33d835e09997a25ea8115086dc4201140e361599a608680e267e411722181166cc952a63540e36d583426d3808e1109a5e00e8b4210b80e287098d5038c04601f97aa5e8811613498ba0389625045c4d20488115038c4d2038421b6d3808e669844269781222d0985610b9b56011807e21297a25ea84ca0869b425018116099d8560999b1d086c08e10b9b4e1109a5e048804613284222c68b126d5807e5e897aa75383a26358bfa3649b3241e9b1e045c89209b408f6d59b4e304804601f884a0239b422e08cf632790fa4409c2e42c9c1a045821a61582961009a5e1829d6632c98d6228809613999c1100c3b6552845e2dc8b766d69b1e3fe9f8a646429701583b65e897aa709809e6979d66635955e137992203ea1ca0838a3676c421b0459b5601f884a327910270690ee43e9c9201197a25ea8c0a6c7821a67e835e35490d28669b32126860a635886e21f845e67fa37d086c0460e2847a70541176d5807e2128c9e4409c0e43e9c2e72480466698a2a61581166979d66635819667e83462784197137839e02599c2249a279045c07e2128c9e4409c0e6698a2a61590ee43e9c9233d811667e8346069982286690da1e880426359b1e048991a0259dfa7da41176698a2a61580460e784ca76a8113118a01d) (ReplayFast.packedGroup 6 0x1fcb428fc4033011807e038891e00c99626a99aa22d0803a6a79d52017806663b9a961f083fa43a8fa640ea3d61d595d66aa403301b8d9e24781221828792105999a6658b2e00c987e12c80ee66380661c696721558ff288890ee2c483fa1e8877900cd99a6658b2e7548032017806663a998e1f0a1a243990ea724903a22e8b321d584c6668897673ca165105c06e247844e1059b3503bc7c203b44172ce844e754805e01999126c487c222ba1a1038c07e011842e14a860a13b80e26d19b2a6ce999e2d097d21f1803a3ec8fb63e99eba4168f6e42d8fee1c499f20328bd61539ae201d8b7e12685d60cc40e3011860a10b80e266699966648b2e1f1a1a242d8ff610540e3011860a10b80e26c99b3619fc7c62ce8a2a824a1a1185c4f64dd44ef011807e10b852a1828d9e02f84ee0be83e248a452b6589aa26a99a9e2d097d23a18fb66aa90b60fe87a21f08c726a544ef10b807e011860a13b86166d19b3a6678b2e14a4617182861666698ca6cd859a7288a29185c60a3048616665987e2e084b21668fea42c8ee632b46171828b425f48fb63e990b63fb859a63185060fe87a21f08c7263044ef011860a10b84ee138db46138999d14ac03a19f44ef011860a10b807e13b80e26cd8b3a28a8fb642da1a238a87a21f09b4a31c9b1113bc04601f8d9e247812264b84f602a8be206188c65b9860a24782761c692f61a6926e48a848f6e59555038c0e2011429714a83221a994ed01fc046247812201f8da60a5848e01b96f213b9a9a6a8974a6a98cfe304952a62784fe09b8aae2b8954d13bc04601f8296123806e020860a1e488ba3f18f6e1ce844e3048616664952a22884ee61f473b6c9999a00e80ca164c7a21ee942a6c444ef011873a247448f020842e1239a9a6589aa200e97d23ec90423db95de6a5942a1e880c9123c082182846e6d19b2a667803a5f48fb24108f6e57780ca6c587a250a446f22e84ae4d94297011807e369891e0a59a9a6589aa26a999ce123842e11f989e11b907a6a5448f00e9a9a04897d23ec8e864108f6e6aa95de2d59a96019942a1e087a244d848e4de989d123c4f675da3168264297011807e247829601b84c611f860a369891e11b876a123446f0199d510a5c046182807e369842e13b859211b9b46667876a0a5446f10b804601f860a369846e1dac3aa48a446f011860a01f8da624785e211b829650a9b266329baa87d45e361f853312c84f24a04297182803a11b8b425f4942a3ec87a23db937a0a544ef011807e369891e10b860a13b808704884f602a9d76061a3161a994a23c6407f011807e02199626a89aa600e8b421788532870989d14cd74a5d3891e04884fe7549d6e09ba2ba1b38aae1a6961104ac19e070408704a807e298804614c860a02187691e4db46113999d021c60a298853248a891e0488cf202188a21cec4fe4e3412b01f8082011891e04885e201b96f21ce99626a8974a6a9803a33e8c1204a989e86684c27088fc62288f6e62f80c608b98ee0a4829e67f920904ac73a6a89aa63048cfa5d2806e5bc891e0489d5204a84fe75b826e8ae869a1b38aae3c6412b754805e0059aa62fc812a228893a1e4849a75ba2ba1a686ce58447932e49c0a86f473b182873a1dac2fa1da98ca5f29b461d6a1991dac06e113999e22e84ae1d6dc923fa871a155473b247812275480160178086228812a2fc88027fb8955021c06e24786166d1808630384fe1084617113999e304808504ac94e04a9e15178ca6210b85326589aa26a9803a6808b423048fb64388db274d851514cc42e1788d2a10b8532178db4666688ba00e9d42680453310b80e26678c122e488ba12b8fca72490ba3fa84fb32b8ef215240e310b84e101fc04601f80e201b84fa14c9aa26a98cfa316950114cc04618284fa01180e201b84c601f95021ce8c5a66644fb01180e201b84c6298891e0ea847e1239962185989d123c60a13e998e667987e660803e12344fb01b85e2177447f04880aa11f44c714c992d11fc5a613d9ce61af8185038c07e011842e038847e13180462ea84fa6a88e867679aa913ec60a48a447f247930613e99ce34a99ed038c42e01f80e211f84c767399ee67c8d02164447f29883aa11f9962666999e34084c511fcbaa298804611b989e1458b5601e8a626a5a11687f446f182803a11f8b4e11b82970a598b5038c07e011891e04880e2658999a667992e34083aa13d80aa75d998206187121a992f5038c42e01f804600e80e267399ee67c8d022d0867f1c69eb9038c046247812213d80aa75d81868c586a6038460b34a8d166d140e36fe804501fc04624780e201b860a658999a667992e01f98b261f84b213c8c5a52a407f298998e00f999e6588cf2247807e0ea987e660848f01e848d182c046038806e33c891e14c867e62c85de1ce9aa213c860a63c9a851cec04601b891e62c85de17886ef13c98f119fc04601b8cf224783aa01f85de17886176a89a86182c07a00e823a)) (q (ReplayFast.packedGroup 6 0x3698085067cb422e484ae13e82d1038c04603885e201180e218280322478122067842e5bc82de5b8999a5fa876a177873a0608d9e66587d238d99811ced87e1268c1264b8b921cea199177c91e04896f210b96e207042df5bc842e221891e048844e5e29b120128b4e1da82de13c84ab177a1c213142df24781225bc842e113978a070c4fe1da41a72d3804a1d4a07a069419f01185c2038407f01f90fa4409c9270390da60899e2000819b12ba191038c046182803224780e26d1999e1e4984e2d0804e06698ce0678d9e6ce81c267c82de2e38fbe3e98801070c09e2929b164368fb63e990b63fb81c212682961e88bd62df8e360cc85d66b841c3152871213c9ae20e994b5067ca620609b1667c90da12a8411066c04600c80e2613891e013879201b97966679b46182819a67c819e1e587a220287f66ce9b161ef81a5067c032038984e0258046247812201387926678d9e298880a6c59f6601290da0898fae3e1802e77e819e0709915066c08e06640e3011803224780e21dec06e754804e5fa844e61240e3011860a00c842e038999a5fa8c121de987e1e98d9e6658e3666087d264b8f0e55d47a712c8182202992e7049576228871225399827fd83d603f477b038999a00c97ea5b896e6011860a24787a6066877a64b47a700c80e25fa80966668c12011814610b860a2478d9e023880a744992e7d983d62e484ae7fd99822538712228854a32c90ba3fd40e310b8046182803224780e21e98d9e1ec87e221598ca85199ed215c82a1f884fa200482b12b84b26214803436880220a87f67f0875e257482b630a14667848035ff984685297cd1f8cb822e499e91ecc91e10b87a61ec984a6cd8e366b787d30e992291ecc12213c8b4210b87b24369822010928212c97ce630987602787f68ac9fc11eccc123e88fb642c90b61ec84b26318b8286887a23b989522288ca91eccfa63fb94b613e854a2e0871261183a66b647a729887a61ec87d26329b121f7e19a75090d91f4c4ae2e48a6213e90da85198c11ecd9e262190da12c8fa63fb871a15247a7298818260f97ce43684b23e98fee152871211fc4f263c9829038c046182803224787560389792612847e1e999ee1dec4ae13f8096048963606388c61de93862ab8f151e9c0965e4842e247812213d8616060818e6cd88c62ce877a2ab829e25799121e887f6010a1a28249a0111fc032612809610b8046182891e367808e2989d1267b9b120f584ae4369ade3e987125d640e3011891e00c847e13f891e18287560668b42051842e0388ab62ab829e25787a21ec87a612b94b65558f151e9d9ea1e9a1a21efe09243647b3298880a64297fe68081cb2e484ae13e40e3247860a1d5819a051812203881ca1e984ae52d83e258da176025818e23187791e9d9e25ff87f61d2c74a7d941cb304891e1d5842e04890da3e88fb63e99c9242c8f5a3fb807e2158e8607297065ff963609d879b13896a1038cc12051842e29880e24368fa23ed8fa672490b23d68fee01f88563a181ca5ff880a1e5c0960a5c8b203d419b048819a13d861602a818e231877a2978ab62ab82965558f1a8c58ede2ec83311dec27667f96a11d5dcf65ac44e31b3869a6fe447f011860a00c891e367808e13884fe11f44fb3048fa23e990b23fb84f9138ca62304842e2a28ab60a7990a6808fa23e99c9242c8fee3a181ca37799f511fca62051842e247812203890da11f8fb63d6807d038c0e260f447f304842e43688563e88fa672490b23fb8e8611f81cb2e484ae072854a77f8cad11fc14624781225ff80e358d880a02582767d99dfa0a8408f0238d9d00cc04600c80e2369847e21299626a89aa66a68cfe30484e210b974a5d3891e04887561d6876b2ae826d1d6c4fe24747576a89aa66a68cfe105447f00c804611f85e31e485c3053806d11fc0e217099926668c125b880462478032182814e01b96f20488aba09b847e64b952a13f987d11fc60a369891e11f85e1170c0e20118032369860a053806e1139b265e2891e5bc81222ae826e13bc4fe105c5de855a1f5038c0e201180322229aa621299626a88c1233e84e2105989e2d0803a13ba1c267344ef011803222280e213b452b13c99fe75b44ef21299626a89aa63048cfa138842e5d2974e13b441710b974a5d3891e0488415138cb4285697d1038c046182803222280e201b879213885c2666987e30484b214a992e2e488ba1cecfca72490ba3fa8cae3bc855514ac88a01196e214a806d170c04601b844e17784b217099ee1d688b9170c88a011806e113978a14ad6f213bc91e04884f209b44e301b96f2247812213896e210544e301b96f22478122113978a105c4fe09b40e30118032212888621c888a038842e18284e1038c42e182891e04884165b996e2666998e3048b3e31790fa3d69c923fd88ba166992e038987d105c42e182891e048803a6808fa23ed8fa67248f5a3fb88ba16685c201f978a5e499ee038c61613d99fe0ab96a1) (ReplayFast.packedGroup 6 0x127854a3fc8fea3d3849370b89e111fcf0a3b9a0ce5a6913a6c642d7018815210b9292182871260a9ae211b99d508ad9f66d49642696408f02380020189b6a011860a0b581b208a8d9e3c392f64a086b21e2422b000806208a808d105cf0a4bc43fb01882290b5c062419822a0a5c296611837a6b642970e0837e60a422b0cd9cbd023c002011860a023822a367922908ad47a023c3960e3808d072d8b66b7892268c41b350384a612898cd038da4e6cd8922631408f367860a1d180871c692f5000c04624780020cd808665880e202381b26739f0e6a781ca6a68da66a89aa633e974a5d38122053876a13b806d072d74a5d3814e0fe408f02181ca6a68046038808e10b9aa26a98cfa304996200081b26739f0e6a799326a5804a21485e506cc046038804e2478122021974a5d399620008336027822a03c80fa00b9bc26a78a3677e81b208083725c285d26a141cb038808665880020cd81ca6739f0e0cf9a9e6a19d120258295072c086038974a5d39962000833608a81a26a783726a140e3021981e01180862479962000834267383766a7836e1bb9a85021c0020cd8046182808610b96f203881ca0b584c67c3833a0d2999666096e22478eba0fe8da6580881d0fec1222ae887220299fe52942d7011800202180e20728336247809e013812203c824377e9fb1072c0be10b877a24741c31139b35021c04601b814e011860a000833603881c2666808664b9f0e0d29996660993266382420a581c9090d932663999a0259d12072cda61e99991021c04603881c2667999a30496e25b9860a0008336247822a6658b820df99820689992021987e12c88a632c90b23fa871a154408704884f6124861676a8085070c04618280020cd891e0da83620ce81c209099ea67599ee64c99e20728297744880a02880fe7fd824e253a32a23a4243011891e000860a07083620da804e0cd809e08a8d9e6ce98c613a97826b681a26c888a603e9baa4ca41a3027804e068422b01180020cd891e2ea84f276941c30ce83620da833689e81c267a99ee64c880a67881cb36987a667941c302484921759ad9067c19e5fa8382665419f0da836661140e300080320118336038819e66697ea0e099962ea8e8676799a1067c0460008032247836a0d9836211f9845038c04600080322478d9e03897ea0de86ee66040e30118d9e000803224783660d8847d021c6be10a40334df83660ce97fd000c046247812200c80025d39aa25d29aa66078c1233e808610b808e0389a9a067989e54a84c613c8769067c42e023974a5d3819e24740e310b808e6a89aa66588b425d2974e24781222218872222876a6a5804a1d6852a12a408f0139d522474087000804600c981e01b80863699a9a0539aa26a98cfa3049962023989e54a99ce0389a9e64c83ae6a5885254040e36a89aa62d0822a6a580e243a8e2a0fe9aaa1e88c71038daa23e99822145804226698ed023ccfa2d087a66a599321d29a9e1e883fa3a190ea6aa8fa6266982201098ed021c04600c8002607804e6a89aa633e8c12658808e021989e0388d9e6a781c202799ce1309c120b588a21e88951070cb4229282966a587a209090d9038ca620609a961f799cd023cb42212888631795da6a5408700c80026078096011804e6a89aa66588b422929a964368fb642d851602187961e8880a0fe9a9d021c00200c981e011804e24799626a88b426a98c12367808e2028b566739f66438a2963f04003011891e18280e23698002021879207296e266481c2855a1f661f41cb0218792011891e0388da6000860a113978a6c98416070d6f210b819f04881c1021c04617080030118032247800210b877901fc74656340030388da6011860a00c891e000999a5fa804e6678c12664807e61f88a654a931e4ca992e2149baa0278a46663407f178922a0e9819e660400301180e2369860a00c808613880026d19b2a633922a4c788526c599326cea14a67c83a638d9ae1000c04600c80e202184e218284d600099ee6328b92851400320a8c1214c807e64c87e213e9822000854e3fc8fea3d390b28648cb2229988501fcc1201f81ca678952a630453320a99e62e484fa43698226c3804264c8739135c4e2369860a24784d614c98c9135cb4213582d1177ddfa03c44e3369860a24781221d580961779b466ca879a67c87a66c599326ce874a1e882d612696360639fd213889ad1d2c04e1d247a7214931d1e6d22a0e99ae2067c74606745df2478da618285de178c5e212b99e65288ae24ce473b6c8990e2668e2a6cb45e313f9281072d0da21481ca67945df369891e048861601384f6025802e6f0a17601b9d164ea829e1e642df0e98745067c7124bd408703880461828032610984a61380865f384b2229854e3fc8fea7038f7660880020018161021c032011860a0389842612984e06797fe01b8da62478086611822a60f812218580aa051802e48a83ee13d80aa74585d64ea83328ac898d08ac7b608a4087))) (q (q (ReplayFast.packedGroup 6 0x51484ea0678fb9073cd2a34c9b3506bcada06b41cb3ff9bd5026c002011809a0738cca333814e01ba04a4fd84168b6827e36b83560e586b606481c909fc416053806e333a04a4fd87121d1814a2b58aba3b5919a0a4827e17044171728085073c09a01181ce8b6a0c909fc9aa00441cf1729611026c4ee00081ce026a2663328cce1d186b612281921d29261038ccce1aa80e21a78ab633a802a377859e37141cb1d28549026c04600084ee073809a0218aae53e861636b9ff62ab94fa03f861633c8046899875e18a8aae3328cce18e40e33328cc23338ad67878e6a25b89d609f409b3328cce018a26603883928ec874a8fe8aae7fd90321d780f60268dde17940e3899841636b83363328cce33c860a0388e36072838e1d2a3fa2ab90321d792a249e92762179271182ccca3308cce2b588d679da3964e393e209d86ce0b883ea39a9b968e98dde371441735894a21c68415073c73a18284ee0008046073875a1dcdff688c87451d6e0ca01147577068b45073d47a36b875a899875613a84aa1d28bae0734757018a0ca2b38aae7fb893a27089ca274874612280ba6f082a230c87564f9475b2339e761a9874601899c202580ae56886a6253a38a28d86311d2c74a624849e62147572c38ced1cec0461ce86091d2c4a24e4473b514a0c91c5d7ce12898151c4d78a10e800d18ede768e582768aa462b18e82960728e3603846172e78be9182c0461c685b1179dbd61c683f916ccee64be44ef00080462478c3a04884ee16ca0ca333a04a1a7a22d16ccc3a2b38aae7fb89c28ed8c36140a22267fa22d13bc0862ab90327fd84ee03f830e0678f0e53044ef0218aae247812230e84ee3338cca812a22e30d8e720a094de7aa44ef02185b602184ee2ab90327fd891e0c38dae24e85e60f8804e03d9f3a009842e185893a179812230d830e0cd9ff62ab8ace33c862e16c860a2a182821d78cea126871a8a89b3e67d8b8e3f346175df8e2a5e6460b2ab9ff62a0875e8aa45e730e8bae54444ef2ab90327fda3260c3cd6252840873c3841501fc0568874003021807e01180020c39a9e13b8541178ce2a6aa85b77fb8a22377454338a9c826aa44ef6a79aa215094526a98cfa13b9bf5150e09a13bce2a6aa8b7213b8dd9023cf0e023430f02185420c39ef2301430f01f80020e599ce0f1981e15094520cd8aae0219aa26a98c120118cfa0c38eae6fd430f020974a5d3830e590849a684846a384454301f808600080466a9947a0f087466a19aa233e871602340870218002367947a05bc3c21d140873678da601f9aa26a98c120118cfa0008086251892e05b83570539c3105bcaba2d79aa65d283360f1839660799ce58480823ab8bde0c396423b7849a1309a1227389f227a9e566278c4206482766ec40870008d9e01f804602183c205b9ff618e416f2d783c24f98046584816e2d783c22f68e6a543862905bdeea05b40873678b5e3699aa26a180862529ff616d8c0203f8baa60799ce0d5854116dcd9e6a883360f1839660785436a999ce33e80626da9a123b99641021da860218d9e2d78da658485423008baa673961a6078356168cf0e3c294e9150cb5e2f687f239a8ede3808e2e6aa9f627708dd5021cd9e3699aa22fc9aa63048cfa5848eae2f78ede5438e02021894d0c3cb9258e40876a9839667383c660783365909a122e480826a188a232a91163d3830e16d9a8219685a101fc046000807e1508086170c06205382e5021c086182945220740871828085154c9da29c8edd152cf0a49f416f05b9611150c07e0008d9e2d7814e71145330e3874514ac9ca27385172eea00d13ec12e18544e33c392f5135c24a1d144c748791ba03093010fee2a24bb98d101fc3fa01f80020118d9e18284c60189b6a13884d613adff67bc80fd135e09a1ad84d5138c4e27fd881d138c0f2648a1ee06c854252d44d782686b259b81b20b544c736783be182881e1d7a2ee3779b3e38d9ae50fec07e586800108adae26b799d662d9ad63049529023cf0a59f407f0238002011807e08a83fa61183525ff43fb0e0834e67a422b011800202383fa01fc0626da860a08a851a06c807e52d9cbe367407f0189b6a08a81b2146860a01f8d9e4a042d73c2959901fc0626da822a06c851a18283c2072871201f80626da8da62988bf2182822a0f081ca1c481b214684c624e945256082d655f957a04f885e5959585131c7468fe44ab3c28ee6567422b0189b6a182811a054842e1358d9e12a822a48a44ab1828f0e12a422b08a94521358d9e182881d08ac06204681521358d9e131842e6da860a08a84e27bc875e70e84e9138cd9e3c6860a13881de53884e908ac06204681520b884d636784c610b9b6a08a94e262089862649fee3c684e21dc84ef7f68e023b7422b367860a08a8eaa13acdde8bb9b3e67d9b4a6c69a5a2cb8c161f089dd08acf1a3ab84e26008dde8bb8229138c62e1b68d5d135c4c6018864d131c11a1d182d512ad81661397fe) (ReplayFast.packedGroup 6 0x46938e73f815224d827601780661ad82a22ad8dde11f421761f8442624410366598460d099e902cc13e051800215d857a08a80460618d9a584a3fa040830e0a2894e08585522b5800214780460c983224948b0e2c78e0a02c886a28d8dd618d98aa141985a12f9ae1085c5522b586da38382165398a36357428b1548ad60a2950e38382163a989ca539428b74083263828b61040c00215e804658485528fe8576168813e0518186366851e02983e609997f6040828a24d87da1fb99c206482761b682f229688460a88b122668782898863662a850e12e98590bcdbb20a79d1a18c9346468428b25387765508ab6357828a09d81d60a8410301180020618d9a15d826615e96122b581022968a7a29f88c62348ede50e894d099e27a24da3b1040c00215e8046584822a5738186366857604f83e60bc810273f81921b88d5e02b89366008bba0998dde2de410300080460618d9a15d813e15e96120f985a25fd87e208aa3fa57380a61548ad610b82761b6840e0a78a863b484ee24d99c20408a3614a86362ca850e12e82fe6509492605450f67a992e0dc99d513bc276584894e232817e6eca2b277e8a39103c04658482760a88a5e2ad8ede3778b7a79543e787786da14e42f315482821b3a312029963606489ce27a88c66ec8d5e0a79fc508ac002118804608a856e75b82e2011422b13381868d4804e017846288481121609d6e2c6961263ea3120cc9fc618b83e5061cd9233c822a6d19b2666681866948c1a0bc857e15e856e884a1c667b84ba10398ca54a833e1cb9add103c57a884856e4e19cfd0bcda523068d926c997925e28cf20bc849a158856a884840e67b84e663288a654a9c220cf984a6b7804e03e87ea20383f608f89f5103c56a87c86d658442f30bc85820e8840d0bccd926c9842e15d82f2103d9ee12ea3f90bcdd4e2ea9da6632984a01e88a664d418708a999a3649b266d18cf204884628d4a212013984a021857e15b9c5e0449d6e67b8c0e061834254a98c908acd920bc822a021857e15e856e01ba212122a0ca54386b68819cfe0c383fb2b8927d08ac46208a856e09ac2e275b41871a6818508ae35201382f213384623648cf20449d6e16098ba0a083360e883ce5848ad65438ede1b39b9627389f26bd819209a9cf208a87620fe42f3364840e2fc8be62f682f10c3c4ee67c99ca12f98850bcc2f239a961215e856e01ba2120c384aa0ca850e09f42f32a08a7a2998a5e30f84620bc440f50a8a7a364a0ca2f78e7239b9d2a021857a15b86aa01b830e881848a12388e209f885210394fe23f931513bc4ee1c984ba633450f13b84ba110999d13bda561309891123d98e1109a45122da4a11099910c3e21229e8a5e670811a06188da27b956d09fd92e11099c9026c56e58440030c380e20268046000848a13b8b9e09f891e30e81221708cd6123814e1b28425123caae4039a9a2ba8a2e6df448b038830e0268002011848a12384ef1789a9d123cb9e09fcb5e09f448b247848a1239a9d122ce2a6aa875e7d08489123cb9e122c50276b430f038830e0269a9e17880450c3c0020c380e105bcf0e16c40e3026804600080e205b84ee122848d13bc086105c10e1d1416f247850205b43570d0981d05bc08613ba099038c046000816e011800202680e214f8356105848f1509a9d105c00201180e214f947a0d5c3560b8c69e83240e30008046038816f333a0c9038c09a000804614f816e36b80e21239aa20539c4e14340e305b8dae1239aa26a78b2e832833633c9fea1e880e268482e26278fe614c99cd0b8ccca10540e332e80e20b8869e107416f832869e05b8355123d74e2478356048a04a0a0814e29b8666123453f0218045105e3b2182440f3c296890d5c91e30e9509073c40e3ff419f067833a0d49995067d92e0da99e9026c002011809a067835607386b268841cf073814e052a04a2479a2251482e5073c35607386b202141cf021814e812891e20781ce2d787460f09c7d0d5c14e052806e832853e0d5945210594a20bb892a2c38cd914fdba63399bba24a91361bf449f692849e679419f067809a000853e01145e710b841d14fc53e179848a073881e2ab80622b5862a7bc9fee13a94a227089ca2748ed61aa95ae25488ce2308a8602e9bc118ac48a18e45e72478c3a18a8712138891e17981cd1c4c69e1ac950918ac53e2078d2a34e81ce6669b264f6984a0d98eb114fc62a514853e18ec1ce138462b14f81ce207453f2e7853e2d783c22fd9ef2185c746023cf06023453f247853e02185e714085c32ab891e30e8b9e5d5950a3b694a27aa89c27c4453f1ac84ef2478c3a1a795090bcc1227908425067c09a000804606782f2105848a0739bf61dca099122cb5e71f4417140891d0bcc2f201ba09a51483576fd853e16c42f3067850212582e283294526fd81ce2e7827f7bc8bf5067cce66ee8f9606780620bca0ca3768aae5dc945235a9bf634a9a166d2419f2479dae2e7a0ca0739bf6)) (q (ReplayFast.packedGroup 6 0x3328cce0c8a3b20008d5635399c202b9836205828a0648d5a028819e88986b650f826a0c3432383280322088cce0008d5a88984d90a2cd4e35682890c3c49e6a641cf1bc81ce1b9428b06f83e1049c2761ba4033000828a0008032049812278386ca3e242e72aea081008c02280a428b11d803108ac6921a8841d054c122797412758480028198031028c1be000403300081be028a0ca08a800204986b200c887a223821609f811a122403308aa0ca04986b202885522b58032000821609f87461ad801259b939a6e193c22ad829271c412702380a308aa0ca00080320288c6231a888e0b98da9028c22a83280861ac800200c828a0c383de004862613b8daa01385522b581263198c6e02887e67958515028c94e03d80a27958b61049c04e054a2127ce9bc20498a4a2ad88065a08a862069fd90c3c28a08a80860c880310a2c22a83280861ac800200c83e26e184da046828a31982e779582e50a2c152017804e0f69b860048c8274e93c108ac28a08a8002121858a100830e046a16e21e888e122c6b6511430f0a2822a0c38215100c22a826428b00c8566023822b00c818b15f808500cc2360a28032013819e122808600084d6062819e00ca1d276893da1008ba608a9cf65b0974a5e588e6647418b87b9d1206244037688c06203a0b50a2c48a00084860a29e2a2c6a4010a2c4020a242430508241122c0861228032067800235d818a83284e613bc6b659b44e7000808612280320678d7606284db09f8549062c04e14686ae87b811a89e992206287ea82b8a5a29fa3e21d1448b000808635e84e508ada9a52b99e5067c19e6739f0e6a7403308a8032673447f36e8dd9065c196026444387881b1101c69e1aa9c9906cc1b253542970a59a9e6a18386607432b027832a7b643fb1c5981d0d5c39620280568ba432b187a1c90c8c3d61d142e72f78edd0b5ceba092a0b509fc74a56d426b48992165f188fe332921d08dcf0a489422b00c835665842173c182d5069c95a8a7895d065cbb25418419056c6aa87241073418d1e6d1410368c9ade1109981000c0023c18045000c0022078045038c0e256f99d5038c0e20d0a43e66040e35fa833e60a40b317582f100ac0aa2f8400302c800200a8942038853e15b857e011810236681a6878410301180b2038853e15b857e08a40b300080e214f857e053814a0b98002038853e15b8046053826a000802a25080e214f856e15f8046053806e050831202c840e0408106065815a09f419700a80020388046053806e14f856e25083fa0c4410758d8106814415b0c8834612241030118002053806e09f80b21038b8e11f802a25083121e880e214f856e0508cf220584da04088762f590e672490d2101815a43d86b6064415b01180e214f857e5f140b3000802a0388d662498942011814e01b831214f856e83283fa1ad81920c3402b038853e15f8002052814e0b98002038853e15f819615b814e08d802a75b869202c402b0538142011806e052857e8ba856e136840e00a8d6e2eba1e214483120ca86a608587c613b92724c0815a47944ef20ca15d00ac40e15f8d9a221802a1f092161cb82f108dc046038853e15f819615b822b88181a71aaa0c9065c0e214f857e000814a05382e6038853e15b857e0118002053806e05081a63598d6e065840e0c4827e08aa27a2b8848a0d1832249f422b04084da1f19215069c75a038853e15b857e0118002053806e0508cf21a786aa75b82363648886069a27a0c3822a139c72e0a24237053806e0c4827e2b8922649f82fe4b041a721284da08d84e61da97065b9977a0699781139d7025b897765df81a71f081a508dc84a04084da103827e00a847e2e387c208d428b143828a6b6833e66544db5ad96b21da8325123c0aa670402b1239b11000c00200a853e12dc57e15e9c5100ac046000802a14f856e15e857e884a1ba15e806e35b81960c4857e359848a01b8196103872e0a2448b2b8922511fcb2e2ce9999103c47e6cd440709f8216194832212d8b3a60587c651c43275fa984a11098150c8d94264b84b661f428b0a2850d0c4c48a6c942f30bc99965fa838666042f30bc836e0dc98450bcdada0dd98290bbdb3a69384be631428b0d6834666041870c983222c380160bb402b00a800211e8062061857e0b9422b3c294b1061c02a018800211e8152046a352000847a0118186160838a0c3a3f9061c00211e806215a82e5041c09601485dd040c2f21c140b30c883260089c59026cede8c48f9100ac046000818633c822a02c849a158856a15b806e884809a3ab86d61b284e608584da09f8102022804e05480fa00a81061e8840e11f8b2e2e38e3e66799423048cae44591123d390de718831236c840616585ae65f410316881020a2827f09f99ed11fd9961109a4d103db366668e3e67b42f3040828b0d1835e5fa40b308a804600080b214fa2120a282f283243e70a89ece37842f315f86aa0c8830e152421708598c90a2c186366a212) (ReplayFast.packedGroup 6 0x88aaa60280226e980a28b680221a2875e4f48dde4aa8f064a592362f28c526de9f166e040a34a480a254c80a23c380226e991b219b94a27fb81322518a2246a91c64a88e5e2f285f602c91ca17e86da46940a33c3820602880b60089ba617280220c7860e19b81ee0859bde39780b102dc0221b0819602d420700894a225182063c484e1081c0227fb8a2202886da02dcdde4f48269028c0b6008875e19b80a102dc02252889460aa9fee28889fa24a88ee19b8f0e04c814e4a88a9e081860e02d41330089fee28886be04c93d218b92e90aac0227fb8a224a8866e360934109ac62e1d89b09078cee63c193f1065c75e008c26a06580de00881b1029c0de06c40230298aae06580de0058a2e2bb87f624f86da0088ee219b87624688ebe4a6928a0aa8a1e2a88df64a894f64d241970c18023078872a3c9802228c8aca0b79e5a4c8819658781ee03a946651f967655c41970788f2607b944a02980227be893a1b1a3b290a40230088f260788195008cf2600843071ca8f390bccc5231694810bbc20e18882610b7defa28c8aae1ca80a6898980245587f61e39efd078c5c603a8eae008c72a02980167bb8f39005c1e2008801602581c90a6d29a0a5c176475428b28c9f9d029c0a609ac72a4a440b323e80b1099ce66192425337d9ed1085c1ee4774207081821645f9df27b79235085ce5a5d49e0258b92be1b49279081ce5a4b5923e3258c523a88d4106ec2ba50d40a709486fa02991463ce8aae3b8866e06c82761b681ba24f82061d892964a78bca240902a14d41bb1be80a645191a21be80a6451866e094826606c8f3a1b687622ab8ee20858a2e8978aee23b929e4a38ebe4a6928a2098a1e2a881ba37d82aa45c934a4a8906a37294d9085c252085929a4a594564a842671be80a63ce86ce1be80a645181b1094c0a64aa42370ae91f908ad20e505420720c892a7379be23798ec253741b347582ba468415b42599c5029c0a63cc9291029c5c6029829a08140b74a8815a4b8925e45886d281540a70298f264ab40a71719eee0298f3233c8ee219b80b6251893a35f8d8a06c42170a696e906cc66e06c86861af876218b91a236092a248e83ee4a692364818c5a8d841b33968df219b868e10b91a2287860e4a3a24e7ac917e461918e4a692964a78bc22f48bc677c907640b8ca664993ea269871e3738c127eb40b732180b5067d89a4c8419707b91f9062ddf202c92a1061ca063748a9e26240a70298d963c98f323b88c86579866e4a88e5a7c29de202c41331af8761029cd963c98ee20299efa7bb8c86392851e19b8132056d1ca4a8860e374871e40990224b29df21af95724b84133321866e02dc5f64a840a73658f267be866e32180a502cca9e1cf40a754c80a34a882ba36091f9023d49a46440872a78dd22819e85011cc864a840333dba195006c046000c00200c801a02184de023839e61e9da68728bb6029858e36180a21b69611028c4de064853a04c88d9023c03200680861379d4e02880a6023a1de02c85a1023c002021808e029801a00c84de02a85765849cfe1b683322c38bb63618d5a137848e8369f4a320408f02380a70068002021803213780a63568d8615f857a557a1de2c38b1a2ed8c8237a86a606440a700c801a02184de029a1de1aaa099029c032006808613780aa00085728268dc21aa8331028c032021840a000408700c801a02a80a214480b6021a1c6029808e0998da902dc03200680a202a8086871a1de02d85d60a585a102dc03200680a2029c3061d140a300c801a02a808602883ae0e98746062804e046a3b2584882e332802e7d9827a77e83e5028c08600c801a02a8002028815a02d811a73f99c22b696121b38cca15486da75d83324958daa2ec94ca02982ae1df8a5e09482a102dc0a2021803200680aa73f810e02d415b023803200680aa02199c273f80a200080b618683322ed9b9e836933102dc6a66414087006850a00c401b00c80020c880b6027801a0e7987a446a1ca87180861608466168a3fa0a282ee0dc85d617b408702d80320c8801a0e7a1ca76a8002446815a82684aa5f1857a08a809e0e7a1c661e828a0bb832a0dc85ed006c0b60c880320219da68728bae2ed81868fe961206c85528c59d824508019061c03202d83220219da62eba1ca00086aa06740870618085062c3a6185418702d82de00c40b7000832202d818a00c9d72065a0ca08d808615e86aa1cb81860bc418b0008322062819e02d80320218216152419f06784a9085c40606c418b02d832200c818a87841971218585062e0ca1aa808502dc0b6062826a00c80b60e683a20c88216826808e15c86aa1a781960bb8e3617b426b02d8002356882102dc322000a22602d81b215240b70c8800288980322eb88223538d56021854a0fe826a1d1861a0cc80b660d881685387c23c2930909ac26a6a7432302186b2832430f2c193390a2d99e61f84be650426b63184a2693419f88981b100ce0ca00c8822)))) (q (q (q (ReplayFast.packedGroup 6 0x78691c9037c0b205c938a2b7846605380de11d844202c938a2b7868a8d586b23cb9ef205f819e101841e0bf92fe07b930d067c17e17f955630180b207f9afa8af930d037c14e11980b205c938a2b7a3ae7fd80de82192a23b8819e3969e6245f9df24a693d23a58c4e47d87ca4b74477139808d119c0b205c938a1a7814e110c78a12a440378492a10fbd32228293110bfc33617f80c20bf80fe5fe9c9a56ba1de57241ff02c817e55585fe0308d4905fc0b23d4874505cc1fe2ad868a05c814e09d813e0a881461ad93860a6817e4a9429b02c829905fd2ae4a68e5a8ac81ca26c817e4a7429b3b8a21a82641734a9844205c91a107fc17202c829a07f857a3d48f368268dde0fb93d26c241ff0a681721a280b21d18ee207f869a4f492ae4a2928e81191a107fc68a0a680b21d18ee205381fe47c43ef18486024e5429b0fb8f5215e92a605382990fbc68a02c87461a786b63b88f2a05384024a9417305c83ee11d846602c868a15c84761d18ee203a92ae475928e7c2917e05384e111dc14e56e44674a986b602c868a0fb85721d18f2a3b8817205384034aa8a124a8929a475928e2af87ca43143ef4a980b21a2814e11d83ee3d4857a0a6d3d20a692890fbc1721a280b21d18ee210086b21ab814e47c84761d18ee24f483ee48144031a280b205c814e11d840203a86f5100cdde1d18ee21ad8f2a10084665f5849e8339a8d11dc4866f244031d18f2a4f49206100829b4aa860237d9dd24a641731a2814e83d8172555869e3b892a607fd2a24f4829a27f92ae3969f0a45f918a6ed9df2433a12e3a58ae6214929905cc69a83d814e07f857a1a7a09a11d817107fc0b21a287463b8869e1a5869a83d814e07f847782193d24a892ae27f8e5a7c2917e460918a6ed9df242990ce84b8e967e088524869ec24ae41ff12297d612381fe11d442b5a58429135cdd262b441f3c191f5101cf064a043e73e38c050e9cdf23749ee27c2432384481c90a6ca8e4a8417382691f102cc10e0c8810e48184060cd81721a2814e0e9829a0f986321aa8ee647e8ee283293222aba3b6909875e4cb931202c92a10a6c3a60a643e742492a50e9cf0a0e9861e8c643a70cd85f218c841e0f9a2de0e9441f2b58f2a1ac841e89f8dde4a893d27f09b626b19299107ca36107848778181de1d984d5107c33637793d25f092524a297464984407101928d05cc17203a86a622d43231a980ea18c41731218172186841e1418ee23c1875e8bb8aae3b88af623b9ef21d792a248a814e0c845071218ade13bc14e0a644e73c193b5107c41e05c4487139882211094421108485139c17218793b205c861e4648172187a0a9138d2a21f2929905cc10e05c86310c8d31e4c38bd2030832105cc68a05ca2626009e060778b6e05381467e184d77469bc105cc17217c92a603783a74a893824ab417318984064a2928e1cb8df63c28a9617c817217c87324aa8f0a2a583a624189124a892064f492964a7929a13583e6818852e49844db46c91ba58291b5135c3363748bce6b29ed66ae44a33a39865127c49e49f4407101869212844ab2b78299128c10e18c87327fd448f527938252541ff50081fe123449f14b9339123d382592448b5f18465121c14e4d4447712aa445101c4064a944677e59409110c2be47544071a691d60af8406107c61e4684407101810e18ca0f617c93824a844071a792ad100d2c61008dde49993d24ae8406313a38e6af440b37c8e5a3b98dd28ab9e8907ec1fa4029e6107fc1fe4009e61101cbce14b9ab5100c52e49943fb47681764ae43f700988110fbd28e0f9d2ae4a29dde28496650e9c9162f28a1509fc44209f432b9109ae9085c9c608543232a687d5086cd0a086430720e9685068c3a606842df0168a49094c60609441873b9818503bc38203b42ab3bd8d4500ac4f600a426b137848d01fc39201f42330f283f508ac02278542070d79059065ceea34f40030009aad02dcee200040a32eb8da9021ce5a3bb908e021406f09c9a91008c0b602880222b781961a2a3561ad8dde0818c7e08c806e323822a83e9b8108cc1961a280a20818c7e02da35637780221a08232316826a6e08f063169fee2ab8ace1ac92824b782160fc9a7509ae3564f44233065868a028820631f80b68d58dde1ad8682008866e4f482328d5a0861ac931e4b4927609c8db508cd4820bc985d085c9c209b8f926fa4207065802202d91668d586b61a09ef20288ade4a692a247592964a382064a7419706582aa09a80227fd80a22b79a22085817608c42ab02880b60089ef27f09ff61b682a909ac0227fd80a202d826a2ab90327f082ab4a6929218b92961d882aa1d392a10aacdde4f49aed09adff62b786da085929208c8f0e05d423306c942d085d5d206ec1ba4e9420702c817507bcf0605d415b1b692b504cc8261e188f2427905e21640b781380221d79ef27fd80a219b93d24a892ae4a68a9a0218186772823245c815a46c40b320988f21f340a3) (ReplayFast.packedGroup 6 0x837815a4c4415701180864a481562ab980a46d860e0bf81b63c39e1283788424c841572ab9eaa2749bd605582fe81a81b6823908641b95164a740872ab804600880b23cc941217240478b692920218186053894619e8d82011408745b86fa05b814e0618946183867a08d82fe32181b64a88dd2452a05e779a05645a86be021423745b8236061c14e8b6916e415916e8b6847225191ca19e95320bf8c8606d81864a8447345b905646b444350697e110ec00e10e8436111975d10ed74a10e9789028cbaa0284103040844264f845668e444310f844666240874a8808679292e10fdc3f65b696ee11496e10fdc3f611284565d743f75e2844e5d243eb22783ea128986d0face8a3a498690e1dbaa0fda0e50d7e2b2406435b5fb84420d684720d7838664a435b11c97ee5f9835a5f642530fa85d609497e1175c44e11497e90fad8265fc844a6124253115981d079c2f62e6868d076c3d2163402f04680aa00b41af0769dfa3e090a1062c5d614640872a79dc9005c0224a980161a081ad005d28e06b801602186b6475408700581ae02c866e82a8a963c28e5e0398e9e457901201b86b249840174a381ae00592ae3c2a11a45f9df219b8e662a58e9e3728189005c6c24a38f0a4ab8a9606b80b21a980ea4a281e64a69dde45f9df239988b619b91a202182523a796de18192a20be8dca2ef8722267851e0d480160fa9205079ddde45f9df238541af1b282a61b140af079896a8ac81ca02b81ad1b2d1d60adc0ea1b291a1087c2c646880ea4c941cf09d8ada26b9b9649b82b608781cd1b2c2c64a446c70089f3d1b0c0228cb468f2d78da11a2c0b65e846872cd87c208144e322394a110bc42e138465710b910912ac42e12a417310b817102cc0b248d465310b9f75085c42e085464b10b9c3d191c42e370463b10ba211026c42e026415310b8151073c1ce48d430710b830518dc42e58c462f10b876918ac42e48e462310b9285187d4ce48d461b10b90bd185c42e713461310b90d5182c42e4d6460310b9d6d17fc42e57f45ab10b85a9169c42e169448310b8481091c42e09145f710b9f8917bc42e4e345e310b9199177c42e22a45cb10b956d171c42e19545c310ba22116cc42e91445af10ba359168c42e3e4459710ba37d162c42e62e458710ba015160c42e7c9457b45e923515dc42e443457310b92d915ac42e761456310b9d51157c42e880455310ba1f9152c42e70c454310b8e4d14fc42e83e453b10b9f3914dc42e739453310b9d4914bc42e191451710b9b8d0bdc42e0bd446b11a923511ec47a48d41470519235117c45e48d44631189235144c42e161441b10b8419143c42e162450715d9235109c42e109442310b842109bc42e09b44ef157923508bc04e017984a08b9911139c0b66974243052824110cc00e139843610c96e1139d74a10f96d9138c05e0a49d3e7d344d76b78e326cd429b0a684d61119d9249a9a85135da266838e326864493724849112ac1221daa211127cb12101449702d9b4d09cc29e57141df09c81dd094df0a4028251123c826394874e3169f19122ca9e135448719d94bd11dc4368a6429b6ac829a6a24473115847260c833e60144730db8342677446711999b210f9a69119c4561119949110c4420dc9475110d92e0d69981107c0b231f41c310799960709a9d107c41e11284566ac441f66c845265a440702c93cd0fec0b271443ef66899ba114997505fc0b205f92350c8c3a602c832248d42eb11e838a0ba430f0c38e420fb89064c643ef3909315053c14e48d43a712593f648d43231cd819d04fc13e48d42ff2ab8022453418b399a26202c923619d8ee67c2818a45f429b38c9abd099c2661c2870e6b742676a887026a241ff115997907bcdd281141df099a119074c45210e9a4e6968e3268c419f906819e66f8446656419f10f845669e4197077914d05fdd6e4fd417304b98ba1918a85037d48e6a140d711c81d102cc0b203580de1aa938a1e280d60378ade1a984ed037c1721a280de0a6417305380d61a991f205c814e03580b21a980de1a4817e7a08a9606782be47a91e647e8196477419f46c91b647291aa065c90a5b3417f2a58a124a88dd20fb8e5a37c9f0a0e998ae45d917e6ed89821ed87f905cc14e03586a647c80d61a9a31a03580de02c820e8d38a3609881b64a89e124ab40df1aa80d702c81724e2868a2ab813e037817e05382760a8814603581b61ad92c606781962b192a1065d63e591945659440d702c81724e28aae037817e05392c689786b64b295a603595a905fc0b205c938a03792c63c181720378ade05383f9037c0de05c86b602c938a1e28172037817e1a28aae09d82a206d8146053813e02c938a37d860681781964a8819f32181d60c88951065caae1ad814e02c938a89792ae4a6929e03592a905fc1720378df61ab814e02c938a067817e78691c646791b646c8c9a3138bca2438195067caae897817e06791c646d80d646e419f38e9fa905fc6b6)) (q (ReplayFast.packedGroup 6 0x265820a7b383e6843a071030c736005827e00980ea02c830e00784325b58b5281c80e602c831218f887a0c7842e2a1825a6f080da030a10d0c7cec63cd427f03aa32d085d6be0859aa5075c31218840eb00980b20c38736005801e19181d681c80ea39541d707580b21cd831218f888e72e8bbe03aa325085c43e65c41d702c87364e7873602c863e22393fe4aa827e81c8d367be80ea4da80fe08e8441009c0b20c38736005801e107802622092aa03a8012075831d009c30e007841e043873602c80160c3888e0528142225801e085a0720ca8242009a3ba843432b8b48bce85c431f8afa0710c4c89a18f430f1cd82f300583a50afc2f24f782be59e419325581910c1c7c2302803e26e42ef18e95610b9cb1273142d723b830e6ea80d50adcefa48942970a58902245960d0a5d5f224195e903ac0ea02c427f02c82171919da107cc5ae2a140bb27289d202e41ef8cb80e68d441930c3831206484461159945064da6210f99a904cd7de11197f1030dbbe090405f05580b200880c201b81321d0863e4aa81021588aae0178192820856607b4133030815602c80220858aae7fb9ef25288132272895207c8101085c72e01bc06e7fb89ca00894a27bc8aae05580b225481f218f83a507cc0b2064840614084fe20f406f05580b20088f2e18f92aa0e98562019805e3aa873202c863e0e9856201781520398c521ea806d030c15602c802217c80c22ab874618f8f2e0e9815208d8562094829201980e608e8eaa01b40c31cd80c107bc0e6013863e13286564fb835a121853e08b935d064c6020a08235049c60204940c3030813302c815618f40c305580b200880c21599ef230184ce049c13238d819d030c0c2049417716299fe07b40c302c80222ab80c27fb412705580b2008819e38d8e2e7bc9ff61d781320499d968a984461159955049c0b214e9fc20c9823a05d81266c441774f780b1055c15602c4133119840d030c2361988215021c08612d8745021c02202c804644ba426004829650990923cc84ea52888ee0218e4a4a8813205d8c4a3618d760308d567fb89ce17c81ce4c4869e1ac86aa02692ce064927219d827d030d2a23928bd20308dd261840c34a880c213191b604988261e18a9a413417702c80463cca42644b80120a58086509909239294a223b92a204c84ea00881762f48dd20fa80c2136417702c80463cca4260a58086509909244b801213a8e4a52888ee4a8813205d802217c8dd20739b4a4c486761a792cd05dc17631692fd05dc02231691b603083e904cc9662b79196485921e48691ce1d38a9a07c81763168786209904e38781310a5d12e377421318a80b107ec32a9109ada38a9ae507bc58a1689d8a10641df00791524aa41d71918e5503ac93e18f40e7013805e09640a702c856a05f406f4ee943212293ad007c06e475815a039806e4758016029929200780b208480ea1ad869a4a3865281481d64a892ae1a9928a07b91a1039c0a64a4806e47586ae02c869a18092a6029929202c806e47586ae49880161a6928e0fc86a6167928a03a86b64ab8dfe4688f0a40581fa19d920668b810e181864101bc0a64a4806e0a981de4a982963b88f2a4aba32e03986a24a240e73968a9602c9e6245f80e677c8e9e19d86964a34297029929201b81de4a9856e02c80161a587464a385f204386a21ac8e5e19d86328159131077c56e0058f3242487461a888b501bc0a64a480b201b92a6055c0463cc929a2a89ef250992961d793d24a788f212392a101bc0a64a48ade01b92ae3ca869e49880b2005928e19d83f218084e501bd262029929202c8eee055928a0af9e62468917e79a9df201b928e83d92a202c9e122ac81b60b99299055ceee029929202c81564a386760fc81dd055cade0a980a64a480b2055929a316a32e02992928d3848a4a8415702992920a08ade0a980162ae82a206da32e8d38401029c6fa0298ade0ad9f3d029d2a6029808f02392ad029c21e4a98f2605580a5097c43206f843908dc2a2017856107bcee607b422b00f8685073ca9e10241cb0c180b106ec04a79441972ad8195061c5c202c41332b0813105ec352277413f0f582d5049d2a246d874e46c408f3bc81262ab90320559ff60118ade37c808e18382ba47a91e679f831d049cade3b881260568295049c13e05e9eee28c92a23ab86fa2b39e1206d822a29d812608382ee097826201380fa1768f8105ec04604f92a289b938104fce22011813e89f81b9056c15a04f81563c98ee202192927bb92a20bf81b6374914a2819bb6779913e45a8fd27929e1259786be58f415b056813e0558f263b880864a48a020bf81b64f495c24219bb67799e0a44f916a7929e123f492e21afa255056d2a204fc1563c980860bf805e2ab9eee01180222b38a22321893a35f8d9604f94228ac81ca02b817a056857a0e9847e2a9415b25a89d6073413f008813e04885720e941571d792a22ab82fe60280864a481b67bb815646c860e3c39e12) (ReplayFast.packedGroup 6 0x57c0163b8807a2b782ea468827a09f84620539a5204284be7598fda3df815e0a982ba3d7427b0ba91a209e80160cd803a322823a6b783ce0e69b3607099ee2ce85b290da19909ec0160cd803a01e8c8a126801e13b823a6b783ce0e69b3607099ee4348fc63db80ca1e887c26c480222219a52254810a228820509dc0166328c8a12582ea468801e09e827609f427b005849601e84620539a5264d88a2229900e6c942770059b4e12594a27bc875e08e9e726b79b120f3839a6cd99ee041822909cc0161cd84ea125425b0058259097c27e096c736094c01212541af1ffa1260c181ad088c046125420b0058ee22be80b5081c08a1309bd107ee19a67b41f31528469078d2c61f185fa181a18615541cb0058591071c34e02084ae2d241c30059b460cd9b266cda44e1f18b822ce82062f599ee43c839a3db891a6b741bf00583820d99b36152999906bc01644d849506adb3608a91be6c4418711b99ed05dc4f205d416b009813b005874504dc0165bd843e5e8413300599ae6cc843e699411f00581fa07a8e361118d71040cb8e0c68bd502ec0165ee405f0139cb5008c8860198561004c0261d7801202c8022731808602e805e14793d20c7405f02c8012731805e00994a224a808602e9ef20bb875e02692ae082929631482aa0719b8102ec02616d408700980b9004c02602c810218a811e17d801202680864aa80222dc8b6a2d78b122c387461598cde4f49b75047c10204c80620474133026802204080b218a8b162aa96067aa89ce01881aa0bfa0827229fb2105801208885661bd40870088086040c1020398b0e2c5813a0098aaa02c82ca2bd410300981321d78aae008980a56c8dde2de801e04041331d78aae2bc9e722bd4103009875e2bc980a02680b20088ace30180121d181360f48322040813208e81e104ed48a03940a767f81f101bd6f20fd862d009c0161cd802601b804e02c81be04882760fd81525bc862e1ab81ca2ae80a61018c3e2a182726f0801e04e9d1a0c4413b03f893e8cb41372c4818604d813a02c817667f8a861ac8e7d059c1660028169029c10e02940db0368241037c05616140a706f806e029805602c849e0bd40a7005873601b81be00980b25bc83f603780a605d40df1cd81be00584f20f786ae00984063108c3e2c68b1201b812202c83f65bc80a609c8a8609e8152265825e8cb40a72ae815101bc06e00580b2009873609d83f65bc81be02980b242b810e0f686961a48baa12a8331029c06e1cd827606f80b2180810e517406f06f80161cd827601b86ae1a680a501bc73206f8016009873609d80b210180de3cc92aa4fb81c201b893e8af40df0058736009827606f81221018c3e31081ae02c825285c80de0b98456114933665741af02c83f65bc825a414829e0a494de06b42e70b9836645642e76a2836e65b425f3cc825d0a6c0b216a869214d427702c81be0b9840506fc0161cd827600980b20e9806216181bd09dc73600580260e9806202c810e16f425f24f8bf506fc84e06f41d36a89b363439b4506fc29a06f81d211d84d506fdd92114843669d4027819873602c80160098ada09786b60078275009e06606f802509dc0e622680b209d869a74f8e7e18842a302a9cfd0a5c2960bb41ab6fc82a206aa2a90c7d1260fb84561139aa90c4e10e30181c1037c0de0de94c50c3c3ca09f409b3cb80990c1cd8e63642ef00792a90bac01e45142cb223863d09fc01e2b4421700582a103ce1ee03c4213018865104cc32604c845610f9819077da0a61b9b620c19b7905fc44669f8e3269c41271a296f611597b5047c0b200882ed026c11e1cb8099047c12604780ba008869e1ac817d047c0620474127026872e02680b20498212018801216f41272c480ba00884060e9409b085809a0088b1209f80ba1ac81de05580b206781021a7812638b8b568a98c524aa41df02680ba2c4827e7bc8b5e2dc80b200881de07ec1fa07a844635c9a6e38b9a7109fc69e02c86b217940bb13880e5026c156008874609f8aaa02680ba0ba876e14a9ea902eced602e41eb07a9b026bf8e2a6bc41eb07a9b8238c9b7107ace3638b9b6d02ec27e02680b217781ea2aa86b62b586b27aa8af614495960e280ba0189bc2178409b09f8aaa581809a02c80221aa8af622381020678f068b5427f017827e7fb409b1a780b215086b2026427f27080b22b582ea1db806214a94222ab8ed66e442172739fed000c016000416f07d8eae05b420b3bd81564aa41f73aba0ca055878907ac47a3d1820a07d806225a897207a80160b2420b11e83b22959caa29d85f60a841d75bd96fa2a1411f0bd80b103ad6f61129769039c0b2007863d030c52214992f5009c01e1cd80b2005830e009863e22393fe225858230986460c4848210c96d610b80e61718eaa6749b9a81c80c28b440e702c863e225831226885c5030cd363428215009c27e00980b20c38736005801e0c484325b580e603081d62a0811e09e9bc20a489e6))) (q (q (ReplayFast.packedGroup 6 0x67b84de87785d20a1404f005999a90c991201081060c3978a5e48eba06b9b122d3804e89e813e1e8820a6d38d8e7679b4a7ff8b45014c016008999a6b780520d883720cf807b6a89b3675399ed014c01600880326129ade025999a0149912010807a02280be8f582da6d28b4e6c487fe849805a7da8992809820209840bf0058032612802266699120108fae3e1a35e017801604a9911022c016322808901ec0166668052644804200c984a322807a022e44e0bb407b0058c8a0e9810602f83d23e8827e01e4053005802200c984a025999a32280520229b360388fa203383a604183d203e827e1ff8559033c01600c984a0089b2632280cd045daa234682ed038c0160229b3600c984a0089b2632280be033c4fe0bb801e3469aa204181d902fc01670b9c920088c8a69483a60419d4e0f499ee09f89e1022c0166c98d0a0bb407b00582ce6664033005802266680be00e807a6a8808a0459d4e03399ee6b780e20b38016020999a00e80323ec41170059b263229b369138b3a62540cf005808a01e9aa2008999a75399ee03380ef1189a51033c34202c803a03b82265b1408b0059b2601e9aa202281165e48022134978a17f8c8a04b858a511828e05c85322c49d4e67b8082666834200e84aa0ac818e6c49fd22d387ba0589ade08e80ce8d98f65058c0160f38306094827d045c016666802275399ee0d0803a69480ee08e9ade0f3825d03bc4ba86f8fc63db8082031408b005807a6a8999a6c980223229b369138b3a2e083761f18bd643c8f6e096827e0229a5208699ee0e69ade08e9551022c25a134801e143407b00580be6c980226668c8a1478d1a0d983a601e808a6cd8da248aa3920f884f600a858a7f4408b005807a008851e0e9808a67b84fa16986be14d408b005807a008851e04683a666683666c9803a5e2979229387ba0729b1222484fe09b407b005851e0e9999a0d99b26346808a6cd818602c851e01e408b0d9867d01ec1624a44023005999a63281166a883a612c808a612803a0d980226c988a6346807a1668ff23fa9c0e42c8afe858407b0059aa26c98d1a63281225e2979201e823a6b780ee67b8a4e54a87c61ee8c0e6cd9b1210981ca224887667f40ef0059aa26c98d1a63288a632280ee238a1562968a7e08d40ef4caa20e487407b0059b26229807a12c8c8a07180c667b8f623dd81660a984f2647858a8cf402300598ca0459aa2022984a666836600e807a0e980ee08980c63d98fa60578022060db122d382d903bc01663281166a8808a612999a0d9803a0e991a206080226c48b4e08e9ade03ba1c267b40ef00581166a898ca022984a0e980226c480ee6cd999a0d983aa064801e48a41930058cf234582460099b4d060c0166a8836601e84b2322815e3e88fa67248fee066859a15199ee074816300586ee099415f0058a2a4369b362989b11022c01e02240f70689add029c016090408b005804e0459aa26328c8a0229b262298d1a4ca9baa239a156035879e7be80f5022c01601381166329aa212c999a32280a60cd808a0eb809e074815e05382de6c48412436415f00583a6048942213c806d022c016029833604583a66a898ca6668c8a67b808a0668b923ef8fa605780226c4804a4e8415f0059aa24369b1229881d285140a7005804e0459aa2632999a05799ee022833a0668fbe3e980a64369b121fd954203f40a7005999a0459aa267b833a632808a0668fbe40e83a60488c8a5e297925088246008884a2ae88726c4804a2d380a61d49bc21e88012069415f00581166a8999a32281826cd81d20da9229045c016632999a322978a5e4815e612804e04181161189a527598fd67038f4e0589b2606481c206e99ee060a2fa0689b361fd9ade2ce9b120dc9dc5070c0160cd839e07e41bb005a19a0d193da6cd41930058d96141849625282ea03f41630078016057984a045846269498ca7598fde42e95666cd83d23f58f4e7038c8a041804e666858e0588d126d381928be87fe06e9b11064c016632978a5e499ee866833e6b782323ae830608f9cc9058c01663288a61189a527598fde42e84be3068c8a0418cb22e499ee053a01a0ba82d5045c016322815e612810614798ca66697865e3827e0c381160cd839e0f49ade6c9a44e67b9b3654a84c23038c1a38f9a521168a1a38987ae04486563f88f5600785ba1ae92c5041c0161cd82726d383d215f9b3604192a9045c016057984a632999a154827e6cd83360e78b3a67b816218e82de0454163005833663299ee6668886045c1166c4415f02f8016096984a005999a00e98ca01e8c8a09d815e09e827e05884ce14385b236381c1058c0160cd999a00e98ca01e9a52064884a05888a22299b2636588862569b121e88b4e834416300584be0428336666803a01e8161064c0166329a5212f810a0cd999a00e807a0648163081816267b8f7a0e89c0e8f39b35064c01622888a60648d966c9427b00584620539a5264d88a22299b263658955) (ReplayFast.packedGroup 6 0x58019002c01603a8689001c0160028006008802e3c98f0e6d3402f001800a0238023001800a0559291001c022005800a0019b4600b9b4e1e2809a578402f3b3802b0098f39008c0160019b461be8f0e75a9b4d002c016125802600580066d184963b38f3d001c02a0018022002838a00d400b005802a0019aa200f800a12c84a603098ca0a69a51002c01600f80326c99aa2346802a00b8022322803a002403f00a800600c80223228612368403b00580326c98d1a00a802e008922a0e4838e0e583166129ade0789b3500ac01600c9b2667b802a6a88d1a001802232292aa01881e500ac00600a803700e827d00ac016001802200a984a00c9b260ee8a3e06a400b480965a4a0400700580326c9802e008847a11a9aa26948d1a001a18e6324007005802211e9aa211a9a5212980326c98d1a018802e3228006612800a36880360e499ee1249c6900dd9220539efa0ad400b5868021001c016008847a6a8846a69484a600c9b26346802e854854e001800a3fc8fea3da849203299ee1f183fe6cd40330058046010984a00c9aa223b802e008804e02d8052012921248982c20b191ce4689faa06590664a899ee27f8a8e7e081c6431803600f9d59012c01600b80320108046014984a0129aa1014c0160999291013c016010984a011804e6b7823a0ba91a1013c01600c804600b8022322804e48480620ba91a20ae91ce056864e0749229013c016010984a00c9aa200b804b0088c8a0f0838e6cd81d267b84ae22e822a7249b123fa80722dd82f61534047005803200b80261259b4e1d1809a05ba0f248b4043005802200c8c8a01083c607482ed010c01601299ee011809600c9aa20109a521298c1a008805600b8c8a0c09d121e887f66cd81d26c48b36040817a2128211012c016008804601780565e297920e4807e8ba8a36080850a41c404700580320109a5200880566a8802e632810a01199ee0e4a2ea0d587a21fd9b366c48b3686890e670b860a01a404700598ca6a89a521298c1a00b802232282fa2e4851a73b920215783be6cd9ade38c86166d24043008846a00580221579b3601083be6b7804638c9b49011c0de0084043186802100cc25a0088032133845e899801614385b208840330059a52005802200c825e11e403b005802e1cd84966d381f6026922d00cc016008802a612802e0ec83ba0e29ade1f899ee08e808212e830a3f18f6e46880c60349fa200f87a270d9b1100ac0220ed802900bc02e0cd803a008402f00583360089aa200b984a0e081be6cd846a187402f00580220189aa200b98ca0cd8c8a00c807e03f99ee0d49b3607c880a03c9b260e1991d00cc0220cd9c8e00580326b782560cd8022018824a6a8802e322978a5e49a520109b360d499ee02790720629709010c01600c9ade093991209583360088062092a3466d2802e632978a5e48b5e152813e759a3be4888fd66c487a21d5403300580220189aa20cd978a5e4837e0de834a6cd984a67b807e87aa2ea28d820e1fa85ea27d402f005802200b984a005833600c9aa200ec47a096827d00cc0160cd838251e9b3500bc016008833600a9aa200c802e6cd4033005837e0d49ade41999ed00bd47a008402b09c827e11e4023005999a008803200a802e612809600583365e297927449b360d1837203d99ed00bc0160dd83660d0807900ac01600e83a600c80225e29792011804a01399ee00a814600b402b00a88c60a89d16010829e4ea404f005804a0118022014984a013966d014c01600e9aa200c999a22e9d42057404f005803a011804a0089aa2013826612b8b920e98032666978a5e48096017a3b222888c6010888a0b7829e6c493aa436865a1738fa274c987242c8c0e3ab8cb5013c0166a884ae02c80220e9803223b978a5e4832e612809659ba3b2231804222282de55f8aae2ad829e6c480b65629586644897e25e8e9a5eb404b005803a0e984fe0084047005802200e83a613f8016666802200c80526c4804a04683a66a8978a5e4859614b84aa73f828e1af94d214d865205499ee08b81c6612404304b82ae67f842900ec01600e80426128032008999a01180b205784623e89a5212499ee02a9d4e09a82a26cd804e0e685066b78e366d3805a3c080166b780b261289320a2823a8b093c5016c01604687a21f09b1222180661dd835e257404f005858e6f6804d011c016096850e16c8496011893a17b403b005999a010984a00e8032008849a13799ee86f8fbe3e9815e06080532218066194404301082ed013c93a1254043005802202580320109b360f49d11010ccf20088c8a041864a005999a2ce802232281060b48fa2010858e0e799ee12480ed010c01613784d267b8492694403300580226668c8a6c980326128096014808a024810690c83ca013830e6449b3691380422ce8b827a68fb642d8bd61e887b603e805a6c4409300581166c9408b005999a0229aa20e9836a0ce9b3602499ed022c0160cd999a90c804e6cd8346)) (ReplayFast.packedGroup 5 0x6000821e00140034a9801e00091a20ae800e00a875e4a88dd200282fe06d914a6ed913e00380024688aae00780064aa8f0600a860e26d8af2454400b4a88002468801e47d800a183800e47e8d82073867a313814e47a400f001800e00081b1003c0024688006183801e1b686ce00492a200392c644892dd003c2fe0018002468860e1b686ce1b781b6004800e4a840130bf8aae2b3896a288875e3b18eca6e480ad003cf1e452a0de42694ba4ac902e19c871d000c0020ba400b00091e1001d292000c0260078002004801a1a7a099000c01e002a066001800e0048626002802202c80021338511003c012006869a8cb400b002808600280e62ae80b200786360068282820804e39ca09a00280e62ae80b200682820078636820800e013400b0088015001c006008800a005c01200680b20b88055002c012006816a1a6800a2ae81ed002c022004801a05a84ce0448b1a048866601c828202c805e002802e00793ed001c08600680e68198282001803e0078015001c0e6226801a820816a02c9b8a1978b1e18d800a15fa401000c00200c8006010403300d8865000c00200d9ac1005c01a39ca09a003c01a39e8e7229e8142052802202c86961a6866601680522239d9a1cb851204c9bba8cfa32e0a58a3600590a1002c01a2ae828200880b2009869e0038696007a09a144800a0118576014400f0508aba00680b21a7800e2c6803a15f86960f7842200c80a100ecb1a02c864682680560128566108400f0068aba1a781420a080b200b803a826804a1598112015887a003404b02c83de002804605d805100ec57e05a402f2ae801a0a080b200ba09a15f8696318806e0bc402f20d8b222c4800e30b80ba0198e75003c00e00b8a85008c3fa00980220438139008c01202c802200e8516101403b006869a8cb80260ee83b615f83b2006869a02c9c4a01ca09a00e884a0e2822683d80a646f80764f481dd00ec01a02c80e600ea0f6538a23a25780d6012403b0af8069008c02602c801a712828200883b20ee80620858aba039856200e4073026869e006401700580d901bc01601b406b00581e9019c016049405f0058235016c0160c84057005819d014c016447404f0058f49012c0166d94047005976d010c016669403f0058669001c44e001401b009801602c928e19d801900ec01604781ea05f9b0100dc45207f400f04d800d00cc01622383a500bc01629a97420754023))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h8 h16 h26 h70 h72 h78 h90 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u17 := (R (R (R (R (zp true [7,25] [16] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u60 := (R (R (R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90) u124 124)
  have u62 := (R (R (R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90) u126 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31939 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1067 u17 17),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1880,(zp false [3,18,51] [] 0 0 (by decide)),Z1880,Z1880⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124)⟩,⟨⟨(R Z193 u72 72),(zb 53 2 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u95 Z1189 95),(zp true [19,37,55] [] 0 0 (by decide)),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2055,(zp false [9,27,29] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u60 Z1422 60),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z957 u17 17),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u16 Z1637 16),(zp false [18,29] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.1.2.1,(zp false [27,53,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1102,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1102,Z1102⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 59 2 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1219,(zp true [21,26,38] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2087,(zp false [17,20,29] [] 0 0 (by decide)),Z2087,Z2087⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨Z593,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z593,Z593⟩,⟨Z1472,(zp true [26,37,47] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk45.1.2.2.2.1,(zp false [20,27,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u60 (zl 59 0 [58,57,63,51,27] (by decide)) 60)⟩,⟨⟨Z992,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨Z1669,(zp false [20,63] [46] 0 1 (by decide)),Z1669,Z1669⟩,⟨bk49.1.2.2.1.2.1,(zp false [29,51,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 39 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u70 Z1135 70),(zp true [14,37,55] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1981,(zp false [6,18,23] [] 0 0 (by decide)),Z1981,Z1981⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z346,(zb 62 2 (by decide)),Z346,Z346⟩,⟨(R Z1248 u72 72),(zp true [22,31,38] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2176,(zp false [17,27,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1548 78),(zp true [31,47,62] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk109.2.1.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u62 (zu 61 0 [60,57,53] (by decide)) 62)⟩,⟨⟨Z1008,(zp true [11,21,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1782 u97 97),(zp false [29,51] [46] 0 1 (by decide)),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨bk49.2.1.2.1.2.1,(zp false [53,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 47 0 (by decide)),Z161,Z161⟩,⟨Z1167,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1167,Z1167⟩,⟨Z2025,(zp false [6,29,33] [] 0 0 (by decide)),Z2025,Z2025⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1374,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),Z1374,Z1374⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1611 95),(zp false [6,29] [40] 1 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,53,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z1030,(zp true [11,28,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1853,(zp false [57,63] [40] 1 0 (by decide)),Z1853,Z1853⟩,(R u60 (zu 51 0 [50,59,35] (by decide)) 60),(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(zb 28 0 (by decide)),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1082,(zp true [14,21,26] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1885,(zp false [3,20,27] [] 0 0 (by decide)),Z1885,Z1885⟩,bk49.2.2.1.1.2.2⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 54 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1193,(zp true [19,47,55] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2063,(zp false [9,29,53] [] 0 0 (by decide)),Z2063,Z2063⟩,(zu 55 0 [54,63,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u60 Z1433 60),(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 bk43.2.1.2.2.2.2 60),(zp false [20,23,29] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.2.2 60),(R u60 bk43.2.1.2.2.2.2 60)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z962 u17 17),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1643,(zp false [20,23] [46] 0 1 (by decide)),Z1643,Z1643⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u62 (zu 63 0 [61,55,31] (by decide)) 62)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1110,(zp true [14,26,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1955,(zp false [3,29,57] [] 0 0 (by decide)),Z1955,Z1955⟩,(R u62 (zu 53 0 [55,61,21] (by decide)) 62)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 59 5 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1225 u8 8),(zp true [21,37,55] [] 0 0 (by decide)),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2098 u72 72),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z607,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),Z607,Z607⟩,⟨(R u95 Z1494 95),(zp true [26,41,62] [] 0 0 (by decide)),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2312 45),(zp false [20,29,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 (zl 59 0 [57,63,51,43,27] (by decide)) 60)⟩,⟨⟨Z996,(zp true [11,14,37] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R Z1754 u33 33),(zp false [23,33] [40] 1 0 (by decide)),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨bk113.1.2.2.1.1,(zp false [29,54,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u70 Z1141 70),(zp true [14,38,62] [] 0 0 (by decide)),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1987 70),(zp false [6,20,29] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(zu 54 0 [55,52,22] (by decide))⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1253 u72 72),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2195,(zp false [17,29,39] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1599 95),(zp true [35,47,62] [] 0 0 (by decide)),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨bk45.2.2.1.1.1,(zp false [23,27,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩,⟨⟨Z1018,(zp true [11,22,31] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.1.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk49.2.1.1.1.2.1,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(m.conC 10 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1177,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1177,Z1177⟩,⟨Z2035,(zp false [6,29,57] [] 0 0 (by decide)),Z2035,Z2035⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1388,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,23,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u62 (R u60 (zu 57 0 [59,61,41] (by decide)) 60) 62)⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R u95 Z1615 95),(zp false [17,20] [40] 1 0 (by decide)),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [27,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u95 (zu 62 1 [60,58,30] (by decide)) 95)⟩,⟨⟨Z1034,(zp true [11,35,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1862,(zp false [3,9,29] [] 0 0 (by decide)),Z1862,Z1862⟩,(R u60 (zu 51 0 [59,35,19] (by decide)) 60),(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 31 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1091 u81 81),(zp true [14,22,41] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1889,(zp false [3,23,51] [] 0 0 (by decide)),Z1889,Z1889⟩,bk113.2.2.1.2.1⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 55 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1203,(zp true [21,22,37] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R Z2075 u8 8),(zp false [9,53,63] [] 0 0 (by decide)),(R Z2075 u8 8),(R Z2075 u8 8)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1447,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),Z1447,Z1447⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,23,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u60 (zu 59 0 [58,63,27] (by decide)) 60)⟩,⟨⟨(R Z983 u81 81),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u95 Z1652 95),(zp false [20,29] [46] 0 1 (by decide)),(R u95 Z1652 95),(R u95 Z1652 95)⟩,⟨bk113.1.2.1.1.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u60 (zu 63 0 [59,47,31] (by decide)) 60)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 37 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u70 Z1124 70),(zp true [14,28,41] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1967 u6 6),(zp false [3,51,57] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨(R Z323 u8 8),(zb 61 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1231,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1231,Z1231⟩,⟨Z2102,(zp false [17,23,29] [] 0 0 (by decide)),Z2102,Z2102⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R Z614 u80 80),(R (R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u95 Z1506 95),(zp true [28,37,41] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk109.2.1.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z1000,(zp true [11,19,26] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1771,(zp false [23,53] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.1,(zp false [33,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1151,(zp true [14,55,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1996,(zp false [6,23,33] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2203,(zp false [17,29,57] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1603 95),(zp true [41,55,62] [] 0 0 (by decide)),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [23,29,53] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(R u62 (zl 61 0 [60,63,53,45,29] (by decide)) 62)⟩,⟨⟨Z1022,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1022,Z1022⟩,⟨Z1837,(zp false [29,63] [40] 1 0 (by decide)),Z1837,Z1837⟩,bk113.2.1.2.2.1,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 48 5 (by decide)),Z177,Z177⟩,⟨Z1181,(zp true [19,28,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2046,(zp false [6,53,54] [] 0 0 (by decide)),Z2046,Z2046⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z500,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z500,Z500⟩,⟨Z1395,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),Z1395,Z1395⟩,⟨bk107.2.1.1.1.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨Z922,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z922,Z922⟩,⟨(R u95 Z1619 95),(zp false [17,29] [40] 1 0 (by decide)),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u16 Z2455 16),(zp false [27,29,54] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z1038,(zp true [11,38,41] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1869,(zp false [3,17,23] [] 0 0 (by decide)),Z1869,Z1869⟩,(zu 51 1 [50,35,19] (by decide)),(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(m.conC 11 (by decide)),Z35,Z35⟩,⟨Z1096,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1096,Z1096⟩,⟨bk109.1.1.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 9 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1210,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1210,Z1210⟩,⟨Z2080,(zp false [17,18,51] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [26,28,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,27,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u60 (zu 59 0 [57,51,27] (by decide)) 60)⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u95 Z1658 95),(zp false [20,53] [40] 1 0 (by decide)),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨bk49.1.2.2.1.1,(zp false [29,39,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u70 Z1129 70),(zp true [14,31,38] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1973 70),(zp false [6,9,23] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨Z341,(zb 61 4 (by decide)),Z341,Z341⟩,⟨Z1238,(zp true [22,26,31] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,23,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u62 Z1523 62),(zp true [31,35,55] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk109.1.2.2.1.1,(zp false [20,51,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨Z1004,(zp true [11,19,41] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R Z1778 u97 97),(zp false [27,51] [40] 1 0 (by decide)),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨bk113.1.2.2.2.2.2,(zp false [51,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1158,(zp true [19,22,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2020,(zp false [6,23,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨Z455,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z455,Z455⟩,⟨Z1360,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,51,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u95 Z767 95),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1607 95),(zp false [3,29] [40] 1 0 (by decide)),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨bk109.2.1.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1026,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1026,Z1026⟩,⟨Z1847,(zp false [51,53] [40] 1 0 (by decide)),Z1847,Z1847⟩,bk113.2.1.1.2.2.2,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 51 4 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u95 Z1185 95),(zp true [19,35,37] [] 0 0 (by decide)),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2050,(zp false [9,23,51] [] 0 0 (by decide)),Z2050,Z2050⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1413,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1413,Z1413⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u60 bk43.2.2.2.2.1.2 60)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u95 Z1623 95),(zp false [17,53] [46] 0 1 (by decide)),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R Z2484 u80 80),(zp false [27,51,53] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨Z1044,(zp true [11,55,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1875,(zp false [3,17,53] [] 0 0 (by decide)),Z1875,Z1875⟩,(zu 51 1 [55,35,19] (by decide)),(zb 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 26 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z1068 u17 17),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1881,(zp false [3,18,53] [] 0 0 (by decide)),Z1881,Z1881⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u124 124)⟩,⟨⟨Z194,(zb 53 4 (by decide)),Z194,Z194⟩,⟨Z1190,(zp true [19,38,55] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2057,(zp false [9,27,53] [] 0 0 (by decide)),Z2057,Z2057⟩,(zu 55 0 [54,51,63] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u60 Z1423 60),(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [18,53,54] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z958 u17 17),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1638,(zp false [18,29] [46] 0 1 (by decide)),Z1638,Z1638⟩,⟨bk49.1.1.2.1.2.1,(zp false [27,54,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u62 (R u60 (zu 63 0 [61,59,55] (by decide)) 60) 62)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1104,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1104,Z1104⟩,⟨(R Z1939 u97 97),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 8 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1222 u8 8),(zp true [21,26,55] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2089,(zp false [17,20,39] [] 0 0 (by decide)),Z2089,Z2089⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨Z594,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z594,Z594⟩,⟨Z1483,(zp true [26,37,62] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk45.2.1.1.1.1,(zp false [20,29,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u60 (zl 59 0 [58,57,63,43,27] (by decide)) 60)⟩,⟨⟨Z993,(zp true [11,14,21] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R Z1677 u80 80),(zp false [23,27] [40] 1 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk49.1.2.2.2.2.2,(zp false [29,53,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 41 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u70 Z1137 70),(zp true [14,37,62] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1982 70),(zp false [6,18,29] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨(R Z347 u72 72),(zb 62 3 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1250 u72 72),(zp true [22,31,41] [] 0 0 (by decide)),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2177,(zp false [17,27,51] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u78 Z1553 78),(zp true [31,55,62] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2328 109),(zp false [23,27,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u62 (zu 61 0 [63,57,53] (by decide)) 62)⟩,⟨⟨Z1009,(zp true [11,21,38] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk43.1.1.2.1.2.2,(zp false [29,53] [40] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.2,(zp false [54,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 47 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1172 u31 31),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2026,(zp false [6,29,51] [] 0 0 (by decide)),Z2026,Z2026⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R Z481 u14 14),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1383 u31 31),(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1612 95),(zp false [6,53] [40] 1 0 (by decide)),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,54,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R u95 (zu 62 1 [63,60,30] (by decide)) 95)⟩,⟨⟨Z1031,(zp true [11,31,35] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1856,(zp false [3,6,23] [] 0 0 (by decide)),Z1856,Z1856⟩,(R u60 (zu 51 0 [49,59,35] (by decide)) 60),(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 28 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1083,(zp true [14,21,55] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1886,(zp false [3,20,29] [] 0 0 (by decide)),Z1886,Z1886⟩,bk49.2.1.2.2.2.2⟩,⟨⟨bk1.2.2.1.1.1,(zb 54 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u95 Z1194 95),(zp true [19,55,62] [] 0 0 (by decide)),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2066,(zp false [9,29,54] [] 0 0 (by decide)),Z2066,Z2066⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1434 u26 26),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,23,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z967,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z967,Z967⟩,⟨(R u16 Z1644 16),(zp false [20,24] [40] 1 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [29,33,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u62 (zu 63 0 [61,47,31] (by decide)) 62)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1113,(zp true [14,26,55] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1960,(zp false [3,29,63] [] 0 0 (by decide)),Z1960,Z1960⟩,(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z300,(m.conC 0 (by decide)),Z300,Z300⟩,⟨(R Z1226 u8 8),(zp true [21,41,55] [] 0 0 (by decide)),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2099 u72 72),(zp false [17,20,57] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z611,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z611,Z611⟩,⟨Z1501,(zp true [26,47,62] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z997,(zp true [11,14,41] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R Z1755 u33 33),(zp false [23,33] [46] 0 1 (by decide)),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨bk113.1.2.2.1.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1143,(zp true [14,41,47] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨(R u70 Z1988 70),(zp false [6,23,24] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1267,(zp true [22,37,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2196,(zp false [17,29,51] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1600 95),(zp true [37,47,55] [] 0 0 (by decide)),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [23,29,33] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(R u62 (zl 61 0 [60,63,57,53,45] (by decide)) 62)⟩,⟨⟨Z1019,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1019,Z1019⟩,⟨bk107.1.1.2.2.1.2,(zp false [29,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk49.2.1.1.2.2.1,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 48 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1178,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1178,Z1178⟩,⟨Z2038,(zp false [6,29,63] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R u78 Z492 78),(R (R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u95 Z1391 95),(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,27,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨(R Z906 u17 17),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u95 Z1616 95),(zp false [17,20] [46] 0 1 (by decide)),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [27,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R u95 (zu 62 1 [60,54,30] (by decide)) 95)⟩,⟨⟨Z1035,(zp true [11,35,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1863,(zp false [3,9,53] [] 0 0 (by decide)),Z1863,Z1863⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 31 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1093 u81 81),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨bk45.1.1.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 55 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1205,(zp true [21,22,41] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2076,(zp false [9,57,63] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨Z565,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1456,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),Z1456,Z1456⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u60 (zu 59 0 [58,51,27] (by decide)) 60)⟩,⟨⟨(R Z984 u81 81),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u95 Z1653 95),(zp false [20,33] [40] 1 0 (by decide)),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(zp false [29,39,53] [] 0 0 (by decide)),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 37 3 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1125,(zp true [14,28,62] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R Z1968 u6 6),(zp false [3,53,57] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,(zu 53 1 [52,55,21] (by decide))⟩,⟨⟨(R Z324 u8 8),(m.conC 7 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1232,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1232,Z1232⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,23,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨Z615,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z615,Z615⟩,⟨(R u95 Z1507 95),(zp true [28,41,47] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,39,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z1001,(zp true [11,19,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1772,(zp false [23,57] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(zp false [39,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1152,(zp true [19,22,31] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2006,(zp false [6,23,51] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2204,(zp false [17,29,63] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z724,(R (R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z724,Z724⟩,⟨(R u95 Z1604 95),(zp true [47,55,62] [] 0 0 (by decide)),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk109.2.2.1.1.1,(zp false [23,29,54] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩,⟨⟨Z1023,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1023,Z1023⟩,⟨Z1840,(zp false [29,63] [46] 0 0 (by decide)),Z1840,Z1840⟩,bk113.2.1.2.1.2.1,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 51 0 (by decide)),Z181,Z181⟩,⟨(R u95 Z1182 95),(zp true [19,31,38] [] 0 0 (by decide)),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2047,(zp false [6,57,63] [] 0 0 (by decide)),Z2047,Z2047⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u95 Z1397 95),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u95 Z1620 95),(zp false [17,29] [46] 0 1 (by decide)),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨Z2456,(zp false [27,29,57] [] 0 0 (by decide)),Z2456,Z2456⟩,(R u62 (R u60 (zu 63 0 [62,61,59] (by decide)) 60) 62)⟩,⟨⟨Z1039,(zp true [11,41,47] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1870,(zp false [3,17,27] [] 0 0 (by decide)),Z1870,Z1870⟩,(zu 51 1 [49,55,35] (by decide)),(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1097,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1097,Z1097⟩,⟨bk109.1.1.2.2.1,(zp false [3,27,54] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.2.1.2.2.2⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1212,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1212,Z1212⟩,⟨Z2081,(zp false [17,18,54] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z579,(R (R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z579,Z579⟩,⟨(R Z1464 u124 124),(zp true [26,28,55] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u60 (zu 59 0 [63,51,27] (by decide)) 60)⟩,⟨⟨Z989,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨(R u95 Z1660 95),(zp false [20,54] [40] 1 0 (by decide)),(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨bk49.1.2.1.2.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨Z88,(zb 38 3 (by decide)),Z88,Z88⟩,⟨(R u70 Z1131 70),(zp true [14,31,41] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1976 70),(zp false [6,9,29] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u126 126)⟩,⟨⟨Z342,(zb 62 0 (by decide)),Z342,Z342⟩,⟨Z1240,(zp true [22,28,31] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨Z2155,(zp false [17,23,57] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u62 Z1528 62),(zp true [31,37,55] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z1005,(zp true [11,19,47] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R Z1779 u97 97),(zp false [29,33] [40] 1 0 (by decide)),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨bk113.1.2.1.2.1,(zp false [51,54,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1160,(zp true [19,22,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2021,(zp false [6,27,29] [] 0 0 (by decide)),Z2021,Z2021⟩,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨Z459,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨Z1362,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),Z1362,Z1362⟩,⟨bk43.2.1.1.1.1,(zp false [17,51,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1608 95),(zp false [3,29] [46] 0 1 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [23,51,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u31 31)⟩,⟨⟨Z1027,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1027,Z1027⟩,⟨Z1849,(zp false [53,63] [40] 1 0 (by decide)),Z1849,Z1849⟩,bk113.2.1.1.1.2.1,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 51 5 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1186,(zp true [19,35,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2051,(zp false [9,23,53] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1418,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),Z1418,Z1418⟩,⟨(R u107 Z2241 107),(zp false [18,29,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u95 Z1624 95),(zp false [17,63] [40] 1 0 (by decide)),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R Z2485 u80 80),(zp false [27,51,57] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u60 (zu 63 0 [62,59,55] (by decide)) 60)⟩,⟨⟨(R Z1063 u17 17),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1876,(zp false [3,17,54] [] 0 0 (by decide)),Z1876,Z1876⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1070,(zp true [14,19,47] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1882,(zp false [3,18,54] [] 0 0 (by decide)),Z1882,Z1882⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u124 124)⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u95 Z1191 95),(zp true [19,38,62] [] 0 0 (by decide)),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2060,(zp false [9,29,33] [] 0 0 (by decide)),Z2060,Z2060⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u60 Z1431 60),(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨bk43.2.1.2.1.1,(zp false [18,57,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z959 u17 17),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u16 Z1639 16),(zp false [18,53] [40] 1 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(zp false [27,57,63] [] 0 0 (by decide)),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u62 (R u60 (zu 63 0 [61,59,47] (by decide)) 60) 62)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1106,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1106,Z1106⟩,⟨Z1943,(zp false [3,29,53] [] 0 0 (by decide)),Z1943,Z1943⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 59 3 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1223,(zp true [21,28,55] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2092,(zp false [17,20,51] [] 0 0 (by decide)),Z2092,Z2092⟩,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨Z599,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨(R Z1490 u31 31),(zp true [26,41,47] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u60 (zl 59 0 [58,57,51,43,27] (by decide)) 60)⟩,⟨⟨Z994,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z994,Z994⟩,⟨Z1731,(zp false [23,29] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u70 Z1138 70),(zp true [14,38,47] [] 0 0 (by decide)),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1984 70),(zp false [6,18,53] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z348 u72 72),(zb 62 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1251 u72 72),(zp true [22,31,47] [] 0 0 (by decide)),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2178,(zp false [17,27,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u78 Z1559 78),(zp true [35,37,47] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2329,(zp false [23,27,53] [] 0 0 (by decide)),Z2329,Z2329⟩,(R u62 (zu 61 0 [63,57,29] (by decide)) 62)⟩,⟨⟨Z1016,(zp true [11,21,41] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨bk43.1.1.2.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,bk49.2.1.2.1.1,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 47 2 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1175,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1175,Z1175⟩,⟨Z2029,(zp false [6,29,53] [] 0 0 (by decide)),Z2029,Z2029⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1385 u31 31),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z883,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨(R u95 Z1613 95),(zp false [9,20] [40] 1 0 (by decide)),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u95 (zu 62 1 [63,58,30] (by decide)) 95)⟩,⟨⟨Z1032,(zp true [11,31,37] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1858,(zp false [3,6,27] [] 0 0 (by decide)),Z1858,Z1858⟩,(R u60 (zu 51 0 [55,59,35] (by decide)) 60),(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 29 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1089 u81 81),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1887,(zp false [3,20,53] [] 0 0 (by decide)),Z1887,Z1887⟩,bk49.2.2.1.2.1⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 3 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1197,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1197,Z1197⟩,⟨(R Z2072 u8 8),(zp false [9,29,63] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1444,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),Z1444,Z1444⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [20,23,51] [] 0 0 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,(R u60 (zu 59 0 [58,57,51] (by decide)) 60)⟩,⟨⟨Z968,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z968,Z968⟩,⟨(R u16 Z1645 16),(zp false [20,27] [40] 1 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [29,33,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R u60 (zu 63 0 [59,55,47] (by decide)) 60)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 36 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1119 u6 6),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1964,(zp false [3,51,53] [] 0 0 (by decide)),Z1964,Z1964⟩,(R u62 (zu 53 0 [61,37,21] (by decide)) 62)⟩,⟨⟨Z320,(m.conC 1 (by decide)),Z320,Z320⟩,⟨(R Z1227 u8 8),(zp true [21,47,55] [] 0 0 (by decide)),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2100 u72 72),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u95 Z1503 95),(zp true [28,31,38] [] 0 0 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk109.1.2.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨Z998,(zp true [11,19,22] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R Z1756 u33 33),(zp false [23,51] [40] 1 0 (by decide)),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1148,(zp true [14,41,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u70 Z1989 70),(zp false [6,23,27] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z352,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z352,Z352⟩,⟨(R (R Z1279 u17 17) u26 26),(zp true [22,47,55] [] 0 0 (by decide)),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2201,(zp false [17,29,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1601 95),(zp true [37,47,62] [] 0 0 (by decide)),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk45.2.1.2.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u62 (zl 61 0 [60,63,57,53,29] (by decide)) 62)⟩,⟨⟨Z1020,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1020,Z1020⟩,⟨bk107.1.1.2.2.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk49.2.1.1.1.1,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 48 1 (by decide)),Z175,Z175⟩,⟨(R u95 Z1179 95),(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2043,(zp false [6,51,53] [] 0 0 (by decide)),Z2043,Z2043⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u95 Z1393 95),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R u95 Z1617 95),(zp false [17,23] [40] 1 0 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [27,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R u95 (zu 62 1 [58,54,30] (by decide)) 95)⟩,⟨⟨Z1036,(zp true [11,35,62] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1864,(zp false [3,17,18] [] 0 0 (by decide)),Z1864,Z1864⟩,(zu 51 1 [50,55,35] (by decide)),(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1094 u81 81),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,bk113.2.2.1.1.2.1⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 55 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1206,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1206,Z1206⟩,⟨Z2077,(zp false [17,18,27] [] 0 0 (by decide)),Z2077,Z2077⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨Z568,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Z568,Z568⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u60 (zu 59 0 [57,63,51] (by decide)) 60)⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u95 Z1655 95),(zp false [20,39] [40] 1 0 (by decide)),(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨Z2522,(zp false [29,39,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u70 Z1127 70),(zp true [14,31,35] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1969 u6 6),(zp false [3,53,63] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨(R Z325 u8 8),(zb 61 2 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1234,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1234,Z1234⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,23,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1517,(zp true [28,41,55] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.2.1.1.1.2,(zp false [20,51,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z1002,(zp true [11,19,35] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1774,(zp false [23,63] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.1.2.2,(zp false [51,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1154,(zp true [19,22,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2017,(zp false [6,23,53] [] 0 0 (by decide)),Z2017,Z2017⟩,(zl 54 0 [55,52,50,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2206,(zp false [17,39,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R Z750 u31 31),(R (R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1605 95),(zp false [20] [40,46] 1 0 (by decide)),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk109.2.1.2.2.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R u62 (zl 61 0 [63,57,53,45,29] (by decide)) 62)⟩,⟨⟨Z1024,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1024,Z1024⟩,⟨Z1841,(zp false [29,63] [46] 0 1 (by decide)),Z1841,Z1841⟩,bk113.2.1.2.1.1,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 51 1 (by decide)),Z182,Z182⟩,⟨(R u95 Z1183 95),(zp true [19,31,47] [] 0 0 (by decide)),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2048,(zp false [9,17,29] [] 0 0 (by decide)),Z2048,Z2048⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u95 Z1404 95),(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u95 Z1621 95),(zp false [17,51] [40] 1 0 (by decide)),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨Z2482,(zp false [27,29,63] [] 0 0 (by decide)),Z2482,Z2482⟩,(R u62 (zu 63 0 [62,61,55] (by decide)) 62)⟩,⟨⟨Z1040,(zp true [11,41,55] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1873,(zp false [3,17,29] [] 0 0 (by decide)),Z1873,Z1873⟩,(zu 51 1 [49,55,19] (by decide)),(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1099,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1099,Z1099⟩,⟨bk109.1.1.2.1.2,(zp false [3,27,63] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1214,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1214,Z1214⟩,⟨Z2083,(zp false [17,20,23] [] 0 0 (by decide)),Z2083,Z2083⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [26,31,38] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u60 (zu 59 0 [63,43,27] (by decide)) 60)⟩,⟨⟨Z990,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1662,(zp false [20,57] [40] 1 0 (by decide)),Z1662,Z1662⟩,⟨bk49.1.2.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 39 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u70 Z1133 70),(zp true [14,35,55] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1979 70),(zp false [6,17,23] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨Z343,(m.conC 6 (by decide)),Z343,Z343⟩,⟨Z1242,(zp true [22,31,35] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2170,(zp false [17,23,63] [] 0 0 (by decide)),Z2170,Z2170⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1534 62),(zp true [31,38,62] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk109.1.2.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z1006,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1006,Z1006⟩,⟨(R Z1780 u97 97),(zp false [29,33] [46] 0 1 (by decide)),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2574,(zp false [51,57,63] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 44 4 (by decide)),Z139,Z139⟩,⟨Z1161,(zp true [19,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2022,(zp false [6,27,33] [] 0 0 (by decide)),Z2022,Z2022⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z463,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z463,Z463⟩,⟨Z1368,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z1368,Z1368⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1609 95),(zp false [6,20] [40] 1 0 (by decide)),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [23,51,63] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u31 31)⟩,⟨⟨Z1028,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1028,Z1028⟩,⟨Z1850,(zp false [53,63] [46] 0 1 (by decide)),Z1850,Z1850⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 53 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1187,(zp true [19,35,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2052,(zp false [9,23,54] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 55 0 [54,53,63] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u60 Z1420 60),(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,(zp false [18,29,63] [] 0 0 (by decide)),Z2242,Z2242⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Z936,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨Z1625,(zp false [17,63] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨(R Z2486 u80 80),(zp false [27,51,63] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R u60 (zu 63 0 [62,59,47] (by decide)) 60)⟩,⟨⟨(R Z1064 u17 17),(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1877,(zp false [3,18,27] [] 0 0 (by decide)),Z1877,Z1877⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u124 124),(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 27 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1076,(zp true [14,19,55] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1883,(zp false [3,20,23] [] 0 0 (by decide)),Z1883,Z1883⟩,(m.sepC 52 (by decide))⟩,⟨⟨bk1.2.2.2.1.1,(zb 54 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u95 Z1192 95),(zp true [19,41,47] [] 0 0 (by decide)),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2061,(zp false [9,29,39] [] 0 0 (by decide)),Z2061,Z2061⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u60 Z1432 60),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z960 u17 17),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u16 Z1642 16),(zp false [20,23] [40] 1 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u62 (R u60 (zu 63 0 [61,59,31] (by decide)) 60) 62)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 35 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1108,(zp true [14,26,35] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1949,(zp false [3,29,54] [] 0 0 (by decide)),Z1949,Z1949⟩,(R u62 (zu 53 0 [55,61,37] (by decide)) 62)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 59 4 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1224 u8 8),(zp true [21,37,47] [] 0 0 (by decide)),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2097 u72 72),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z605,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z605,Z605⟩,⟨(R u95 Z1493 95),(zp true [26,41,55] [] 0 0 (by decide)),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk45.1.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u60 (zl 59 0 [58,63,51,43,27] (by decide)) 60)⟩,⟨⟨Z995,(zp true [11,14,35] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1742,(zp false [23,29] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,53,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 41 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u70 Z1140 70),(zp true [14,38,55] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1985 70),(zp false [6,20,23] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨(R Z349 u72 72),(zb 62 5 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1252 u72 72),(zp true [22,31,55] [] 0 0 (by decide)),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2179,(zp false [17,29,33] [] 0 0 (by decide)),Z2179,Z2179⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [35,37,55] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,27,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u62 (zu 61 0 [63,53,29] (by decide)) 62)⟩,⟨⟨Z1017,(zp true [11,21,55] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨bk43.1.1.2.2.1.1,(zp false [29,53] [46] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,bk49.2.1.1.2.2.2,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 47 4 (by decide)),Z165,Z165⟩,⟨(R u95 Z1176 95),(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2032,(zp false [6,29,54] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u95 Z1387 95),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨bk107.2.1.1.1.1,(zp false [18,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u62 (R u60 (zu 57 0 [56,59,61] (by decide)) 60) 62)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R u95 Z1614 95),(zp false [9,23] [40] 1 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [24,29,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(R u95 (zu 62 1 [63,54,30] (by decide)) 95)⟩,⟨⟨Z1033,(zp true [11,31,55] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1859,(zp false [3,6,29] [] 0 0 (by decide)),Z1859,Z1859⟩,(R u60 (zu 51 0 [55,59,19] (by decide)) 60),(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1090 u81 81),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1888,(zp false [3,23,29] [] 0 0 (by decide)),Z1888,Z1888⟩,bk49.2.1.2.2.1⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 54 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1201,(zp true [21,22,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z2074 u8 8),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,(zu 55 0 [53,51,63] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1445,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),Z1445,Z1445⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [20,23,53] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,(R u60 (zu 59 0 [58,63,51] (by decide)) 60)⟩,⟨⟨Z970,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z970,Z970⟩,⟨(R Z1647 u31 31),(zp false [20,29] [40] 1 0 (by decide)),(R Z1647 u31 31),(R Z1647 u31 31)⟩,⟨bk113.1.1.2.2.1,(zp false [29,33,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R u60 (zu 63 0 [59,55,31] (by decide)) 60)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 37 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1122,(zp true [14,28,37] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R Z1965 u6 6),(zp false [3,51,54] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(zl 53 0 [52,55,49,37,21] (by decide))⟩,⟨⟨(R Z321 u8 8),(zb 61 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1228,(zp true [21,55,62] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R Z2101 u72 72),(zp false [17,23,27] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u95 Z1505 95),(zp true [28,35,62] [] 0 0 (by decide)),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk109.2.1.1.1.1,(zp false [20,29,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨Z999,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z999,Z999⟩,⟨Z1768,(zp false [23,53] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.1,(zp false [33,51,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1149,(zp true [14,47,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1990,(zp false [6,23,29] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z406,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [22,47,62] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2202,(zp false [17,29,54] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1602 95),(zp true [41,47,62] [] 0 0 (by decide)),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [23,29,51] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(R u62 (zl 61 0 [60,63,57,45,29] (by decide)) 62)⟩,⟨⟨Z1021,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1021,Z1021⟩,⟨bk107.1.1.2.2.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.1.2.1.2.2,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 48 2 (by decide)),Z176,Z176⟩,⟨Z1180,(zp true [19,26,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2044,(zp false [6,51,57] [] 0 0 (by decide)),Z2044,Z2044⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1394,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),Z1394,Z1394⟩,⟨bk107.1.2.2.1.1,(zp false [18,27,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u95 Z1618 95),(zp false [17,23] [46] 0 1 (by decide)),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨Z2435,(zp false [27,29,53] [] 0 0 (by decide)),Z2435,Z2435⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1037,(zp true [11,37,55] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1866,(zp false [3,17,20] [] 0 0 (by decide)),Z1866,Z1866⟩,(zu 51 1 [50,55,19] (by decide)),(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(zb 31 5 (by decide)),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z1913 u33 33),(zp false [3,27,51] [] 0 0 (by decide)),(R Z1913 u33 33),(R Z1913 u33 33)⟩,bk113.2.2.1.1.1⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 55 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1208,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1208,Z1208⟩,⟨Z2078,(zp false [17,18,29] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [26,28,37] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u60 (zu 59 0 [57,63,27] (by decide)) 60)⟩,⟨⟨(R Z986 u81 81),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u95 Z1656 95),(zp false [20,51] [40] 1 0 (by decide)),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨bk49.1.2.1.2.2.2,(zp false [29,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1128,(zp true [14,31,37] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1970,(zp false [3,57,63] [] 0 0 (by decide)),Z1970,Z1970⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨Z340,(zb 61 3 (by decide)),Z340,Z340⟩,⟨Z1236,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1236,Z1236⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,23,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1519,(zp true [28,55,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,51,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z1003,(zp true [11,19,38] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1775,(zp false [23,63] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.1,(zp false [51,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1155,(zp true [19,22,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2018,(zp false [6,23,54] [] 0 0 (by decide)),Z2018,Z2018⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1306 u81 81),(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R u95 Z764 95),(R (R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1606 95),(zp false [3,20] [40] 1 0 (by decide)),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [23,29,63] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z1025,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1025,Z1025⟩,⟨Z1843,(zp false [33,63] [40] 0 0 (by decide)),Z1843,Z1843⟩,bk113.2.1.1.1.2.2,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 51 2 (by decide)),Z187,Z187⟩,⟨Z1184,(zp true [19,31,55] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2049,(zp false [9,23,29] [] 0 0 (by decide)),Z2049,Z2049⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z512,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z512,Z512⟩,⟨Z1410,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z932 u81 81),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u95 Z1622 95),(zp false [17,53] [40] 1 0 (by decide)),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R Z2483 u80 80),(zp false [27,33,57] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u62 (zu 63 0 [62,61,47] (by decide)) 62)⟩,⟨⟨Z1041,(zp true [11,41,62] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1874,(zp false [3,17,51] [] 0 0 (by decide)),Z1874,Z1874⟩,(zu 51 1 [49,35,19] (by decide)),(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1100,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 59 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1216,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1216,Z1216⟩,⟨Z2086,(zp false [17,20,27] [] 0 0 (by decide)),Z2086,Z2086⟩,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨Z589,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z589,Z589⟩,⟨Z1466,(zp true [26,35,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,27,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(R u60 (zl 59 0 [58,57,63,51,43] (by decide)) 60)⟩,⟨⟨Z991,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨Z1664,(zp false [20,63] [40] 1 0 (by decide)),Z1664,Z1664⟩,⟨bk49.1.2.2.1.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 39 4 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1134,(zp true [14,35,62] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1980,(zp false [6,17,29] [] 0 0 (by decide)),Z1980,Z1980⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z344,(zb 62 1 (by decide)),Z344,Z344⟩,⟨Z1245,(zp true [22,31,37] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2175,(zp false [17,24,29] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [31,47,55] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.1.1.2,(zp false [20,57,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z1007,(zp true [11,21,28] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R Z1781 u97 97),(zp false [29,51] [40] 1 0 (by decide)),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2575,(zp false [53,54,57] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 4 (by decide)),Z141,Z141⟩,⟨Z1164,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1164,Z1164⟩,⟨Z2023,(zp false [6,27,63] [] 0 0 (by decide)),Z2023,Z2023⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z474,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z474,Z474⟩,⟨Z1369,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z1369,Z1369⟩,⟨(R u43 Z2225 43),(zp false [17,53,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1610 95),(zp false [6,23] [40] 1 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,53,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨Z1029,(zp true [11,26,47] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1851,(zp false [57,63] [40] 0 0 (by decide)),Z1851,Z1851⟩,(m.sepC 51 (by decide)),(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R Z192 u72 72),(zb 53 1 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u95 Z1188 95),(zp true [19,37,47] [] 0 0 (by decide)),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2054,(zp false [9,23,57] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1421,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),Z1421,Z1421⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z941,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨Z1636,(zp false [18,20] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.1.1.2.2,(zp false [27,53,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u60 (zu 63 0 [62,59,31] (by decide)) 60)⟩,⟨⟨(R Z1065 u17 17),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1879,(zp false [3,18,29] [] 0 0 (by decide)),Z1879,Z1879⟩,(zl 51 1 [50,49,55,35,19] (by decide)),(zb 26 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
