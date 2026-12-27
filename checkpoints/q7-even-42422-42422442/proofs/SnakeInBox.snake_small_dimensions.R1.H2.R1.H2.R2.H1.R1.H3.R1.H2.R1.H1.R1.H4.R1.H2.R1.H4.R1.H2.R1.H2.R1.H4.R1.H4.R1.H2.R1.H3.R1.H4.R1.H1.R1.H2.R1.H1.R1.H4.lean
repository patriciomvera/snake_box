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
private def s29605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 8560090987698906873904) (lf 57349)) (node (lf 61027123585067) (lf 131953610063926) (lf 61027123585067) (lf 61027123585067)) (node (lf 99740291179273090748661770) (lf 9372026945722454507560) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1044951123436044330) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 983107) (lf 9445831951809099235396) (lf 2885804043)) (node (lf 7852204069) (lf 7084261376612771282968) (lf 7852204069) (lf 7852204069)) (node (lf 1008921229322191048) (lf 9371864819434403758126) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445818463007429755056) (lf 7010555456314998652936) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 4228112399) (lf 900827140743299136) (lf 4228112399) (lf 4228112399)) (node (lf 12550824107) (lf 7822338305145354944536) (lf 12550824107) (lf 12550824107)) (node (lf 680011) (lf 8855355991966666555450) (lf 680011) (lf 680011)) (node (lf 14020102025498824900700) (lf 801737494051029012) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (node (lf 17248559289) (lf 8855274911780210950174) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 8855392031758801862734) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 8560118002699601379364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3424633) (lf 8781695110963702595632) (lf 1597587)) (node (lf 131403384938639) (lf 113262583201856) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 8855337969871575646252) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485263) (lf 1062965522482430002) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789794823) (lf 107212585271320) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802102669491) (lf 7600833261072361553944) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098997070630109380) (lf 1144009971320422446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566549) (lf 738668406630416398) (lf 8389566549) (lf 8389566549))) (node (node (lf 1400995) (lf 109964249989192) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 1008889887736987672) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 1144016568390221882) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 936849882931986452) (lf 2105473) (lf 2105473))) (node (node (lf 6789194545579406164104) (lf 10604183582) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377215173) (lf 900806794946347038) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 1080987063925211232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 9003074047650059616292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 8781713126461723738162) (lf 2617319431)) (node (lf 11216124835161333678120) (lf 116561923440716) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 114912858267791) (lf 1144008871808794668) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926084186217) (lf 1153055653616320595) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5704425491) (lf 107213659013160) (lf 5704425491) (lf 5704425491)) (node (lf 3825655833) (lf 7084369463003828371480) (lf 3825655833) (lf 3825655833)) (node (lf 1728711) (lf 900819989085880374) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 8781442890692871716878) (lf 16577880247) (lf 16577880247))) (node (node (lf 100617059377319) (lf 116561319755860) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405471) (lf 6715389548831227346974) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 954868682440998976) (lf 843877) (lf 843877)) (node (lf 70926889394241) (lf 6272640672762163413028) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 59926672416811) (lf 95669054717996) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 9371900839435329765406) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 122607358050324) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408201) (lf 9445831935316424818726) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740061028098481635332) (lf 12483584058) (lf 9445777902016500924472) (lf 9740061028098481635332)) (node (lf 7717969971) (lf 139652204838996) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434569) (lf 837765196524503086) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 6567779555349635563528) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1008906383028650038) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 9371783742546483036184) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120967257) (lf 9372026953419035902006) (lf 8120967257) (lf 8120967257)) (node (lf 8389615731) (lf 1044925280483049492) (lf 8389615731) (lf 8389615731))) (node (node (lf 57727649128487) (lf 10939760760) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551768223) (lf 6863008537417445982238) (lf 140200551768223) (lf 140200551768223)) (node (lf 1597603) (lf 954873080219074632) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 6567833613938326896676) (lf 3547567) (lf 3547567))) (node (node (lf 1941677) (lf 109962840309806) (lf 1941677) (lf 1941677)) (node (lf 128106595147913) (lf 8264979106917989695528) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1004403882979688484) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 8707718980185845383210) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 9445534703238575964208) (lf 1138821)) (node (lf 97318524510351) (lf 105565599039546) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197963) (lf 8264925065921484406828) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 1099000916034355242) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1663115) (lf 17046986878) (lf 9445831971600308535400) (lf 1663115)) (node (lf 1387172460663029780) (lf 8264852997332330070040) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1080987069898653896) (lf 8855392014166615818286) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662515) (lf 9002812823478508863496) (lf 16443662515) (lf 16443662515))) (node (node (lf 122058542669966) (lf 954870336271843392) (lf 122058542669966) (lf 122058542669966)) (node (lf 138001260109995) (lf 9371864807339775852568) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 954865383637680186) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186097745982) (lf 1062946276330831892) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335497) (lf 92369580261406) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1144027563506466894) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309873) (lf 9445561718239270469668) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 9003083061446384140336) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 12885884992) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480325) (lf 8855355984270085161004) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 1044957721445335096) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198697611) (lf 89620801847326) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642841255) (lf 6715398552731947221016) (lf 105015642841255) (lf 105015642841255)) (node (lf 778329) (lf 8264979114614571089974) (lf 778329) (lf 778329)) (node (lf 134706416615636) (lf 6493992582353198022670) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88255274378863047984037892) (lf 954875282128011340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 9372026936926361485336) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 900825486912454720) (lf 1843423) (lf 1843423)) (node (lf 70927023841345) (lf 1044939574134423572) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8560118009301034107016) (lf 95668786282536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172896167502018) (lf 8265060166213724373022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 1144037459111116896) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 9002776811174164250662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 8560145035292481929272) (lf 10134560903)) (node (lf 132503030849705) (lf 13691224140) (lf 132503030849705) (lf 132503030849705)) (node (lf 131405532717199) (lf 7822239238048180518958) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084153393) (lf 6272532570977943535624) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 2080579607) (lf 107213927448620) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136297) (lf 819738703118647320) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 8265069186607118663734) (lf 2023647) (lf 2023647)) (node (lf 1144050111280365750) (lf 9002866869972572291086) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6715398561535624495238) (lf 1144030866671910996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117047) (lf 8855211861385427648542) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 1008911877969543232) (lf 1990885) (lf 1990885)) (node (lf 70926084087873) (lf 8560036937906308562980) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11879686315) (lf 109962706092076) (lf 11879686315) (lf 11879686315)) (node (lf 57729796874309) (lf 1080950780041494558) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 129757338238996) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293515) (lf 9002803834970951778346) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152083657170948) (lf 13423370312) (lf 9445831945212029468728) (lf 9740205152083657170948)) (node (lf 837769598262853778) (lf 139653010145376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192781) (lf 864786794020339758) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 9445471630853560107016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 100066497855542) (lf 3825410057) (lf 3825410057)) (node (lf 101717040758936) (lf 864774699392434200) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272277) (lf 7379562422871689527354) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 801731996492808212) (lf 17114816755) (lf 17114816755))) (node (node (lf 31339370061861) (lf 86871619387416) (lf 31339370061861) (lf 31339370061861)) (node (lf 9371810785588751483038) (lf 7600878300367170224158) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7852597349) (lf 1080973869785677896) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8707655926492527198244) (lf 3375385) (lf 3375385))) (node (node (lf 26941189349391) (lf 123156980039726) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 7527172394363048755240) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930667) (lf 1099000915631702052) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359063) (lf 9002893906963499352106) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 8707691961886615994416) (lf 1138823)) (node (lf 131403519221927) (lf 116560715481146) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 819749698234925100) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735787) (lf 950363986791481392) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1417355) (lf 878307490654584856) (lf 1417355) (lf 1417355)) (node (lf 34638307680295) (lf 9371657641756916432920) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 8855446057362144362542) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 9002839845076273135624) (lf 2007157) (lf 2007157))) (node (node (lf 6510092319) (lf 105564055994432) (lf 6510092319) (lf 6510092319)) (node (lf 1581229) (lf 9371873814539030609944) (lf 1581229) (lf 1581229)) (node (lf 2056395) (lf 1008908579166224442) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 828760191729549332) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128104984289445) (lf 102265185058846) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663171) (lf 8855301933377975222302) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1008922873085821012) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 8560172045895129923620) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122437) (lf 3391869) (lf 8560118010396182773810) (lf 1122437)) (node (lf 35737416622125) (lf 113263120072776) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 8855392013067104190508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762365821102) (lf 1099000916973879352) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113811198828687) (lf 819747502097350696) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651925158) (lf 7600842268271616311320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 7822284278442500816950) (lf 974919) (lf 974919)) (node (lf 8121147507) (lf 9445480641351349747726) (lf 8121147507) (lf 8121147507))) (node (node (lf 8412490009117514285188) (lf 112163273244748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 6862945487022662680606) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843297) (lf 8855355995265201438784) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 1153035862406725652) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 90068884478223274941366282) (lf 112161460944936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 7822347315643144585246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 1144046255204171888) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473729) (lf 8560081975002093977638) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 9445615772429915291704) (lf 13355835527)) (node (lf 132504104607913) (lf 131955220676686) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297806) (lf 9371765740242601426990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 765686706262409224) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671562903) (lf 1008901984982138926) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 7379535382582227583000) (lf 8120705081) (lf 8120705081)) (node (lf 2023575) (lf 954863184614424630) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950943320) (lf 747687700647411732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8486322024707295297670) (lf 123158389522528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309471) (lf 6715398556030482104350) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 9372026958916594040896) (lf 1990887) (lf 1990887)) (node (lf 141303419248833) (lf 6494019616045590200356) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15906218155) (lf 123156845821996) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877828) (lf 1144001175227400222) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 140752454680596) (lf 7449960491) (lf 7449960491)) (node (lf 3490125) (lf 8560090984400371990570) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187370117) (lf 15033720928) (lf 8781713133058793504830) (lf 110511187370117)) (node (lf 8929061901273685835922) (lf 1015928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573325) (lf 8855337970971087274030) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419314385) (lf 9445480638052814864392) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101165338640520) (lf 918841538850160698) (lf 101165338640520) (lf 101165338640520)) (node (lf 34638576050203) (lf 7600959361861928157208) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272217) (lf 8855301948771138011194) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 801734195516096532) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728185999397) (lf 100065759117336) (lf 57728185999397) (lf 57728185999397)) (node (lf 8657575999) (lf 819742001653530654) (lf 8657575999) (lf 8657575999)) (node (lf 7315693605) (lf 954875279242330188) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 7010564478907416199204) (lf 3359007) (lf 3359007))) (node (node (lf 61026184060967) (lf 139649654702126) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 918826691282436136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1004399485067329574) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 9003056036550084984874) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 8560145030894435418160) (lf 1204363)) (node (lf 131403384971431) (lf 12483264570) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285802504266) (lf 8264979109117012951084) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507192058031) (lf 1098975073887051824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1679533) (lf 83570937061400) (lf 1679533) (lf 1679533)) (node (lf 93696104730989123407757334) (lf 756688308603781144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1080959576134516782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 9003056017858387312648) (lf 8389599349) (lf 8389599349))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 35738356244527) (lf 954846692208443416) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389402717) (lf 1080966173472718906) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 1098976173398310932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716705222793) (lf 113260301500446) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734143692805) (lf 7527172388865490616350) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911047) (lf 9372026969911710318676) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 9445669804630327558180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3506557) (lf 9002866889763781591090) (lf 1613957)) (node (lf 35737416605737) (lf 13422755912) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644899552838074382) (lf 9371954890327439704108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 1099008059235991635) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927837191354310794) (lf 1080971124227833896) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9076653868811560468630) (lf 783709906099617816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 9371810780636921724982) (lf 1827033) (lf 1827033)) (node (lf 7986896951) (lf 6567833601843698991118) (lf 7986896951) (lf 7986896951))) (node (node (lf 30239724216359) (lf 1008922877850550356) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672815) (lf 7822176178857304195102) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958062288) (lf 927847084408291392) (lf 123709958062288) (lf 123709958062288)) (node (lf 70926889590881) (lf 1071986461069115412) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8633913990596238000266) (lf 131952670539816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 8265096195010743402526) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 116009482878996) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 8560118003799113007142) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 12214255651) (lf 9445669815625443835960) (lf 1122313)) (node (lf 1080969475564880040) (lf 123159530176596) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 44535523156041) (lf 7822257252446690033710) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107217) (lf 1098953083653881864) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159251) (lf 878307492667850806) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 8264979098121896673304) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 1008906380142968886) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 828752495148040212) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 22542605918217) (lf 131954482544752) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866527) (lf 7822203200455068467230) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925315) (lf 8855355999663247949896) (lf 1925315) (lf 1925315)) (node (lf 1157564758318907584) (lf 8560054952304818077732) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1450157) (lf 139649520484396) (lf 1450157) (lf 1450157)) (node (lf 114912455614661) (lf 6862972514117985091624) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1004399484933111844) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 7231952432688632627242) (lf 3457359) (lf 3457359)))) (node (node (node (lf 900812293645844612) (lf 16107044931) (lf 9445831948510564352062) (lf 900812293645844612)) (node (lf 3422855189) (lf 6346391613663047041048) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353743) (lf 7822338317239982850094) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014896) (lf 8781415865796572561416) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878684850667656) (lf 1080971125435793466) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751532957843482) (lf 900803496411463704) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761939) (lf 7822320309438543102010) (lf 761939) (lf 761939)) (node (lf 14020102025499227619436) (lf 1044928579017981972) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 57727649128457) (lf 112160387203096) (lf 57727649128457) (lf 57727649128457)) (node (lf 17248559295) (lf 7379535385880762466334) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 9371954907919625748556) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 9445534696641506197540) (lf 3309861) (lf 3309861))) (node (node (lf 34637770743847) (lf 112162400469046) (lf 34637770743847) (lf 34637770743847)) (node (lf 1663051) (lf 1008898683830009896) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 950357389318963242) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3318163) (lf 9003083058147849257002) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 8707664940288851722288) (lf 90119)) (node (lf 61026049810447) (lf 12214796342) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 92367299215400) (lf 13893214411) (lf 13893214411)) (node (lf 62129856897103) (lf 1062965521945559082) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5033287691) (lf 1597560) (lf 8707908152260916215888) (lf 5033287691)) (node (lf 7852204053) (lf 7379409281792660979736) (lf 7852204053) (lf 7852204053)) (node (lf 1080978823360118984) (lf 7822347324439237607470) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852679219) (lf 8560081958509419560968) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845856947) (lf 8855355973274968883224) (lf 16845856947) (lf 16845856947)) (node (lf 1007699) (lf 918836586618650682) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 828759092217905172) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222823) (lf 10201530392) (lf 101716705222823) (lf 101716705222823)) (node (lf 17248559281) (lf 837756400163045406) (lf 17248559281) (lf 17248559281)) (node (lf 16443547845) (lf 954876379022393422) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 8707691955289546227748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 9003056039848619868208) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 116561118134336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480331) (lf 900814491527741484) (lf 15906480331) (lf 15906480331)) (node (lf 140203773485231) (lf 1098994319501459506) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863667727) (lf 900827138461597726) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091751) (lf 8855211858086892765208) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761551708356) (lf 1144009971320455214) (lf 118761551708356) (lf 118761551708356)) (node (lf 134706416615636) (lf 765690004797292558) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1466531) (lf 109962102538312) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 9371954879332323426328) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 7527172407557188288576) (lf 778319) (lf 778319)) (node (lf 70927023841401) (lf 1062950674377408532) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8560118009301034123428) (lf 10604216350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111478853765) (lf 900806795214782494) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 1080987064193646688) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 9445795905419894161444) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 9003074055346641010738) (lf 2617368583)) (node (lf 97318524526761) (lf 123158993305676) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405666967695) (lf 6863008546213539004462) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 1153055659186454644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704458261) (lf 1144006675268616232) (lf 5704458261) (lf 5704458261)) (node (lf 8120639543) (lf 7822239225953552613400) (lf 8120639543) (lf 8120639543)) (node (lf 2023635) (lf 9371846809433940754486) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 9002803819577788989454) (lf 17114783975) (lf 17114783975))) (node (node (lf 96218610196615) (lf 116559172304980) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200686117051) (lf 7527046288075924013086) (lf 140200686117051) (lf 140200686117051)) (node (lf 106994141370981130044981282) (lf 9371900858127027437632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926621089889) (lf 6494001601647080685604) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 59926403964965) (lf 100067101294636) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 1008893186003435550) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 116010825220116) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424585) (lf 6567833617236861780010) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205152082650513412) (lf 13087752250) (lf 8781713129760258621496) (lf 9740205152082650513412)) (node (lf 3959840787) (lf 131956428636256) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192783) (lf 9371783754641110941742) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363537) (lf 6789140484234552836104) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677893641) (lf 1008913531129298998) (lf 1677893641) (lf 1677893641)) (node (lf 106115288604825) (lf 7527136356769936703512) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901705) (lf 100063880609846) (lf 8120901705) (lf 8120901705)) (node (lf 8389615723) (lf 1062939679260966932) (lf 8389615723) (lf 8389615723))) (node (node (lf 31338833174537) (lf 13087244408) (lf 31338833174537) (lf 31338833174537)) (node (lf 7084410014100092207262) (lf 7084369466302363254814) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8929278100447367282850) (lf 954873080487510088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 6789194542823244169252) (lf 3178761) (lf 3178761))) (node (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 9371783751342576058408) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 1044957720103157796) (lf 15772246187) (lf 15772246187)) (node (lf 3473749) (lf 9002866885365735079978) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 7010591507102250238000) (lf 1204357)) (node (lf 131403519221931) (lf 109963645616186) (lf 131403519221931) (lf 131403519221931)) (node (lf 8634004080183119200394) (lf 7527091331768779194412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324271) (lf 1153044111562899498) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 17047249022) (lf 9003083094431732973676) (lf 11476787339)) (node (lf 1387172460662915092) (lf 8855148807692109463576) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 696403) (lf 954858786567913518) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 9445534681248343408648) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552427150) (lf 1008913531800387648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004372998078634) (lf 7822347312344609701912) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827019) (lf 954865383906115642) (lf 1827019) (lf 1827019)) (node (lf 115457138711701987074490430) (lf 1071953475719790612) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128105521160359) (lf 94568603549726) (lf 128105521160359) (lf 128105521160359)) (node (lf 614467) (lf 7527136360068471586846) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1144027563506499662) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 8707718976887310499876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 9445831940813982957616) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 12885917760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062963875027697860) (lf 918828890037256236) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9372026984762366017742) (lf 1062972119954849848) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 96217938911367) (lf 89620801880094) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015642841239) (lf 6862972505321892069400) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 837769594302578742) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 7674584203072756809742) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 125905692598437) (lf 954875284275494988) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148527) (lf 83571206193176) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827023) (lf 9371846814931498893376) (lf 1827023) (lf 1827023)) (node (lf 70927023808625) (lf 1098982770468175892) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8855355976573503766558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 1144037459111149664) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 9445498668943998795814) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 8707718987882426777656) (lf 11208302727)) (node (lf 132504104607919) (lf 139651667968076) (lf 132504104607919) (lf 132504104607919)) (node (lf 131405532684431) (lf 8264961095818015064110) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 6493893499862860808200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 819738703387082776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 927841586850152502) (lf 1826967) (lf 1826967)) (node (lf 70926621139049) (lf 9003056021156922195982) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 8486322024707362447522) (lf 1080987066810892384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691307167) (lf 774706005379743774) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876163) (lf 9371954901322555981888) (lf 1876163) (lf 1876163)) (node (lf 141304358904033) (lf 8707610890496253411364) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11611234469) (lf 112161729380396) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 1080950780309930014) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992018976014504) (lf 134148203995156) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375437) (lf 9445525692740786323498) (lf 3375437) (lf 3375437)))) (node (node (node (lf 92919001325703) (lf 13691805772) (lf 8707908142365311565886) (lf 92919001325703)) (node (lf 1089973376620322978) (lf 16107110512) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192777) (lf 864786794288775214) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 6494001586253917896712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84628054252196339615170568) (lf 100066497888310) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532782744) (lf 864774699660869656) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564368585) (lf 7527136375461634375738) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 1098969576328445972) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371810785588483047582) (lf 7822239229252087496734) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1080973870054113352) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 9002803831672416895012) (lf 3408153) (lf 3408153))) (node (node (lf 61026184060971) (lf 131953073193006) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035209) (lf 8265042157312772997160) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 1153037514090479652) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 9445615764733333897258) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 8781478938181588418608) (lf 1204359)) (node (lf 105015240155279) (lf 123157785346106) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 9371765739143089799212) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 1044957720908464176) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1679499) (lf 900827138058944536) (lf 1679499) (lf 1679499)) (node (lf 93694038668630720082395158) (lf 7084306412609045069848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 1008901982096457774) (lf 1728659) (lf 1728659)) (node (lf 68727329415253) (lf 9445561702846107680776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6510092313) (lf 107215269593152) (lf 6510092313) (lf 6510092313)) (node (lf 12886425772) (lf 8265096191712208519192) (lf 12886425772) (lf 12886425772)) (node (lf 137453853360330) (lf 1008908579434659898) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304358887615) (lf 855781789896425492) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101716168319113) (lf 105563719991326) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 864777997927317534) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 9371954912317672259668) (lf 16577798375) (lf 16577798375)) (node (lf 3522869) (lf 9002893903664964468772) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 8707691962986127622194) (lf 11074084997)) (node (lf 62125695688749) (lf 116561655005256) (lf 62125695688749) (lf 62125695688749)) (node (lf 100948774286038799349235726) (lf 954857687056285740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372026984762097385646) (lf 1153044112502423608) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 783713206178758790) (lf 837761900606865448) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 7822203197156533583896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 8265006136212335362102) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 6494019603950962294798) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026913085091496068) (lf 112161125793868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216705583) (lf 7084306415907579953182) (lf 69823216705583) (lf 69823216705583)) (node (lf 8657838161) (lf 918839885153534016) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743041) (lf 1062977062656868372) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6862972516324592599178) (lf 113260972589096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630279) (lf 8265069173412979130398) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 139646433460344) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506497) (lf 9002803832771928522790) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 11275624488) (lf 8560226100085774745656) (lf 11208417415)) (node (lf 864788446912544936) (lf 13825409102) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8781650092566125265038) (lf 7379535394676855488558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 801715503818244104) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10268893319) (lf 1080959579020197934) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 7527109335172172431384) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 954863184882860086) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445950943288) (lf 765702099425329172) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1384489) (lf 123156242071648) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 6862972508620426952734) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 105561438748736) (lf 1892547) (lf 1892547)) (node (lf 141304291786976) (lf 6567806592340562624548) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 15906218155) (lf 131952938975276) (lf 15906218155) (lf 15906218155)) (node (lf 99135164195684672269221896) (lf 1144001175227432990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7181262891) (lf 1004393987374891044) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 8707664936990316838954) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261243017) (lf 15033172035) (lf 9003074061943710777406) (lf 110512261243017)) (node (lf 3825623077) (lf 17046683768) (lf 3825623077) (lf 3825623077)) (node (lf 132505178595533) (lf 900815591039369262) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314353) (lf 6494019600652427411464) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118757524684936) (lf 954870335869190202) (lf 118757524684936) (lf 118757524684936)) (node (lf 11584834533905444192282) (lf 7822320290746845429784) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564270233) (lf 864793391090106426) (lf 14564270233) (lf 14564270233)) (node (lf 1144052310303654074) (lf 828755793682972692) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 57727112224777) (lf 102264782405656) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705568816) (lf 819742001921966110) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778560549) (lf 954875279510765644) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 7674647265562168016932) (lf 3473695) (lf 3473695))) (node (node (lf 34637904994319) (lf 102266795671606) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262138234951729288) (lf 954855488033030184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873101) (lf 1004403883113906214) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391835) (lf 9445777894319919530026) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 8707718983484380266544) (lf 1335435)) (node (lf 105015105904783) (lf 139650460008506) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124504285802504260) (lf 8855274919476792344620) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203907735759) (lf 1099000916437008432) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112161729888388) (lf 89620399194136) (lf 112161729888388) (lf 112161729888388)) (node (lf 105015777091763) (lf 6862963498122637312024) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 1080959576402952238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 9445777875628221857800) (lf 8121131093) (lf 8121131093))) (node (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 35738356244511) (lf 9371900836136794882072) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 9372026955618059157562) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1153019369732063252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128105521225897) (lf 116558836432926) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 7600959365160463040542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 116556555026516) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 8707908128071660404772) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 9002947954557074407474) (lf 13221798021)) (node (lf 62125695672361) (lf 13422788680) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967755) (lf 1080958476622889004) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 1099008065611399276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927837191354310790) (lf 92369916461096) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515577) (lf 783709906368053272) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 7822320307239519846454) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 7010555459613533536270) (lf 8523800631) (lf 8523800631))) (node (node (lf 56628540203047) (lf 1080980471888609364) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 8855193846986918133790) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589668568) (lf 927847084676726848) (lf 140752589668568) (lf 140752589668568)) (node (lf 70926889590849) (lf 1099008059235991572) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8633913991695749628042) (lf 11275272232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503843527) (lf 8855392005370522796062) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388489) (lf 122606552645652) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 9445561719338782097446) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209159) (lf 12215148598) (lf 8707908139066776682552) (lf 40133852209159)) (node (lf 1080969475564863656) (lf 131955623329876) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750412365) (lf 8264979110216524578862) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107185) (lf 1152996279987634184) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 900827140072210486) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 8855274908481676066840) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 1008906380411404342) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 855774093314916372) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727112241189) (lf 131952335093872) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015642808479) (lf 8264925058224903012382) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925283) (lf 918844283468480584) (lf 1925283) (lf 1925283)) (node (lf 141303352131776) (lf 8707628904894762926116) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 15906250925) (lf 100067235512366) (lf 15906250925) (lf 15906250925)) (node (lf 110514274869385) (lf 9371729708147047514152) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 950357388916310052) (lf 16846282987) (lf 16846282987)) (node (lf 3211601) (lf 8707691958588081111082) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7379454317793297612932) (lf 16107724912) (lf 8707908145663846449220) (lf 7379454317793297612932)) (node (lf 7852154917) (lf 6420178589958019465240) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556937) (lf 8265060175009817395246) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 9002776794681489833992) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118759605084296) (lf 107214866972730) (lf 118759605084296) (lf 118759605084296)) (node (lf 12819325107) (lf 900803496679899160) (lf 12819325107) (lf 12819325107)) (node (lf 761931) (lf 8855337977568157040698) (lf 761931) (lf 761931)) (node (lf 14020102025499227619420) (lf 1062942977795899412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 57728185999369) (lf 113259898847256) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 7527109338470707314718) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 1080976069077368908) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 7010591500505180471332) (lf 3162407) (lf 3162407))) (node (node (lf 25841409253391) (lf 113261912113206) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 9371954888128416448552) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218401956012) (lf 950360687853895722) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375457) (lf 9445831937515448074282) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8781451916583824146480) (lf 77978150488493595035746308)) (node (lf 97318524510375) (lf 12214829110) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 1144006672785539112) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574799) (lf 1071972721200316458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171595) (lf 1335420) (lf 9445831958406169002064) (lf 1171595)) (node (lf 7852040213) (lf 7526983234382605828120) (lf 7852040213) (lf 7852040213)) (node (lf 1080987069898670284) (lf 927837188803641390) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577896691) (lf 9002803816279254106120) (lf 16577896691) (lf 16577896691))) (node (node (lf 122056462221454) (lf 918841539252813888) (lf 122056462221454) (lf 122056462221454)) (node (lf 16845856939) (lf 918817894920978456) (lf 16845856939) (lf 16845856939)) (node (lf 1007691) (lf 918836586887086138) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747998) (lf 855780690384781332) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 97318121824393) (lf 10201563160) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 837756400431480862) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 9371900865823608832078) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 8781478931584518651940) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 9003074054247129382960) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432133) (lf 900814491796176940) (lf 14027432133) (lf 14027432133)) (node (lf 140203773452495) (lf 1153037515030003762) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091735) (lf 774702706844860440) (lf 105015777091735) (lf 105015777091735)) (node (lf 134154915848402) (lf 7084387493895012302902) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443654372) (lf 792711602964168718) (lf 16443654372) (lf 16443654372))) (node (node (lf 3020234789) (lf 109964250021960) (lf 3020234789) (lf 3020234789)) (node (lf 35738356146207) (lf 1080947481506611224) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 7822320312737077985344) (lf 1040479) (lf 1040479)) (node (lf 70927023841393) (lf 1098979471933243412) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8560118005452542083208) (lf 139648580960286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377247941) (lf 9371846796239801221150) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 9372026976508780085344) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 9445831934216913190948) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 9445795913116475555890) (lf 4765048839)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405532717255) (lf 7527091332868290822190) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 1153055659991761012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425477) (lf 918841537910636588) (lf 5704425477) (lf 5704425477)) (node (lf 35737953558553) (lf 8264961083723387158552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 918834387595395126) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 9002839848374808018958) (lf 17114783927) (lf 17114783927))) (node (node (lf 100617059360903) (lf 116561319788628) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691372719) (lf 7600833264370896437278) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892581) (lf 8855446067257749012544) (lf 1892581) (lf 1892581)) (node (lf 70926621089857) (lf 6567788577942053109796) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 59926672416805) (lf 102266124582956) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1008893186271871006) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 122607894986772) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457353) (lf 6789194546121779052586) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605869319544422404) (lf 12886237248) (lf 9003074058645175894072) (lf 79791760605869319544422404)) (node (lf 7718002739) (lf 15033368672) (lf 7718002739) (lf 7718002739)) (node (lf 53331750395977) (lf 7379562416274619760686) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363505) (lf 8560027915313891016712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410069) (lf 1080963977066709046) (lf 3825410069) (lf 3825410069)) (node (lf 105565532897448) (lf 7822284261949826400280) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973286937) (lf 1144014369366933558) (lf 5973286937) (lf 5973286937)) (node (lf 8389615675) (lf 1098968476816801812) (lf 8389615675) (lf 8389615675))) (node (node (lf 57728185999399) (lf 139651063988344) (lf 57728185999399) (lf 57728185999399)) (node (lf 9371810785588751548590) (lf 7379517371482252951582) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1876069) (lf 9371900862525073948744) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 26941189349415) (lf 113261375242286) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 7527136365566029725736) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 1062972118612672548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490133) (lf 9445588743135569625130) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 7674674293757002055728) (lf 1335429)) (node (lf 105015240155303) (lf 112162668904506) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 7600878308063751618604) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 950357389721616432) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624270987) (lf 878301993096364056) (lf 9445831973799331790956) (lf 13624270987)) (node (lf 1499191) (lf 711652312061558808) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 954858786836348974) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 8560117987306438590472) (lf 16846315699) (lf 16846315699))) (node (node (lf 4362330137) (lf 1080969474624847936) (lf 4362330137) (lf 4362330137)) (node (lf 1581243) (lf 8855364980474223640600) (lf 1581243) (lf 1581243)) (node (lf 1728715) (lf 9371900854828492554298) (lf 1728715) (lf 1728715)) (node (lf 141304358985967) (lf 1098975073886666772) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 101716705222821) (lf 95668115193886) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 8855446078252865290324) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 9002866882067200196644) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7010591508201761865778) (lf 4630683653)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9371864818334892130348) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 1098994319904112696) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113810124955783) (lf 107212987924510) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802505322675) (lf 7084333434206809341976) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 9371783759039157452854) (lf 729111) (lf 729111)) (node (lf 16443539668) (lf 8560027918612425900046) (lf 16443539668) (lf 16443539668))) (node (node (lf 774711505958748292) (lf 1008918479804039244) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148511) (lf 1143997876692516888) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089183) (lf 7822338327135587500096) (lf 2089183) (lf 2089183)) (node (lf 70927023808609) (lf 1153025966801928212) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 32438747504683) (lf 105564391079976) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412634141899923931268) (lf 918821193455861790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 131949717815408) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 6567833615037838524454) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 9002866893062316474424) (lf 13355786375)) (node (lf 132503030833321) (lf 116562057658446) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 819750797746552878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 7010402333927667777544) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691241495) (lf 837765199141748782) (lf 3691241495) (lf 3691241495)) (node (lf 4362543145) (lf 9371765728147973521432) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 8265096208204882935862) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 9003074035555431710734) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117039) (lf 774706005648179230) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876131) (lf 1080969471739166784) (lf 1876131) (lf 1876131)) (node (lf 141304358904001) (lf 9002758795676143108132) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 130303739125925) (lf 113261241024556) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9372026940224896368670) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 134155384815636) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 6789203553321033809962) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110512261111943) (lf 13826023502) (lf 8781695118660283990078) (lf 110512261111943)) (node (lf 1089971177395601554) (lf 16107143280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12396716473473078755400) (lf 7527172397661583638574) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347153) (lf 6789149491433807593480) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094462601) (lf 878307492936286266) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 9371810764144247308312) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 7822284280641524072506) (lf 14564368537) (lf 14564368537)) (node (lf 17114816699) (lf 1153012772662198292) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727649128485) (lf 94568200896536) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581121) (lf 8264961087021922041886) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 109959485259848) (lf 7047258149) (lf 7047258149)) (node (lf 3473689) (lf 9445525689442251440164) (lf 3473689) (lf 3473689))) (node (node (lf 34637904994343) (lf 11677925422) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769540) (lf 7822338313941447966760) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 1153044111160246308) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490135) (lf 9002947950159027896362) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 9002839867066505691184) (lf 1335431)) (node (lf 131404458762415) (lf 131953878499386) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 7527109346167288709164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 1098975073886953520) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1417349) (lf 1008913529116033048) (lf 1417349) (lf 1417349)) (node (lf 93696104730989123407855654) (lf 7822176175558769311768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1008901982364893230) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 9002866866674037407752) (lf 8389566579) (lf 8389566579))) (node (node (lf 303139) (lf 107215269625920) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 8855392002071987912728) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 9371954898024021098554) (lf 6510321749) (lf 6510321749)) (node (lf 140204578824383) (lf 936846584397053972) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128105521160357) (lf 109961766567966) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412161093) (lf 864777998195752990) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1080980466855444564) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 9445615761434799013924) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 9002839868166017318962) (lf 13221568645)) (node (lf 35737416622121) (lf 123158724870216) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465358) (lf 9371900847131911159852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372022478413690945710) (lf 1098994320306765886) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 927828394254614662) (lf 900827139132686376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 8855301946572114755638) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147495) (lf 6567806580245934718990) (lf 8121147495) (lf 8121147495))) (node (node (lf 1026915284114751620) (lf 112163273277516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705567) (lf 7379454321087469649950) (lf 69823216705567) (lf 69823216705567)) (node (lf 106390194929471084095537232) (lf 918839885421969472) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023611969) (lf 1071984262045827092) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8633913991695816810658) (lf 116559507521576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5302198343) (lf 8855364983772758523934) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487591464) (lf 950352988990685192) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522881) (lf 7010564480006927826982) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 13087637548) (lf 8707800052675719594040) (lf 13356032135)) (node (lf 1080961229026328744) (lf 13825441870) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8781650092016033906830) (lf 7527109347266800336942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 828737101985120264) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 1080959575597277230) (lf 12282175639) (lf 12282175639)) (node (lf 8120639529) (lf 7600896311467144855576) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 9371900852629469298742) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 792723697592205332) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26940786663461) (lf 123158389555296) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911243935) (lf 7084333437505344225310) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892515) (lf 1144019866925072448) (lf 1892515) (lf 1892515)) (node (lf 141304291786944) (lf 6789167521225479897124) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 11879686309) (lf 11543707692) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877768) (lf 774711502937882664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 950352990869733412) (lf 16846266603) (lf 16846266603)) (node (lf 3408207) (lf 9002812842170206535722) (lf 3408207) (lf 3408207)))) (node (node (node (lf 756688309476966532) (lf 15033983072) (lf 9445795919713545322558) (lf 756688309476966532)) (node (lf 3825623061) (lf 17046683772) (lf 3825623061) (lf 3825623061)) (node (lf 123709085573321) (lf 900815591307804718) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419117745) (lf 7010528434717234380808) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118759605084310) (lf 1008908582051905594) (lf 118759605084310) (lf 118759605084310)) (node (lf 11585104751532957909034) (lf 8265042148516679974936) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627771322520) (lf 9371810782835944980538) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 70926889558125) (lf 855777391849848852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31339370061833) (lf 105563317338136) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575609) (lf 9371765731446508404766) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 8855446073854818779212) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 8707664933691781955620) (lf 3490079) (lf 3490079))) (node (node (lf 61027123601455) (lf 105565330604086) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443769480) (lf 8855446054063609479208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823949) (lf 1044957720237375526) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440987) (lf 9003074050948594499626) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 8781505959779352690736) (lf 1597579)) (node (lf 131404458746027) (lf 109964048269376) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432139) (lf 837764096744439852) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735727) (lf 1153037514895786032) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 83570937323544) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 7379472332187444281368) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 9372026949020989390894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 9003074032256896827400) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 69823350956091) (lf 8855446045267516456984) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 102262903865402) (lf 8389369941) (lf 8389369941)) (node (lf 9445881518900173848766) (lf 855785088431357972) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104984289417) (lf 123155906297886) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 8265042151815214858270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1144030862041350228) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 9003056033251550101540) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3359103) (lf 8707908135768241799218) (lf 1105927)) (node (lf 62126769446957) (lf 139651399532616) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858300559) (lf 1080958476891324460) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 1099008059235991647) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 107213658980392) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 9371729699350954491928) (lf 4362543159) (lf 4362543159)) (node (lf 2023641) (lf 8265042165009354391606) (lf 2023641) (lf 2023641)) (node (lf 7986798647) (lf 8560081961807954444302) (lf 7986798647) (lf 7986798647))) (node (node (lf 88859811084653856798556166) (lf 116559172272212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 756691606870229022) (lf 69823216607263) (lf 69823216607263)) (node (lf 140752589668560) (lf 8265096213702441074752) (lf 140752589668560) (lf 140752589668560)) (node (lf 70926889525345) (lf 1153051255569743892) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1417261) (lf 11275305000) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 954849990474891294) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388457) (lf 116009885581332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 9002866883166711824422) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 12214362166) (lf 8781695115361749106744) (lf 40133852209157)) (node (lf 1466419) (lf 14228062292) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 8855274920576303972398) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363561) (lf 6125057697579801018376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282224791) (lf 918834390481076278) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719529) (lf 837753101628162072) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385241) (lf 9371954895824997842998) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 882795691481792532) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061863) (lf 131954482577520) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551833775) (lf 783713204634501150) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990851) (lf 8855365006862502707272) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 9002776810074652622884) (lf 3293443) (lf 3293443))) (node (node (lf 1417381) (lf 102266258800686) (lf 1417381) (lf 1417381)) (node (lf 128107132035271) (lf 6863008542915004121128) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1004400584444756004) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 9002839863767970807850) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900812294652502150) (lf 983075) (lf 9003056050843736145988) (lf 900812294652502150)) (node (lf 7852154901) (lf 6715326495137909162008) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353741) (lf 8855355985369596788782) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107209818288) (lf 9445498652451324379144) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3959676955) (lf 1144021520219095098) (lf 3959676955) (lf 3959676955)) (node (lf 12819325099) (lf 9371846792941266337816) (lf 12819325099) (lf 12819325099)) (node (lf 1007709) (lf 900822188377571386) (lf 1007709) (lf 1007709)) (node (lf 14020102025499227553884) (lf 1098971775351734292) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 97318121824421) (lf 116558433779736) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 7822257243650597011486) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 112158508515404) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 7231952429390097743908) (lf 3211559) (lf 3211559))) (node (node (lf 61026049810471) (lf 116560447045686) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181295691) (lf 1080956277599633448) (lf 7181295691) (lf 7181295691)) (node (lf 1067481769849749676) (lf 950367284923760682) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3408225) (lf 6789203556619568693296) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 9002812845468741419056) (lf 1106053)) (node (lf 105015240155307) (lf 139650191573046) (lf 105015240155307) (lf 105015240155307)) (node (lf 15772278987) (lf 1144006672785571880) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574767) (lf 1098994318964588586) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1400971) (lf 1597564) (lf 9003074085033454960744) (lf 1400971)) (node (lf 1387172460663029796) (lf 7822131139562495524888) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1080987069898670280) (lf 8265096203806836424750) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846332147) (lf 9445525674049088651272) (lf 16846332147) (lf 16846332147))) (node (node (lf 122058542669974) (lf 954868685058244672) (lf 122058542669974) (lf 122058542669974)) (node (lf 105015911276715) (lf 918817895189413912) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 8855392020763685584954) (lf 1007643) (lf 1007643)) (node (lf 115457138711704186634616894) (lf 1044931877552914452) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128104984289447) (lf 139648178307096) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231119024) (lf 9371783745845017919518) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 113258020143182) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 9002839860469435924516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 9445795912016963928112) (lf 2483101701)) (node (lf 8781442908838841073806) (lf 131954281152576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906513101) (lf 8265060173910305767468) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 1153044112099770418) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113810124955787) (lf 1080971123556745246) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669479) (lf 9371720692151699734552) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154714497220) (lf 7822257256844736544822) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443654356) (lf 6125057700878335901710) (lf 16443654356) (lf 16443654356))) (node (node (lf 3020201989) (lf 1144024269602144328) (lf 3020201989) (lf 3020201989)) (node (lf 69823350956079) (lf 1080947481775046680) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 900825486644019264) (lf 778271) (lf 778271)) (node (lf 70927023841377) (lf 1153022668266995732) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8560118009301034123400) (lf 94569274638376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747289221) (lf 7822338308443889827870) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 123153624793184) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 6567806593440074252326) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9445831941913494585394) (lf 9597689991)) (node (lf 106114751783081) (lf 13691191372) (lf 106114751783081) (lf 106114751783081)) (node (lf 113813078204559) (lf 7600878309163263246382) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 6051171642093026263048) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 1080971124496269356) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 8855256894083166552088) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827015) (lf 918834387863830582) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 9445561706144642564110) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875298439) (lf 1144030864524427348) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691372703) (lf 7822194193255813709854) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 1008911877701107776) (lf 1925349) (lf 1925349)) (node (lf 70926620958785) (lf 6789149506826970382372) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1351139265060642852) (lf 105564659515436) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 129756532932628) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490121) (lf 7010555475006696325162) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205152083657170950) (lf 13087801408) (lf 9445795916415010439224) (lf 9740205152083657170950)) (node (lf 133603213631667) (lf 15033401440) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 8265006131814288850990) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 9002749773083725561864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 1080971125167358006) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897432) (lf 8265006119719660945432) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120901657) (lf 1144014369366966326) (lf 8120901657) (lf 8120901657)) (node (lf 8523833403) (lf 1153011673150554132) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727112241161) (lf 139651063988348) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588751548574) (lf 7527091324072197799966) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7315726437) (lf 1008916276016054344) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 8560081973902582349860) (lf 3326217) (lf 3326217))) (node (node (lf 34637904994347) (lf 116559910174766) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595131529) (lf 864783495485456424) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1098994318561935396) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 8560172049193664806954) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 8560118009296671146032) (lf 1597573)) (node (lf 97318524477583) (lf 113262180548666) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 8264961094718503436332) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 1004403883784994864) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624500363) (lf 878304192119652376) (lf 9445831974898843418734) (lf 13624500363)) (node (lf 31339772796967) (lf 711652312329994264) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 9371900848231422787630) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509813785) (lf 1080971125838446656) (lf 6509813785) (lf 6509813785)) (node (lf 1532077) (lf 927825094444171288) (lf 1532077) (lf 1532077)) (node (lf 2056403) (lf 8855446063959214129210) (lf 2056403) (lf 2056403)) (node (lf 141304358985919) (lf 1153018270220419092) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 97318121808009) (lf 100066161770526) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1008922872817385556) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 9445588739837034741796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 7674674294856513683506) (lf 4630814725)) (node (lf 26941189365801) (lf 112163608428616) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028331806735) (lf 927836089292013612) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855513644349823500462) (lf 1098979471933562936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113811198697607) (lf 783718705078321192) (lf 113811198697607) (lf 113811198697607)) (node (lf 7010591510958326464662) (lf 7527055291976643887128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974931) (lf 7527136373262611120182) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 9445471634152094990350) (lf 2023543) (lf 2023543))) (node (node (lf 1026915284316102818) (lf 1080976073842098252) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216705591) (lf 1143997876692549656) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826975) (lf 8265060184905422045248) (lf 1826975) (lf 1826975)) (node (lf 70927023808577) (lf 1098992666072973332) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 90068884532267570048622626) (lf 109962437656616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 918821193724297246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 1144046255204139120) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440961) (lf 6789194543922755797030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 9002893914660080746552) (lf 11208351879)) (node (lf 132504104607917) (lf 123159127523406) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191291231262545068174) (lf 819750798014988334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 738665108095533064) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10268893331) (lf 878307492130979886) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 7084387477402337886232) (lf 4362543129) (lf 4362543129)) (node (lf 1630359) (lf 8855392018564662329398) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 9445831922122285285390) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322021408760414342) (lf 123156242038880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117023) (lf 9371720695450234617886) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 1080969472007602240) (lf 1925351) (lf 1925351)) (node (lf 141304358772929) (lf 9445480653445977653284) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1417387) (lf 116559775957036) (lf 1417387) (lf 1417387)) (node (lf 57729796874249) (lf 86869741076510) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 140751649374228) (lf 7315742763) (lf 7315742763)) (node (lf 3457357) (lf 7010564482205951082538) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325701) (lf 15033172003) (lf 9003056047545201262654) (lf 92919001325701)) (node (lf 1089973376418857106) (lf 139654083887216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858317001) (lf 8265042160611307880494) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057660081) (lf 8560036922513145774088) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428007049) (lf 900827140340645946) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 7527172385566955733016) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 8265006138411358617658) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 792726996127137812) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592305) (lf 8855256897381701435422) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 1144024264971616328) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 6789203550022498926628) (lf 3522841) (lf 3522841))) (node (node (lf 26941189316623) (lf 11677958190) (lf 26941189316623) (lf 26941189316623)) (node (lf 7969930299079227113608) (lf 8855355982071061905448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 950352991003951142) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539287) (lf 9445669807928862441514) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 9445561724836340236336) (lf 1597575)) (node (lf 131403519221903) (lf 12483231802) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052440094493458500) (lf 7600896322462261133356) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507192058063) (lf 1098994319367241776) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1679493) (lf 1080971123154092056) (lf 1679493) (lf 1679493)) (node (lf 93696104730989123407855638) (lf 8855193843688383250456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 9371954891426951331886) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 9002893888271801679880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 319523) (lf 1144021520621748288) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 954846691940007960) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 1080966173204283450) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 1062947375842476052) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447385737) (lf 112160789856286) (lf 128104447385737) (lf 128104447385737)) (node (lf 55531042054213) (lf 9371810767442782191646) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 1080980467123880020) (lf 15638257831) (lf 15638257831)) (node (lf 3408183) (lf 9002947946860493013028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3473789) (lf 9445561725935851864114) (lf 1351813)) (node (lf 62126769446959) (lf 131954818023496) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929432590) (lf 8855446056262632734764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1099005866588143720) (lf 1974385) (lf 1974385))) (node (node (lf 927837190347636870) (lf 1008898686447255592) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9076653869361651826838) (lf 8855220865286147522584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 864791192066850870) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 9002776797980024717326) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368103) (lf 1144026468625399884) (lf 1368103) (lf 1368103)) (node (lf 34638307647519) (lf 7527028273677414498334) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 9371864829330008408128) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889590897) (lf 1099005860212703252) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8633859947400709554314) (lf 123156577386536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 9371873817837565493278) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205353373736) (lf 950356287928270862) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 9002812839971183280166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 13087653934) (lf 9002947957855609290808) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 139651802185806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 7600896323561772761134) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 1062924286098046984) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 878304194132918326) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 7822257240352062128152) (lf 8120639513) (lf 8120639513)) (node (lf 6510288981) (lf 8855446061760190873654) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 801730896981164052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31338833174565) (lf 1144037463741677664) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866543) (lf 7379481342685233922078) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990891) (lf 1144019866925105216) (lf 1990891) (lf 1990891)) (node (lf 141304291655872) (lf 7010528450110397169700) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 11879686309) (lf 11543740460) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485861384) (lf 6715398561528040243240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 950356289404665892) (lf 15906726091) (lf 15906726091)) (node (lf 3440975) (lf 9445534699940041080874) (lf 3440975) (lf 3440975)))) (node (node (node (lf 900803497552822404) (lf 16107044899) (lf 9003083069142965534782) (lf 900803497552822404)) (node (lf 7852204083) (lf 6198817661073102192664) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595529) (lf 9371846805035894243374) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014928) (lf 8560054936911655288840) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972878684850667656) (lf 1008913531397734458) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751532957909018) (lf 8855337958876459368472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778333) (lf 7600959380553625829434) (lf 778333) (lf 778333)) (node (lf 114852675792889672658419804) (lf 882798990016725012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57728186064937) (lf 109961363914776) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575601) (lf 7084387480700872769566) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 1008918475039309900) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 9002812838871671652388) (lf 3178789) (lf 3178789))) (node (node (lf 61026184060943) (lf 109963377180726) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443753096) (lf 1008898683561574440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218402152652) (lf 950356289807319082) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3490139) (lf 9445795908718429044778) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 9002866888664269963312) (lf 1335443)) (node (lf 105015105872015) (lf 112163071557696) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 9371783753541599313964) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507191861423) (lf 950360688390766642) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43432789794827) (lf 89620399226904) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107957911) (lf 7527046284777389129752) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 95665834098734) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 9445831918823750402056) (lf 8389566565) (lf 8389566565))) (node (node (lf 1368227) (lf 1080973874818842696) (lf 1368227) (lf 1368227)) (node (lf 35738356211759) (lf 1008889887468552216) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 1144016568390189114) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 882806686598234132) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128105521160329) (lf 131951999451166) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747322053) (lf 8855337962174994251806) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 1144030862041382996) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 9445777891021384646692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 8781695112063214223410) (lf 1006706695)) (node (lf 62126769446953) (lf 113263388508236) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967751) (lf 9372026947921477763116) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084202545) (lf 1099008066416705644) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 115460667523219) (lf 92369916493864) (lf 115460667523219) (lf 115460667523219)) (node (lf 3825655849) (lf 6863008534118911098904) (lf 3825655849) (lf 3825655849)) (node (lf 1777815) (lf 8855337975369133785142) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 8707655914397899292686) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120682653817520134) (lf 116556286296131) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691405487) (lf 756691607138664478) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564909264) (lf 954868682172563520) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889525313) (lf 1153055653616320532) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 26941055131685) (lf 139649252048936) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 954849990743326750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 116010288283668) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375433) (lf 9003083055948826001446) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40134926082057) (lf 13087719478) (lf 9003056044246666379320) (lf 40134926082057)) (node (lf 3959873587) (lf 14228095060) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 837765196256067630) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074449) (lf 6493992579054663139336) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 837753101896597528) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 1080963974449463350) (lf 6510288969) (lf 6510288969)) (node (lf 8523849851) (lf 936838887815544852) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663433) (lf 1144046259834699888) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551833759) (lf 783713204902936606) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990819) (lf 8265096218100487585864) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 9445498667844487168036) (lf 3350935) (lf 3350935))) (node (node (lf 15906218149) (lf 105564793733166) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614601) (lf 9371765736944066543656) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 950360687451242532) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 9445561721537805353002) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900812294652502148) (lf 1335416) (lf 9003074065242245660740) (lf 900812294652502148)) (node (lf 3825508373) (lf 6862900447727854010392) (lf 3825508373) (lf 3825508373)) (node (lf 132506252353737) (lf 918829989548884014) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464106941382832) (lf 6789194527430081380360) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302559) (lf 900825489529700416) (lf 1302559) (lf 1302559)) (node (lf 16845889723) (lf 7600977376260437671960) (lf 16845889723) (lf 16845889723)) (node (lf 761883) (lf 9371846811632964010042) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 1153014971685486612) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953526449) (lf 8264979101420431556638) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 1144026463994871884) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 7674674287159932289060) (lf 3326247) (lf 3326247))) (node (node (lf 34637770743823) (lf 123157516910646) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302214667) (lf 1080956277868068904) (lf 5302214667) (lf 5302214667)) (node (lf 1080994217999302828) (lf 950373881993625642) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3440993) (lf 7010564485504485965872) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p29605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a28d9c0f101e603541725151876e45428d8c4cf01e51db63e2876ca35346a441247e5900a1f928d7c52909e214ea8d6c83f0fa546ae11f89d2a28304848a044a1891a1282415c48d105546a632888179032205a8d3c3590a5a445a8d2c52f222d468e29781068c673ec40bd863290631b54158c2b1106146868cb919fa2661eb28ced18b0da9466e2018512a33318743ad42b19066207a157c2af09a20ac28cbc6e5232b1a6437d515ba2b61b428c9c0d509da03d28c8c48b0d2e12728c7c3bd00f144ae297912aa16f0d4c85b518d888602e28c5c5b5103d462616891878d361b528c2c6b3224d460e07e917ea18b1234862518189e603d28bfc29722fb0bdc8bdc7970f4320cc3d0517989160e5424c51778dbe44e28bac03101351e5641f8794a2e7097c81651718a5e0344278810706f214ea311c62322d545be36a90eb0f2945b689e881c8fd320fc3f484b4a2d71afc3618562a2d314b48a7834f09a21c6229bc52908fe13bc29b47b58f6e1ed28b3c8450fb320643ec51658d321b5284bc6b70586425a8b1c52f06b2041a8b0c4e30b4e1b628afc4df08d614d28aec1290045456e25883d4a2b314bc8ac44c9899213448acc341020d455e14b879990461e628aac5eb2119447e88f883ca2a71eac1b951518c3611328a7c52d069e041a8a6c6eb0dd2158a347c4910dd21a3a8a5c52d0dda0d6438f44a5891a1292250c39f094145262ba85f8a28f12342504803900a200a03fc52d06c2187438e407d80fa001c03f46278c46189c2b151458dca1bea308c6110c2a158a8a1c2c1052d44a6297834722511e763db879ca28317640db513f8ff644f641f883ca277149435d83230e0d44e629286bb06761c1a89bc6bb0646449a89ac3b707e944ce41988308fc31f8437d8823106944c612f828887af0f5c897c7df0f8320cc3e0512d90461f82895c3512253037408351278a4a1b7c394911b0e0e449641888331081448e06880f4a14f429c4184775900a1dd2890c803100a209a88fc83f0f55447606a86c50565446e39491198dbe1bea88bc0d1020d39d62948e74a22b13ac251482b873e128a3bdc0630b3f1dec41587628b3b167c2ce84d2a16f1bb43628718854f047c2cf90b680ab047c17282a709a6167c02a51138aee1712888c5df21ef048404390f6a21f1544352510d8aae1a9287ac5d9010e43d2885c57d0bf9430604390c0a193166c2ef90c902a117462ab85f8855b164c34582ad0e221b22040c5d1040602040d84187841e165c0c390dc84d3048c134405580aa0532884c0870135441e091868904d91eee3fc87baa20b15242ab85fca207108c28951018afa1a9287fc5770d4943f6210851287730ee401150fb8712125c1ce50f98246004c13650f7839e06e287ac1d3037143ce2bb90e0a1e313ac26950b780aa053a40dc0850165203e15490b68f0f1e1c40d880ea1df195c2fc50ed8af6434a875c83f103943a61b682e68edf06f486943b1871a10a41d8441f883e144a3b0c7610edd04ce08e857b0265439e2c0811d026543961c683b0825b047401b81dd02594376027814ca1731614097c11d025d3a0608e90b890170474740478390561dea3afc11d037a43722c3c11d0076161c09941af835e173c3c185430ebe202a225c38f00a2112c2cc83be835f173c0d750e38baa175c28941478ac6008c0a3856300461b1c06f82b6826b04742c28689026a002c13650e18d121a9286fc11d21bb00dc09650db823a002409a50d98b0a434a86bc11d026943562c281d721a7047401b8134a1a3084c12b50b7823a42da867c38d0076161c1d650cd871a00ec2c383aea19704742bd812e8f0320ac3c050c9802206da863c4bf056d431627584a4a1871a2413750c1840e06ca85fc11d025942f608e803b0b0e04c285dc5e3011e06e285cc5850d1209bc0058134a16f0bec740c26904d6002c2a481349ceb13a429c45ff83c217ee2fd85470bfd04f608c804303f604f23b8c83f0ee102ee2bc85c2817302e400880ba8d9b39d4366846708b2294273ac6cd146e11745184e4d94ba392e3508a708d9b28fc5228461145d19063668640984701042c6813c97ab2f542d58c228c83190437a8dac9c9312e425b8ba1811e144a0f4cba11c9239d40f48e4c9c9307cc0f38e4897433a0472581ff1ce52cd641088230f5d172e2e58b35174216a45cf50b5904a1f1640c87c4a1672a0c54585a71519172e2e58b3d0b4e2cea2e5c5ab0b5a2f222e4c5cb0a8a1722858c67504b13966294848d09d2134a378c16102aa3992377c6ef1cb209e473346ef84fa09ec727444f8a5211c4201844e8c8f1bbc325864720b51bbe807864320210fde37886ef0ac50fc61fb84bb07e142be08e8587026942b62ee85db0a2542ae20385130bb61152854c4f301f116de3fe85b590661f7a2a0c5b70a8216d2853c8330ff942961fd8416a1471bb438d50a18a5211ec29b509f880610aa3edc6ed0d1a09ba319ce6b1cfe059474146318c66153c31845bf836e178407dc5e30a2503c607d84bf01e111b61e5839b08da1ee441687da825704ac2df81a2a13b08840a8509b8aee170a84cc2bd062e425e12f8296a12b032c06180eaa127139c16586d4a12328a45328111134112a624584a909ee1272564cac9059e0b0465b4ac995d20af456441298112144a08ac1150251) (ReplayFast.packedGroup 6 0x4302945c00900ed480626c9200a51302c422a41b78bbe08640db47738ee610da943c27505ed4a1604381b6a507012c8ec52818032002c04d527f8722144a919c699246549f630e90a287870f0c36b527b8c36113293cc4bb089949de3509144a4eb0d34314871ca4e70ccc30352718d661b52937c2470282068a936c6df0d661bdc36886390e0949ae1a4914d0e3118960b590168c4318943108562a4d3029c08252678136496c0945265877e134a931c82f0ded47fe24c91ff0835429628d90a523fe1262929c7d1108d1fae37287ee87ab1fd43e187eb0db20f5406382bb24a549863e48826a13715dc887909aa4bf0bdc92ec7a71075496e34386a4a4b3034c03c525785861b5292ac6ed0e3d494e02c80f8a4a30edc226524f81aa03e2926c06b01a603ca925c5a905aa1b6a910c5eb24421052924c61b0e2d491e1fd87eea48b12f426880f2a48700e41d543af8072160c1d751f9876a4252055c51509ae11941ca91f8814b02940558022a13f11cc84f5241857603c291fc6bb23e548163e187f5240948f60688104a477034407c51e381a6478a91cd13d235a1b7c3028705096210da91bc04b034548d61c98691228d13362668454a4670b5c36a5231891a144c25180390842482a1ebc3950a360f5c24d522fa33a1272916c039075948ae8e786f6a453149406586bb0f92211c38251678862459c3825227810a026a912c09d01ba04122e6c5cd0009488e20c92218a0a1bda90fc51d01861a8424e521d8d8a0d7c38f521b808e01da90cc7370dbe483e359920ea42f0d6490ac6ed0e31484e42180cb0fd51dce3ec87728c0f181c384521189661b52907c6050e0948362828704a41704a404d52098dbe1acc382512fa25e1262224d0ad0892102a8ddc2cb23751fce1da84328c17182c2d7c5af0fe62032903c0350755481634b85a722b5480e2be85f8835f037c0d745b78b6e1262900c395093610548ffc7cf0fc547f63ca9096a3f710dc8b38708a35746ac08251f9893616d43fe85348fbf146c1ca87df093547de06b8022a3eb1acc8f9c6df0e0d47c625f8104a3df160c1d6518ba3161262356c40308991a9e35685490d4d47b635b84dd09161a5c28e9093103a207c3f485b5078a12628f5c3b507f610ca8f4c0d7017d479e3f487dca38f42b431751ab813a10ca002c0050a8545463738706a1931b1438c50c18c02050411550af82820ada84ed09d0da142ae39c86972125427625883d0a12b0fec2184c238c0e0ce4385483f82820aba419c3b707d920b601a84a29047037c02684d288db179c37b41af81b2008a08cc119035d0e261c4846c904314648e345bf824216fa40cc52b2155204e01b90ae9013137484a480788ee454211cc239235520160e490c08ff3048486446f182be1bc23fbc16718451ede08f909c836304640d8439b87120e6a1cec3890739127e245849e8867148c219449d8916127224cc48b093114d629085348e0f149438341038a4e040a384c5250e111c1629287048873148c21c44378a4610da218c523086110d629184348f4f1edc3d347938f6e1e4a3f8c8050fe11f2640287c88f8f20143e347f3905a1fca3dcc82d0f711f3e40c87ce8f0b20643c247eb90461faa3fac82310411e3e411878e8fdb20cc3f647cd90661f323c6c8330f191fbe41f87ee8f3f20fc3cf47a98f52204a3dec7a90f7910063fc84008ecb1fe43b245439012150a3f9c8070a8514263fa85088fe31fdc28447ef8fe214223f6c7f30a1112d63f784b48fd71fac25a47c98fda12d2200c7c9080104fe08b813ea2bf14848af4307860e06d42ab81b323cb0064137429f8d1202f414f826c894313ac250470b8a4a1c2a849c6b72125445624691148103046404050dd823e4372861c1232185428e29690a28fb7048c3ed43a9871a0ea21d7c38d075d02fe24980be82630474098414f823e053a0a8c11f02a106ce09081b28a7b14a429e45398a5214e20a6c11f0299052e08f814a8293047c0a444a7891a129a251c48d0945102e1c8840a87570e341d543ad871a0eb229fc5290a7d0efe1c783be837704840dd41b5824206d20dcc121037106de09081b688a314ac228444d8a561132229c52b08a5115629584548e3f14b438f47178a5a1c5a38dc52d0e3509be091826e84e3048c138426d824609b2135c12304d5041629781048e3314b438c471d8a5a1c728e6c4ef23991a3e35f868ea1eb048487a4187823e061a85dc1212175428627790a0a3c7008c06780f28a7714a4277853aa3c314a4277847f0a71477e06e835b021714bc08551dd86aa04262978108a3b745b436a41078a5a041a8ecc03100e9475e28c86df0d66471a083c0dd06be041a8eac4d101e9474e29583b709a5473629491cca3a320e43e8c8050fa1473e3f288388f830ed485283d30f821f323efd12f07a11dae3ef84b310661dac07551cd88f614e28e3c4e10e72471a8e5c2b10df54726238842aa22f14a488b51c790621bea8e2c81f0da12cd659a8372a23f11ac32850eba23e0dca3e9d0eb0fa51f0e41187c2a387180411251c18db2207441ec83f0a4a20f438351bf8dce149419786bb0e0d46f616491bb8d6e1b623dfd1ad0f7d126e245849aa37314a429d4c218b5216b461051b7876a0f5240ac6530ebb20844118814800b00143fc875ca16f14b485b51b582f6)) (q (ReplayFast.packedGroup 6 0x2c3c061869b00860b7415d8b790d4e336c1868ca90dca0dfc1888f0d18334adc6074b7996f22c3c06180430d4e0dfc34d82bb1e1a0e0479f830d1a261654188916918321b7495b4b79961e030c34d82dd05da097c3538f1904d202f41ba91a2968303f437287de9627468c81c80d704d12c3e171804312fd2c2636a82b10e012a76565825f15bd018e2d8806310231d9440844c98dda132438c4a8387f610d244ecb230e562c7244cc5110e351fc606d91f68f4f1e9c56f47df84be0cb48be879a8f9317ec846479189b6138c57947758e9e1dd23c5c315212d1dd68dc84bf229d1af693086d889ef13dc391872b14d913de53a873714dd12d637285eb0df90a26058810880870b7417187df00861af43ba84db0d6e2d0415d869b04be12d406180cb0d4e372c14483c30f161e443ca87e5212e487c1c0832d0a762e8a25ac69b0eea136c35b8b41061a0aec44c91b9097a12d428d87f1072a12643ee85b5225a1e543cf881f106a1b5427b87a7951e1e6e06692dc89ef097c37287230dfe0c442f88a79154e03f419686b8896b46e425e853d04be136c24586b716820aec44e84f70f361d8439b8723096a2a1458480cd01fa0cb435c917b212d12d68dc84bd0a7a4a9c2388a8b161a2ca429380cd01fa0cb41da86b90f4e12d23cdc6b7151e2c1c293879a89ef136c24586b709ee14745478b070f3703341968471212e2c3c3cd83b50f912266390874f11321474949489d89b614ec57d8aef0a3a1d84953873715ed1fc634d86b7061a146c44c853b15f61fc42f883111539226626d87210e9e1d8494947f184be2bec54186e501fa0cb492f86fe8eeb2d0418682bb0d4e136c24586b70d3628643f88a7f0a4e033444c86d5103a207c89e87e90b6a45dc570874f0a7a14ec5688775076a11c456a48998d36136c24587210e6e14ec56d8ad1255e4a9c56a8775076a479a3f8c69b09b61adc06180cb1b964aac1e187210a76364c5bc47758a3a487c24c8ad1072a2b4a35ecb4113360e041868a110fbe0cb406680430d6e0aec12f82970f32210c35e8a610dce44e43b9c72314bd1af607e832d019a1adc15d825f052e1e5c3d091b9097a1ae61ba82f70dba1c62021ca5d05c60b7402187de8b9b1dcc08140439c960aec1868b410086030c9518a708087122c589889d11322b745468b2b04be03f419685270a3a1a8437282f70f461e943cf878f0f321dd43f8882f22620a1c149829702061bfc06280c10d721af404180430ae217323efc2dd14062d043ef82dd13f947fe28f876096830e0494e47df861a1f7a53ec51b072a47fa3efc2e305ba1a9c53e8a0505ba27cc16e87df05c60b744b847df8576030c1c087de94fb1a6c15d8b7316c229f437280c306fe0c445a08f0ca5c34b0c6664b19821e2c6296fc10f15ad127e17182bb093e0aec35b86970a3a12743f3879325561ce48988a12893f033496f8d130d360cb424f52df8a2a033434d849d0fba1e540878adf25bb0cb484b4b7d977e2ee45be92db8e7214643b052d98d6e147434b92ab093a1ce43f38b7f0f2644c294bc7f110712d0695b8b409b271adc06485270d320f0c50547df8192149c34c91b909aa14f422b853b0a3a487c896883513ee465c1e1873709621b2c50087df254e27e2690c2ef1ff533f624e8cfd05111e3612f878c970b17c437e480999fa44c23c6c32b035a3f3a3b4d1311a211d8634c92968b0b0aec2ca87610e461ce42c28cdc8ec31d8466d8b211b56364434d88088ec31cb453a45958b2a34843968d128daf2e1456f810f1a25165639187391a2916161e387230e72364c5918699226233f490f44a98b0a435a1e3c4e10b290f0e24583c30fba1f9c2da87e90ec2207c07583c70dad127e84b87970f1a44c21e1c48b0952127c96c80eb0ed21d843f4882907854b661e283cd0fd2207436b513fa27e14d2589c0cd01962a322cac4db09ce2c4a1f4c51b09390f761f483dd09a5164e2ca859309a52bd626b84dd09b22bd296bccd504be343241ec83d0a69077e2c081df21ad4b2635992c8a5ab334c5df833b1b3d4b4e26d92d18d36146c917449b872a126a967d1cf22314b361589118a597147428f8d70a5931adc50352c7a58e2c640878bbea58f4b1c0878b1b2542476a963cbc1258b1a648edc6df23b61c1a961cac3021e2daa960c6b30d6e335295fc8030a694af636a91210a694aee35986b715994ae64c189a1021e299295bc69909b6147424e87e7225a1e4c41a828b038a1bfa95ac4dd243e17c4959d12d106a1bfa958c39521494abe23c853c83a7074c8a052ad870246e23cec79d10914aae26d92a98d2e14749174cfd8fca1e42404c4e70e420aec396872b1012127428d8cfd1a26346468292a788fa14f267ec25f065e0dd481c48098a4a1adc065848b09ce1f743f385b50f2a1fa43b0881f10121b5c1e392a51a26346429b8cfca54b0cbc84b52a389ba487c3f38793140644c450b52a18d361a6458c529f8d361a6452f529da3720dd425f91a2a537424c8b691bea5330e041ba904720f20bbc87b8ffaa5272b2c5958b2f15be1adc26d869b25254a5e4189196a2af2c646698d9f1b36342c06586b7237e0cbc12f915710854a5689986faa527476c8df50a980e60b8406a90a887470e8c88a52918c3a1c72947c61d0e3520f641e87faa51b1a5c36a50c1813a) (ReplayFast.packedGroup 6 0x4c56296848f071e4c263629308a62713b42515311a6221d1c39a8964a623244c3968916a61f0e441c7927aa61b30847418f6702b23ec2985c19121954c1e983873d0ac64c144b1530981aa134a983c56312a24c163a1873712a94c0e482839512114c0649b8927072a2522915c4d70a6920ce28e922b09391c0623b88328bb71ca489d42f586ae4852179c2f50a0e0bca2c8c5910bb6158a37cc6f909fa1c0297fc5ed0c9d4bf64e680a31381301e087896c980b14b429492ef180e301439c8bfa8c33001c008809a876300e42bf83b08c2718643098562a5f7043c4c352f994360cb450341318b2e05f42bd8131000e0532714cd49172a043c5754c078a5a14a49778c069beb36846d68df38e4e36ba0e9c08703a517962f285628fef045c3fb4de3899612e40794dd3806e008a3bcc7791ba6378c0ab8df49ba705940b88dd28ef337cc714815b1bc11d9604381b280c31de43b28060a5ef132c25c80f4a5cf4b9c5cb4e0f866a32926f8d2f71c1e37640ab8df0a5ef4bdc6e981691be54bde0ae81551bc106c62e781b096bf32545af810f15754bd63918c92a5e7012c0a652f18b2e0532977d2ef0e4e1c8c5fb52ef98061cb45fc52eda52e1bfa975c32906460c745b052e986760cbc5bb52e7865a33d2972c59b02994b8e020813ea5c31d1c39d8daaa5bf021405a52dd8e5a368a3d4c5b10eff1ea43bf52d9808e02d283bc9891c2726dc087896a852b0a547148e0f02da378214ac2951c2605c46ec429582d205dc6f141f583ea407c7e48201205107d60fa907703d63f8a0fac1e703ea3fe2149c29509660a4a96bc02702294b1e3de8766a587183c38452bb876a117c219492b821e04445724929925624a401152738d661cac382517b89e203d2817d17b1e423dfc13c902ea3eb09fc13a8f60a2f745ec78a827f1ee545ee13982751dbd416682c827f04ea3dd282ccf8304f240ca829cf311f3209fc82c500d8e4647d253ec4d914f93f3e26f845f0a693f0e28c85349f4f1b9c93943e7806a15e41f383ac9e334154806864520a52c4e3598b129cd7205c4004e5d8242047c0918f191f9e3e9c0f68fc2984330840b6816102f23972610cc2102e6056c7354c21a2f6397a5eac5df250904e6668813919152cee4d38c2117aa30ea45ec9510b4e247245cca97021e2cea45ac5a3002e003c1c688b9117a01d41f985a711694ade50992a392e6043c4c8529d80860ba23f3d009202e09d478747939ffa402c1778fc485171f9c3c9828a9fa706b47e952999eba3e840e08f6aa52709ec79f5253841647de2ef81b49e8307047a0517d80de01ac011517b82ce3d0a7e9c22f1ea13ed60c790be9f5b40247bc81c520893d4e7a98fad200606fc7ba4fad8382070c7b04f539fa63f0c0e28f529e333c640f381f91f593c667ff81e51f693c467888f191eee0a0c76b4f19850209fc78c4f11a06a3c441428f6ea2ef13a48dc51518d6645428b4c5170a69455e2a6855f0d4944e628b84690a6944c628b84650a6942ae05680a7004500ee01d84a29ce7154c2ac862e9b97147c6e54e4b8a0a10c26e5c6df0bd613a48dc87211cea115c1fd921910821f348998415246a1bda6c9c3fb0c0a106492987049a431a248804c1984d61a34345871896fb1a942c184a2965b1c8c36f8b138daa45b4382482b89d620aa2ebc5d708152b0e01c84a2957f39cc0718eee8f6f45ac38e47a7a346035c25f80db0212128c04280390045077e01b81de8f2f021405b46238e32188c38d46b98dce20f22c2c5110855127e25f84cf07e50f1e0e28f5680870c345968ac30d361ae4061849f021e0b8c02183c70a2a12742da881f06ea0b743538797212642ac3a189a30e423cac8d180d709a2036c08482691e32161412f82910e3a346477586150f6d1e5e34d80c30f2e0e0479f47978e72281235cc381061a0dd424f8ac3165a1a6c17182dd0d4e2afc3a1872d0e722c9c5978acb15be2a745be8b1320721e9c547826b0f2e03f434587a10d712df6195832d15762a3c5bcd1a309a201fa55fc2dd05c6127c5968043078e2b0c18686a706ea1a6c83c8b790d5e1adc95d871d157e1c642ed86e904d643dc690904696f3145434d82e305ba0aec36a881d0f2a2de45658a9d0f4e411c06b826896f30aec171876112e52c663968739165d2b0e1718043165a127c16e8b79078e0aec60c8343069e0f1c97086b716fa2b0c58c4c1985764b046c983151b3e1ce428c8761183234326c9d2c1062a0aec39692c522ae30661a092c695af46fc3ce92a495874b0c35b85190e720f1c5be810f15862b5c35b876096f3127c52f8519165a1ce41718043078e0b7415d830d16f24b8435b876125be2df25bcc30d0d4e2cb452f8699093e1ce41c08f3f0576475c17182dd01ae09a4823827925ae3e948b481930dd63a7c94c80e315ad2cb65968a5c81af035c8d14b2d861a127c28a84d705c60b7453886a10d4e260c061921f0fce44b43c98835142e0aec372913105161bfc1bf83111e1a071460847698e4e2cb224fc04305c60b7424f82bb19b22c7c6c784dd0186369c350921f0fce1e4c1868768893f010c24f8a58961f17c4584449f961e030c16e82e300862de460c83c7061a2dfc24f8ca898331a9c06183c705da1a6c15d837f06ea3c347958c19065a4b645e24c1999b60c443728c1896f3))) (q (q (ReplayFast.packedGroup 6 0x252e894894b0d6e333c57b494b892a138428b8cbf0d2e337a473d12911ce2c7466b84e705964eac6c6894b129a43143d38da30d220d3c28f88311b494eae89493c119ad333e16592d091cf239c34c8a6c91cf4efc3c548e5a25228023c5d129158e138418688e50d6e1b5440e881f0f2a44cc9d58b2712ba256c6cb8d1901961e2c3d348e5a252337c47288e7199e475c3d3834f19c14efe89493bf164e337c9e0c2cb0d6e4b429dfd129158e138450086b70daa207c89993aaa77b289c53693b7133e298c9de82df23261a64353851f27821d4c83484e1277e42a416a89b8a78313849de82df23261a6435380d50d8a0c449d58839100645a422d840d0bf6147c9df89d314a213cc2f88e3b23a54efe52d85b7146d4ef653184e1061a1a649d24cbf999e16dc65f53bb8d6e495a9dcc04b00f1104689985b50a3e136c34b8499082201a22dbc465072a16dc29a53b7a732267a9dac45108aa0edc24453b3905e0cd49d8d13d20194ebe314840aa7570c3418893ab18361a649d6c5f10df14eae28f91968823104437b53a9a2661f3428f85f124454e9e86784a6a74b280450a916f858645ba9d1c465146d4e8627684a4a73f1a6c24e539d8b46069a9cdc1ad05f12b1e16b82c3158d1ae619a86b8a733298c0878980a72f4dcc9cac82d01e54e4e11e830f13ad4e4634c938b271f0ac436947b1846e0c6430483730ca2205c3d853338b4e16a44d74cad86420c6c65652eba5d64ccc5c3519f86e6467c37c4a838c122a0a9c6c007001202ca89ac4ef08ea44d236cc8150db1269e11f823d134d4e2e34c85eb0df14e262f785f11a314e1e359851f0dbe4e1634c85eb0da24e0e15886f6a70316e42de914ca6ff1adc3598cb8a6fb1a6434d8d40a6f706e42a390d6a6f30e3c24784d2a6ef28ac4ba921f14454dd62f7864ea317136c8c5420d8422083438f5373a62613b48f784a4a3c712fc8f15371896e13140795299a5324dbe9b781c5037e3fd29b7d02503863f22145c28b07d14db606780bea6d712dc26280f4a3ab12f48ea405781a6015a9b4c6b3233946c625d91b0a0a341a4793849720a14cce18d9332a6cf13b49a25365808e4666018807885eb0d5c17a919924a94d8e27980f301ea01cc172536193fe04444c75357a6ae43c29afca6726bb04444d1535b9336044452c518789b6461a9acc4f326260f94079535789e64c4c1ed80f2a6ab11a422e8a4ea25f21043d082f68fdb46e429c847f0ea901a6245851b0fd9019e89783d08003019c00080688da71b4c25586da87af119c2d383d6a6a7187c92853518d66147c9a7c699224d4d3640e913d26594d2e28d84db26954cfe35b82c723531a5c99f4cf98d36136c11f85a92352492a65dcd6319762d0467c534b8b4e0e548c5d18b0db51fae07e87eaa2df1adc8b7879aa6932d044fb483389b620ca857c35d0d8a035417090ae896b149c4f989fb1402281425a86e501fa0fec94b534786360c844f95345a62612942c18ac307594676271851b072a1a6c8ce534386aa468a463c51f09c214d43fe91330f9a1a5c46353418d8a1afc136533f89b62c2299ec5eb0be22d2299dc69910614ce628f839526554b4627380c325a14cde28f8697072a45148e78498a66b12ec29c50b5894a4cc434883930db642d41e8435b81ba0d6c8d1449b8a36126a999c317063a2dd278cc969022225fa323c6471e312cb63598b2ca5d3147c25a47df81fa1f7a91cc72524710f5e26c83d6a3770c8c9744c238d76308a264c3590991100627391ba87170e2c200532d8e5e4cb2915c5152455176e36f85daa50706149414fb580663ed23c8c4e70f21487e26e921e900f14b44034805824220123fcc2190ff145660689158a66313a4251532d8dce0c74383517b85be03548bd47078d661c1a361c6c30d7e4534308871aa1e31234878532b8d2e46768ce8498a643117c1da8430a57f144c224c08d089120c635988312231472602683db077d422e1c6855d0a964c82464c8c90e821ce448948c9922a1d1c4b148c5918a232449a85ef12b9421e34d869912891f8635087e0a0fb4afc41c47e18fc21272463c51f2445231646285eb0be2231a462c92f0bda231245ec5c3117a421a6c9c841126344cc37b49198bd6215622e8d928c5715742a586a5123221ec98e85590aa62154443932d0bd614ec3a7862b110621b4445869921152156443888310aa24a68e6886a90ab152c2a985c310f64c7434c886b013221542f6932a923321ec98e85530a964cbc2e191c9125224d44988699123124a62a58553265e170c1c6932910f64cb44b18925128a169c1ca869b20f9246639b838d2652003c010801d002e4724494891909b6169c844907d0e9e4c0435986d1103a0c3489e88f1066a40328e4c38d07224722498c38d07224724498532d871a4ca443d931d0bd64cb44908941072a1a8483f532d8d324cb2997c4ef08ea14e2996c54b0aa6170c43d85eb263a4cae84385a710d14ca62749146a11718148455327871a15742a584e926414c9639b908ca6470e342ae854b09da4c863529146a63f1bcc289531d8a9615642fc80990bed20ce34b8832a63301cc98c531b9e223c94986c2731dc9308643a810f109922f645e894c8de3308498686f11e9205ac7375319871a0e3c27983f29fb74c5c7ed81c51f894c5e0df81c32021) (ReplayFast.packedGroup 6 0x341c92e8d98987f12f425f82b29067147c29393d3106617c461f8c1b01fa3382419d3d310663664683833515a92cee07f80b920ce3b1c2f892fc95a3151c88645218d0e1bcc2a3925a8837106c29093d515a22cea6c9d2f9066a0cec4f94ccd808e01d2578cf3b01c63a7256ac6df1b252b462f5830d15e2103418885fb15a20e0456a4ad18bd62b443a78ad58d324232568c6990bd64f3c84686f91c723cec1bc882f20c641cc080827f1f422b44277932f0a72333422b8ae124722b52568c5eb081a1e44867907f27b24b149c385a715a14f6658d839515f94f3e34c906496774f54290841b279e2bc459d53d18e9e4ab61a490c89677010c2068311255a0e0434c85fb09de42342e485f1167642229e7d3d5279e1482670c335187e338461853cf861a2bc420683110d3217ec9e7874f211a3cfc83485f101ca2a8a9e7c40d0bf61a6428f93d1279e418e79d80e520c9252e35b894a9caf03940748e56a0b71acc99c40d9855e0adc06c826e9c27404482d863d20c514861b680ff0a4217ac20d8af1081a384c35383810f930c4434c87c89c270c342068af108360db407f85210bd64f549eb897f0d32384c83253d7862217ea9eac41b0d4d384e07f92b701ca1b944198a588837106c70953d38dca1b7c68d53d195b64d4c594441ba2ee1d3c1868af10622106c2f593cf8be230fc9628c1a883713a425293310d22106a9e6d0591e463b8c9e5c2731e2d106e28f8e7508ae0e4c37c841b10714f26362871ca4c71b943f592629b27364c80641db83b617ea9e3c4b90a254eae7d18f3d04fe419a83ac141044541562be857f094d3a3e79180e31d1d384e1b680ff0a4217ac578840d061a0c442fd90551e7a4eac833837520ea4adc974832d0d3220d44ff87f505ba1b4c2d48e12a0ab2bc4188836d01fe14843a983810a5a25fc20685fb0bd64154862911509d60e849e2d25b24614156206848905ae41542338a34a7571a6413a827f211a41147408fa29c83465c6c6c5a7271d357e74f80e31e7d2bc61b680ff0c6e14843a891770d4e4784957830d0a7a115c34c8f3f237212f43c8851f06222bc415d8375008620c483c807d02023a7c76780e301724a444c34af18d4e1e4428f8e411e7e41a407293ab105e20e43e887e515e20fec3f588e715351fae29387ea95e32c2c8bc8af0999b147c29380fd0dca4d4c3f783fb1621332626d84e31abd32f634c851f0a4e32a46c68ccd01fa1b948cb848b09b620bc41c87ef0fca332424c8395197930e661c8831258a0b545f04c3998722fec09282d51f0d4f0e2958512a77f17640da53bd85ae1d829d9c77102054ec62c090d6a7074e0c36a4509a25a14229d5c699232e4eb454d52c58a3e4d4a6c6cca926a63372607cc0f066a0cf462d4c0f9a2a0cc464b4b9d8d664b12463c315069232a46078c4b01fa1b946c691968a4314844ce88c70a420c345ce53a7a18a4e9a5d9c57d0d452e765338b41256d231e29080ab27562db454488c7061a2dfa463cbc505ae139c28f8699232e1d84418882f10721abc2588bc7235a1f941a4874d243e1c745dc86010c36231c5d98b9d08b2425220dc7d108354eae29080ab14ce4eac4ff525d866a49729d5c51f061a0c449d583490e9a1b1438e929123ee284c4e889e9035a0cc47f253aba56e4d4c53452a385ae4b425becb7d0949231e27590c5222a0e8484588c6a46f16b428d8395231533261fc83fb100e3322290c521254625a44d182cb0d6e138428b8761246d4a8e290810f130a2d0494ac30d12e5495e35b84e124ad0d0e1a190a28a434a8c4b492a313464a8c05585212756138428b82d70d324a544ca89a508ca1acc95e52958a2e0d243a686c50e321b744ca84650a6a4a543fe53ab89c2145c5b284650a6a1ff48999197061a2d82951c10f130a02ac290810f09c2145c4bb84650a6a1ff48999197246f0c349514cbfa46e06a25bac4e10a2e32fa290c52112d214845ba93ab218a44541c683a1061a4ec44d148c7918e1a929d8c4e10a2e1a9446382d7134a1acc3b092a2a757268c9d586a70e9a1a6479f80c313354eae16b89a513361acc9684b7585ae4eac8629115061a0e845b08b730d22138428b8761228a496c35786b310722dd44018b1d22d2116c5b453ab85ae4a745b580c30d361a9c79253a9835e474a9a9c69927664512924d3b1105d3386208884120192c763a692488a43145c58e8521218a44541c683a1061a043c4c286910d4a231c95192fb228a0cd4417913d19c1231e360855f0aa21d349354521821e261427085170a420c341888699254625f44b6914501fa1b9424588c7105e20e43f7840f0fca12626c6c1ad1b19431e25e90c6a46f48dc03b525da01a1b7c8928b849b1b497417c4ce18e0e403408786e715bd337e19a9150999f1a5c9d448c78be2231a58ec10f12e1239e2f884188f1711dc9a940aba77a1e2c51388e50d6e03448a79159234a0c540558d0f1b4a368c1618ad7095a4b12055c40d01a2453c47286b7234a0c5458e936711ce138428b8d6b1b2e16dc05582832339239e35b82c311cd2c76068914f234a0c542799123057629b4473c4e10d321b5440e913d201a29ba3c5d3bd144e44a4473878b163a335c27382cb2252335c35b8da30a3e0c343b08d0e92971acc670478b94da1a643c584e10a2e252c65fc69b0b6d)) (q (ReplayFast.packedGroup 6 0x106293ec3570e9649f2969c5eb25f94b161ab927c87730e3c1dc43b7821a0eda911c7cd2266488a92fc6b322c949763a591769977187c112440989d22b0c9ec43b785ae28ac2738409061e271c92e85ef258a497c28f938b0d3220bc41c8b09235a1f9435784b10d6e1bb4277886510ce4ddc4fa848d07460d4c1db871f1442180465d52c585ae497496292d18d3228aa962ca2b09ce4e2c41a87f50db6169c50e525f89de1fb292ec2d708124974187925f138d4b063a590b6a4bf139c5158a270a3e17c434c874b161242dc35b89f4a4bb0b5c204830f138e139c5158a2d0a3e17c436f86b30d324e0a91aca2326962872917c7f50f861b6c91a83d08813043420451998d8a0d7438f46538b4e194a887c6c506ba4a42867c091035d416e3a592909ba3169c9c84cf5876a42d2674c74b255d14fe6768cf520b633a2204cdd114550ede362852923a60edc23a81af0a7e1024289870d089940e63a585369e6f18ec2184e2787261a449944dd18a3e139c6e88a0905ae1a648cb8761105e20e441a84af0fd61f943fa83fb26ee389c36d4f2981861f82713ca2122ee4cbc3a58a1d0b4e289a6e8c51f14124d4c5164d978dbe1b9467a4ba1974216fa6b3c6b7058e1b5266ac5750b8532f634b86fa9977117484a4ca78516289261cc6c505e930c6289808908152a0e22e80a315051936369875d0c9930963f5882e97d715148874be185162894419c0ff021a3c621ebc4eb222a43141d0908b15a21a9492d855f0d0a0e8c275848d0a2604a49d4840a8593497c8a2428b85160b248d78381061a0f5a20dc6990d36365a1ebc3d722f613c429c91af01ea03c49b580cf04d230941f283eb00e24c4c35387510e9e1034188838306f24f5c5f0883317d61a6c20d4beb9e1a3cec3228f3697c342fc3538beb17c130961eb84f101ea034c8cc80f08d93154c2ae86c926f130262ae855907224c7a40cc5930b85106e20d8a5f0bd61a64839441b81fe329c96a8cd5168234321ebc40d083645ec8d7875109e214e407a80f126d6133c067805900de01cc13484830ea21d3c294840d06220e0c1bc93d717c2103435391092416026c36e93df010a435c40c86f30aa2170c60483d7197630c42d38f2887af136c28d869b07ae1f8494c8c249863329c65d8d9f2582138c2d3851f270930263538beb9e2209d413e93ae97c314a44a586a7081a482c04d93df010a435c5f08f1117d61a6c98692d297d72f84788869b04ea3b1a5f0cd991b2e4b1468348338d4e20cc5ff8d971a3236c416a869b066a413259dc1251ef515562a68555023e04742e181a2918f136c917480f800e026a183c085060d1f267c687c784f240e232fc0d5056d104629380fd0dca1042183c04701650b26164828b061a1a9c32f830705be0dd43e38d911a26336c34d832d20f11f1e1b6840d0d3241e43e3830d197a0cb450943078cbe0b24353828b081a0c1c6c8869b20d20b541618bf919b642a46b3839521020eac03780f0860f0db420683070f8f02ac2f587c8860f0a2c188830d0d3203c479f869920d20b0c13a827f197a411c7d28fb500660e1c81593b1068a203c183908d1f823fec2f881e51811197e533837907020b243538311061a0a2c1b6840d0d32197c05593d70ea617ac37c8839106a284c3e387f5168227fc06a86c5056e419416a80f101ea3cec02c84f304fe30c47d0818117d5197e34c828b0e9a197c46380d50a3e475407880f5056e1354279804b00f200cc61c48c785161a644634b1d856e0abc360826e918f03548ea80f1056e06040a08c0f209a3cac13f8f8c8cbf1a6465e8d1505864132164c28b0592231c98984ed094a160c352925b0d0a197c1ba87191ba1197e98984ed094a160c07a84cb0cbd231e98984ed094a160c3a9852d0cbf0c449e242c994ce0a2c186840d0cbe374428f841b262613b4252858306221a94568925b0d0a17f438c8b1d069a231c1ba8b3b16820b245f04dd1851613b4206841b262612942c1830d062214842c386a50d1248c46b5cded1ba209e4713465f8e9a13b4252830d06220e0429080f5099648c220dd31305c603c4039803526e50a2e20d938724ba261414586370cbe14ec867807d0b9235aa867c04327d1197e3a790cf0576197a867c28b0e9e18dc206830d06224f5c1bc82d713ae17bc9f1904a87530eac1d490cf006a15e40d44d6b937a4fb451d428b930a4fac15d828b0cbf29d435992d114bd0a2e9f580430e9e14ec03e828b17fe17249f68d6a85171d3c8dc84bd008614ec29e89bd008601f415d84e706220dd438e865f14be4fb461281250d36030c14553ed8b5a017c74d53eb94da1d449f4c2d70d4e41a434d8a5ea7cf1acc373833523814f961f585c8a7c729d419a8a18a7c313a425253df8a8e1524379406d997e01b40d45387a4ba0c349c353dda4b6144a9edd3290d0a1a942a286c8a7b313a425291ef26614f561f2882d07594ebe83290150c8a417a9c3c4e922ee14a4252874f0622148491852fd8bde275a97cc5832459497620d8a66a473023c0dd5191a176144a765d06f02023b2a68acd15066a0cb466e4d159a2a0cec6544e8f9cae3a3a653c3350676329a0a2c1450571456e26d9190a21b10f42894ec7a09a04047624e9d85ae0b0c5664ce18a2642b49d74c3189c6169c233915a9067147c41986971862) (ReplayFast.packedGroup 6 0x329a034c3b705b201a4206840909e210349898539094a160c9ea838d091a0e8c27880f30a520222208c5a715050a2e16a925c80d300d41458069144500d616882d9076e13c42068035268a104240aca3709c64e9201ac035076e0b6427885390a5201cc208848d07464c4c252935926460e84044d25b0d4a157c0444411902a01a466780690822205452d853f13fa297c19085eb0d32467a29fc23d061e273a01ac815076e0a2c20682e51ba214fc9899373006a03c26e8c28b102a0b941db82d909e214e429f931307ca03c2667c9fd14be2d0450849b3861e096a40ac2d1081a0b641db84f101aa20549cb841100d2296c52f8dd11465205616883b705b213c429c80d526b242a429fc41100d226d452d8a5f0b524e42208c53f076e0b64278853908fe01a4206934508211b6e51d9349141514fe1db82d9235e13c429c847f0e9601a4206934514c11046194935114bd0ea619d8e0e80d301a41db82d9235e0a2c3aa828b075201a4208937f076e0b642788539184a14fa208c3b705b2035427886db08221acc1db83a900d20b642788539235e0a2c3aa853f8a36136c24a845708fe4df436a881f0b6a20541ca8d290ec2333c29f4411875201a41458a2c87530b4434d83a900d226cc20851a9872a2052208c4db23521acc19486d5103a44f48068410a353136c9648411267228f24d9c06905b20edc278828b0fd90ea603483b705b246bc145875500d2146c26d8495076e0b642788539235e11fc33a86a7082226cc99c86b30d320e5424a840d246e26fc17083a9209d26ce99d8a3c882329d49b48a3a80d301a416c83b709e20a2c20889b3184b0b0c4fa49b3857626be06a80f488230a2c16c83b7235e01a43a584110a3628ac51389f50bd61adc8d444118516125416c83b7235e01a49be874b0d8a146c24a848b09e214e422b8a2b144e17ac91a90a9265e26b451085a907f61934931860108222822034c69b00d112d61da86bc80d30b4416c83b709e214e422b89af278a01a428d89b30bd612d499f89f6896b26bc4d985eb00d20b641db91af0e96146c26d848b09e214e422b932f184a4e0c25a4c258bd6146c99f91a913f61abc9c8924b0c0218f492a8315233d26ce4d7806909b6281435b8321019a1b5440e88290f2a1ed484b8a1927260dca4d7c2d9076e46bc3a5806914da146c26d93a514024f8c99f40698d360b641db80d509e201a436dc2bb01e901a61db82d909e214e422b8c25278a46bc03485eb01aa136c36d89b3135e4b5617080f493670edc16c84f10a72115c26d8c25235e01a42f586db21524cbc9f389b28db708fc2d486da936726ac96a89b2a7cf17ac362835324aa180432685a9249626ca612c2d1184a0edc16c91af00d203548d7874b09b613c429c8457146e48dc1ca9339102a12c43f187c507a6016407c82e1137130961db82d9235e01a43a5851b09164cbc52882d107f64f9c50a8c2526a54f9e16c83b7235e1d2c52886c509e214e422b835324aa180492593e38be24f6618789d2a497146c8d486f9096220bc8d6909480d31d2c278853908ae29b49e28a3b0d8a136c278853908ae149c854932f137a295467c924b07f61804304881f13de0d748cc92550dba286407e8068a78b146c1ca85a72139333e6679385861e271a40ac4db0a36126236dc8150db54dde0de920aa66f16a40554ca78d8a10461a9925485b30a2c5128a670a3e4ddc52c84db0d2e4f644db82d9082227fc35b8321019a4f14509830f161e2742208c28b27b226dc9bb9337194e1b145338a590d2e28943538411142642dc1a982f50eb649549c289e888231a5c26d848b0a3e10448a2881f105e492c3f58a6307f20fec4038a4ea7b3299c9bb8a590d2e136c245851f076e4cdc279828b144a149c03990a913fe1adc16380cd0daa4cac40e83930fd20ecc1f985a30b824e4453153c58d6e0b648a2882f106a20ec3ca87f50f6a0a64369816106e54dde1db933709e61294989858314ce329c296840d24b64ddc4ff8b4114264ea61879230a6ef14b41eb40898a2602248f1509d89c6427299bca35051628941db8a67266e26dc16c93a914b21a5c91b533794ce28d4271828b144a329c1db93c514b24cdc50993d926ee27fa9ecca6714b21a5c85782e106a627a4353832505a241329e2c3b7275310349b3538781aa0b8407b5385864a08d4332901ea7071adc5844b858a3e2e129a9c51f22894c7e27680d5272d329e6538a67263e29a26c8c6990d3636429a5c4ed272d2f863fa918695071acc07e83350dce4f9c383884110861e843fa86d104ee0bda1dbc28b17c20edc5418984a61b1b141ae905aa13b12643f185b50f8a207c84e525d8b521b4a81cc5e308152a0e92e930d076e4e144be84db0d2e4e0c4bd90391302147c2f59353130e4b544b986ed08ba0b4437c8b09105e12c435b91ad212a25c45418601233225ba81cd03926954e1692e83b7270625ec34c83fb23c226042f5845d0a3e1be441c87d1082a0e4c99852d588ba17ac1fd851f25aa45129c1d32f24b94dde35b82c726711f0e3e183d0a4231fd4908535386522b5292ed25d261a0edc4bb85a705a24e4292ed25d076e260292ec3b726ee49743c8897d12ee25ec1ca869708b2429292ed25d26a54dde6749353a61a0edc9a5c987263f0ca49a8530d876e25d296ac8390fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x293c13085070dc6040c04f800483f7130428940a1807e015434c82d1022203fc041936126b6298c35b8b4109b614745848a130bda0c3c4e84083807e0434088852d006a03fc2468a431e324c4c9d083a524b64c8a01fc0550d320b441b6803f0e9645dc3539069235e0b9a01fc0550d320b4401a8527010613c4050825903f6473436d8539102a138c2d3845708e200fc35b80cd168228441db8a0e84b313c434c82d10a4e0e2c8e6853908ae11c412c803f0d6e0c84066839909c6169c8b0881f105244cc3da86f906e617b429f848b0d7a0ed418789cc873328cc28e933f0bda0c3c4e4403f8d320b444fe89fb10ba21644fb84db0a3a169c1da918b0da60e641cb881d103e20948d685b522661f148ad92370df246548db80c1086610c42f486e1007e027c301800484b30b442938a01146e294412c8a5a876f0ed424586bc871729044fc8a450a3a4cfc2f6830f13950be636982b10df1096635b80cd09c60ed42459261230d028604184f100aa1a641688e7508ae028412c91cd08e21b6c40a84e30b4e1b4c85a881d076a1e54507879b13f5096601a81fb93f22d0450640a18a5a1bb427893a88107015434c82d1021a00d404180a112e22d044b940a1821a25e48e6879112e225f44c086b70a3a0c3c58485ed12d9020e086803512f239d422b84e905a2043429391cd08e225c44bb898112f61adc06684e30b4e0ed41db86bd106a140c27c919480ab1a641688111006a149c07f805504b207ec35383d726b6284c43788730916136c28e80fd06361b943b091970fc212cc35a86b1105e20e441a80c501821dc43cf87ef0fca1fd408182f90106174c24c86d30ad600142a180a107150f7659a86d287af1b141b680ff06a60bd492a861b13d202e452783250767028c764425980aa00d41b6875b216e492c0f741fb806a01540f786c50a5a123441980d509da134c8c9931326ae193417080f3074e463a0f7c111148501560fd921100aa0f7435381fb239a1a6416881ef09e214e422b847104b20c941d982372672467c3d587ad0f5e46b489987f5246e1b4c2d386391462028c21a43b3864a0b4452d8a1514a2136c28e80fd01461d848cb84b3276620ba12cc69905a209641d989dd13ce2bfc4f043b381aa1b1434c82d10a5a0d7485785c926661b4c8378e37103a207c18d810109a646b48998a0f076648dc219425993d628dc50a835d215e0c6c2e489b90b5a41ba11cc51d228907be02a83dd03f6473434c82d1021a26044be897715fe25ca02ac3dd0d4e07ec8e6869905a214b41b680ff06a64b041eb84f101aa14e422b84710472078c19280b9209a38d476482e100aa09647de81ef203d08e61a986c50dda1c7c30082d101fe08e422589e7017233e476382e11351112e85785c9266641bc1b7925c84730db44f58a37215e0c3c2e489b9136616b411c902287af4b041a986a7051a04341b683d7064a41341758153130208dc80f819b0332060c8378e951f7a169c2d280010b3e4b8a1ebc3530d8a1bb438f860125824734086898107ae25bc3148e0e87bb07ec8e686c505a2043473a84e908ae11f423883dd0896035472c864da7424c4c5f591c901e5112e34c82d1021a25dc4c0897312f60edc18d83b50f5e1f5c41a8373246e3cdc37c43dd9cea115c36286990dda0d4c38f860107ae0d4c36286ed0e3e13a4246852d01aa39642cc83bf104603ca1ebc981061e19320fdc69905a2043401a83d703f60f744d8844b134e42a45068a4526721eb43d791330fea4514145851d17d926c63a591af12f1269e34c82d1148a4ce43d787f50da6169c517444b85a22c045698b030a3a468499c43dd85a21a641eb81fb0d4e1b14086852d006a112c277897913c60354854835d20b62914506831b1c6a14e44d883dd0b5241ba225c2d1021a112c4d3874b235d269e08682d108961a644d38c5518f231f46368aff8dca14742d3938f2329269e1ae90af0b92269c8378aef97d235642d68bee934f0c6c506444b8d8a1a645578b0115de2b4c1ae905b0a3a390458141fb8d4e1b14086852d006a1bb41a992c10e3e269c0f18325209a38d40fd84ef12f2035426991d30b3218bc2ee851283f738d40f1836d15fe13c406a82e100aa134c15c8fbd08960c0476481fb1fc52bfe1b68b0315de0bac11b85a7203e066c83749a786a64b04353810d006a0db498f8aff12f242a499d830f134e096c80f533b821a25e41b6836f21520c3c2fd825b139617b48124aff821a4c7c960835315fe413499d8aaf18da0b842d385c920dd4cee1a986c50dda1c7c960897926760b8418789a695ff043498f83530d8a1bb438f92c106de2bfc4f1933ba15e172492e8be98b52169c5f4525d9d96085c8114aff8c022abc57786290b4e497457f531fa58229121ebc10d0a5a00d41eb931f12f14ce6192823706e54cd623893350d594c8e289842188424c4a97fc4710a714af60c9812ca4bb1b4c23083b5103a207c8d691330862141427d86faa497026418952378a0a13ec8ca52358a3248be27092bc896b138c2938a5f140a295424586b7019a12d2908c74b254d051636281449c1f25dc230897a8c9b25dc4b685a70bda19326e8c23d25fd10fe29686c501aa495421f84d2999f205c41b49cf895a48421dbc5a709c61fd491784b122c100d6088803485b3119c9e240898c36) (ReplayFast.packedGroup 6 0x25f2916c0dd2345354622d9169248e1fea66bc1f903da3f22635c6ed0625300e82a84a7094a10a4275922c8bcb123c248850d0a1e1792354c97d136a017c51945938b9215dc14f86890b8a164c27586a8854f300c66b8d510e861cac6a54053854e053c02984d291932324634c90b12aa1cec4a84c6798d631a4649873b18cd31a63a0873918d131ae64f8c950e8e31aa91ac73924694fe639d8034a7ef2f0c5e28723178d4fd65918b210e462c7a9f9d3f30e5a1ce453a53f394d21c8c53353f18022002403a53ef999a011c8d280b4a7db1ca48b752af8ea24aba144c34b05114fae1168372a7d3011c3cb44178f9a105a92cc0f524b203c29ead3a12626160c27680f127aa39d2411c52d0d8a208a9f3c03513754f8e1ba82e683df287c0f78996a76725b4086898aa7534ea413f8279206d4ea679382731e353c6678c8974a2b70074007809a9b4b004c00c80b69807300c6d287330e9236a26d2cda10e6a36ba6a8ccd71aa21cb46a24cd78e5e1d143a38da49807456c6a34bff99ae336a5fecbfd0e861ce45ff4bfd97fa1cf46014bd197a21c9c5e7539f8e724e7a9d2c8f711c625444aa8b41114906ee04581baa73f1a6491a4cd78e721cdc66b53978e7a345a963c743179500062b583cd00024b1c1cd53958e721c8c39b8da4a24313842d3915f22421b429c9c839100648aa099c03302654e0e04581b2a6d313b49ca47b98d1209aa20bc395082d1df62b587f707361ee43be5361810a01d49b68022a6bf17840dc53578a5e39029a4d1651c494cfe27382db0da94cee2768b7ca6731d3c8bb533385be464a995d1a506ea448a991c01102994c7e7b18f8102c23d1a975ced904fa3e1a971c36d05a22b2214cc6bb05314b6e2f081b4a48f148c28b92469e7f3cfc834827f1f494b0624684910d554a76362871e8cfb1d3433e528f8dda1c5a946c00b00120c040e581b924ff155c137527b879a0e6a0e6c1cd276149b6134826b002615440a8526b89c24b6a2e6c51909c21acc39b900d107a2b5442186430b9949868b685daa343037c159511fa23e1d048d0525d8a321cf46565239a53a0b9a370c6e125d5488639f92e899ab135c66a4cc989c2332224dc4d90935178e2f1923887ab138c1ea43c389ca0f0a902c72324d922d61c788b4a3f3136490251ed819647b23e0c6c524d51ab622c87c0871300a41c4467d869a1ab430e824b25221bac33e85f522d51336266871ca38301f474f51bd8c3607ea8d0cd530e6a36ca8cdc35724a91f8628c84d70fc1463e17d82b6818b12a406290d6a2df1b7c37e516589261244136515d9aa61cf46a6515b9aaa1cc46a6511f9aaa1c9c6a950b594d61cf4538509fa13e2ca439e8b2ea13f1cc43938b269be7427c39e8df2a13f36b43988db2a0df146428a8d9a8d5b1d3494741fb8a56100c23981fb0d5935662708d589f7b01cc7de4fe385ae0b0c5604fbd89e6127c07b4f37a32e33aa794c33d20193b1e34893a126f93a5628c91969c83123c93f462f9c8228722ccc5990c5d39062358a269c6b146488c4e278c361d6a707c69b2775356628a939e99eb429c37e4cd38d321a6c6694cd58a2a1262656c6e50bda1bf202bc14300ad31f6168916498cb02644e343ed8b820fb25f7c52b23350e9e1d384a297db0cc419689da97d3028c52a4b0180fa17243784ad3883a144a406c7b910192a4e34b86d0949f18a4518c40308de49424fbd1a91a8526c636283490e39269e201847324f521ce34d82d890df1314069915c90bb16a48de48598d2249c2361c6c30e3120ce0a081a090530b5c16a8a928b0f161c253481589da493425183a700451fb622b8e7484b30c8412c47e98b4e447a3cdc6b323811db6091811f05711b8e26d869b22dd1b861948cac828b037c0a246db8b5208fc32846218c421c7a35ec0691a690f4e1da845907a51ac62bf857d228d03ae075876d236d163e23083b50146163a2e9ccd50aea174a326c4e70596182635b86bc8c070cf463245e98d8a0d4c30892548ba7153c2fc45cd8fea1b422d2c51d0fc1167e1a483868b1f0cc430485cc85f3169c17c45438a3a3ca2283c6730eb513e60238022896b136c946444b8d2e0b621ebc51f24410ede34b8d66874b297c51d839514910e7e4f7823714d90e6611889ee8717109492142618d2e451212cc325188503161d284a6814311f429c409f8bda1be202ac4151c4e1bda022c45923f100fe0a086c506ba0ada01ac0ff00aa4d7c04f8055006a03fc088803f008a136c271935b148628d41cf9312807f044401f805514d1027e4198055807e0db404f80a100aa03060868984813f015401a8a4880ab00fc1b68055013e028627891af010614e204fc36d013e47343c88045021a261a04fce7522ee020e23e875480ab00fc01a836d00aa13c43f68a4b145e138c0224055821a25e2022c2d106522e7201fc0ff007e4d7c01f82d1021a00d40228a4914be26148e684db0d3613c48d78a3b0a721d2c22b847114da29542d386d3096a209406a87c5236e016407940459cea45dc27484570e96292453691cd08e228ec52a84e30b4e33d201fc2d1022200d429380ff0d32015401f80a101064d849ad8a4310de21cc35b8321019a122c26d851d2556461c9958b09018a030440e881f0726179c2b787710f2a1fa4899909f05320a5c2c78045232a)) (q (ReplayFast.packedGroup 6 0x157413690070a5a39047868c6b03ba290613c8f6a94671a846b84a23932628460348a1e8b33421c2cc49fd85a20af4501408d811a02da4f3c9e7179e1a845de49e78d321a6c5df4319a7f228245a089f484b309644f38b6106322d424f3c317063e2d4a411c52d0e1a04a44fe85128c43406480e86392035172e006800f00720fcc2c48483229a1882069c0d3235e1d3c27891b281a746bc3a784f127fe034c2e583df00e20f948e691150d4e04b441185e31c2e0a146eb4823825a1a9c9b182e5098a033c411852d04d21f6c187920a90473c448fa827925d5178e296930884b30c6c12c45cb806201e42789259235e1d3c2f182e50d4e208c4a08e1681a74ffc8d7874b27ca13c44f38053142200c403c80d3020a172c7834a11a7fe0f9498986a708ea47348d7874b27ca14b46df8f071e1a167421f8f090c723c2c38690ad1861279e9ff936500e211d44dac047010a1e5c05a836127dd172e6df852d24b201e42e580ed009a040426987111e09250694f8e4c8bff4df46a986a11a7d178e9ff84f1262620b41f2842526e516664a086a112c510fe20d8dad0d4236521b1c6990d36323208cc52d01aa1b141a98ca7087e134c856859880a736dc8d7874b0e9e4ffc278852d00a617fc0948513083a27f476089b50bfe178c75983130b3a3afc6db852d037a077404a8ea90ae2046475d87110d06041407a80f309a60d8c170882307be01e2341c0d501a20d8a08cc3150c024a7438f86bf23aa49145be826b05ca067c3538eb91d7a3b0c1778683023117fe75286e918d607745be8ea90d4e0a14761459d884e17fa029c0530dd61bb4387870d21ee08a2029cdb700a614b40948513083a28448cc89e680a714b40488099039e02545088229044e1c3c388835d023e3904437859d01ea03cc0c4805290df033c4374a118a5a1c3467049e78a5a0c4c63581290a2610744f389fda15a10ec20549e786ae08ac92a91d5248a062417249b5861e1bb42968db70a264ffc278841d24623a9490586a7006e3b0c1428ea8933719d412b497d93ae4fe44c54919a16e4b6c8fb871691ab1cdc64a458b86921b1488e87db0e310e760128569079a125c1ce880d0b65046631c82010b16235408c47df860a2e820eac1d51f691c16180826e896346b489e909509621c123e9c51f123110d621a8a23061a0a5a3b9c2cb22c11aa63a892a68767429c8b44297852e284421a8a2314ba1dcc4cd86a90e42297c35386990e461cdc5308a5b06924f24887861b13ce293405c833107651aa652e877313360a5c50886a90fa6298466f884122663a5452f47d3886a288c52e86a9021e25f416f80fd0692447452f86a704ba146434c9197059220d419887f513ce42bc4da82d5051641a43a68a5a8d53297452c87d312fa0b5c27386a914c20cd45ce8a5e8d5329744be82d7086a288c3a78a5f0d4e1a6483480430a761aa48e047d394b210d451187d314c21d3c8d747d394b210d45118069235e29043a891cd14b628cc27187de8ee70a5c21a912914450a5e14b87731336034421a8a2322e2453c52c8a6123d61f4a3b9c9fd0ee6284214bca11052e266c4fe877394ba2d0452f429793fa25f406582c11422097c8978a61065e1aec14b8799108646fc3b98a5ca3d71c9c52f512f942227f44be843514460b043ba8a5f280a296284bc25f225e46fa3e9ca11086a288c8b880d1225229648a789fd14c246fc52f88410a3244cc8cb8a5c8db31b949cd46078dbe181a21aca5f006a296421a8a610a321b644f3832714ba1acc9a746d9806a4d6c21a803514b2297c3a0811312fa03441ad9343254a284221ac4351336297c01a8a59020e501c50891a7248d10e62588438886b10d452f403594be00d44cd8435a7f2297201aca5d212e27f435b82c723d6296c3a28035146645843e98434806b47ac84b8529239a14ec52f8a5d14b61d141b680350eaa28448b183590dda131429fc4d102124afc38f443594ba47ac52d8745212e27f435b82c70a52458440e913d2422298429f8a5f006a28448b183590dda12fc26284d102121c7c5f785130a7202743008a4d07f2115c21a453f94ba425c4fe91eb14b61d1416386b722c2207c89984e30b4e29042338a5f0e8a48842f58a110a7e1b62908c745064648fc52f51eb94ba425c4fe82c723c228cc2718a5f0e7647ac9088a6106462e72908d1e114661d2c9088ce9237214f45208a4d097e115c1da83fb235547ae52e8a5f0e76478451984e3212e27f435b87d70fea31f284bca5d020e44ac5308a110d664cb439788430fea425c4be84e718fa297a84bd12b142229740838a61265a21143ec836d23d500d695289fd14ba0b1c18b940914824884417883b0f2a1ed41b98237006a425c4f3540993fa297416383172812502c1b954098f5e1fd4a04540b846e279ca0492a514ba27f418b881d0f2a00d484bc99b06c246944be80cb212d50264fe8a5d0d6e0b1ca039161239a28ca952c9fd14ba501c18b836d14c248fc42280350fb2266c952897d23d703448d793ff020a1d5422b847d08f202748f08a41149a47ac51952a593fa0c5c52e923f10861e6406592a4a80f27f452c82bd280b2974a01c6b724d50b2637282c8a8031b9412f82c8a7ff13c429c53fd857a0dca9fdc35123491f7e3738a830fbe16a42d389fd146642a44da52478226) (ReplayFast.packedGroup 6 0x11ec06993f901fe00ac11691af0e961c842968189143228ec02982d10636169c08ac94107b902a62968053235e1c84298806901a600ac9ff874f0e9613c418c84750aaa1674353822d08ae1c84054899b061e172c30480d5019e1a0c08a85a904d2096416387a3031a1a643e447a38d324132304c0f3033203d22e5c0d12246066407945a9822a0b1c2d44491892209ba2d4c6b713ce4aac5dd8b590bd60c7c8cf40a98d4e103422b8081048642bc08a933d058e090c2fd862912224f3c0c68199248a02a48d884550a221c7c1ab83128153491431484410152084c107871f0b42026c37485ca8aab4ffc18c8475235e1c8429880690e9613c43908555014e2e8c5df8873179515564ad892310e6250a18cd1af27fe1d2c3a780d306321554146840d26c6120a2aad1af0e961d3c0698319081a4ffc24187a30aaa10349ff91af0e96120c390853100d200ac3a78b6f215216760ec825a8aab034c01a84f1235e1d2c3a7802b01a60c6420693ff09061c8429880690b3a1e8c22b87210a5a2dcc36290a921622cfc1ae8cf90c021c7c28785548b3b1a5c2f5851b09b613c48d7874b0056034c18c840d27fe120c390852d0d4e0b4458481db0d5e38ec2aac4d307be46c218cd3ff235e1c84298806908ae034406a831916d22dac5b98b6f07f6146c2f5859c863303449ff91af0e4214c40348457063215545df8bb10bd6147c1fd859d88321f3c41b938a8aab1adc16380d113460f1628d85eb096a1a5c911881e86331adc1638bb517762f2c1fd84db0a361a5c3b0823f17020c3c2aa411596d62d945b98b6f0d2e4f12069d3ff08ae46bc3a7874b0e4214b410180d3239a11d402981151a6635346a98d391a7e4b2c2f583fb091608fc4e3830f19e6498c4698b92822b14c427891af27fe1d2c3a7802b01a6473423a820308ae1c84353831900d204549b180d1171a2d8c1fd8a5909b62e5428f86b7058608fc3b089c7061e2dda08ac7210a5a035436290a901e642c49f283df0102134c47f81150b5238da18cc4f10d4e034c8d793ff0e961d3c01591cd08ea080c3908d351a6234b426d851d063232bc06a90a901e642c49f28be500e202041ae85a9136a3b2c5c543198d6e4eec1618761103e33ac8998608847f4eb48e888e681a713c48d7874f27fe115c3a587210a62034c241823f014e167418c84f1235e1c843a5874f27fe115c2ce8531121a169c101802b120e1a9c52c848b09b64f1469a8b8b0a3a149c84e8911078a01648fc88351e6e182604f9384878b3a6407880f323664e1c1e282bb018e182465749118b92066c0ce80f0921b348c0348b88920f14b4029459d840634cc6a68d531a4e17ac53e93451a7d034e8d7874f01a628a2203c0f301ea066420342038d224e842ff40d3a35e1d2c3a793ff005614b40698a270406167404c899a8b3b42bc203c09904b5080e7638a2b0e4216744fa40d389b6138c0298d24805746bc3a7874b0e4200ac1018907080e034c11f4907840646bc3a787210a6247344698903944628a247fcd3100d22e42469c0d10f47041c9b14407840600ac8d7874f0e961c8406984068b3b4eec40f9133013e3192069c0d3144d08ce31d86f881a728a42ce8c650466034c85789de8b3b3b1c04c89c7145628746128d8d013d101e10191af0e9e1d2c27893ff0906029c51491af04061d3c50f8531235e1d3c101872100d2264a053c52d234a034408280a70e221c3c88680ad26f2124c011803101e50c6676387210a5a34c40348b91234e46940688105020e33c49a2870f221a32d412f86a722ca388a11fc00d11fe2444481890d26e621cc4834203805646bc3a58721047e08dc10191a7234a041c1b08315073e276c4ee84ad13d9080e015823f080e46bc3a7874b0e4214c4101831912fa275218cc2370b3a234c18790af10461e8c4c883191431234e1cf93f91319208e50293f9131d1e8e18b84ad134601a404c8a488b3b08dc4d08a7113da0c3c8578a17268e280c37280fd04be0bdc3cf882f24420264523423f805646bc3a58721047e469c8d2810706c20c541cf8a01142a29ac256c6e50d320b4412f86b70b3a13fc8ca8761105e12b48fe459d8d6e0bdc8bf89cf0f45155661e8c3b27f22d22203c02b235e1d2c118823d080e46941b089ea880f00ac11e823fa35e1d2c0c44115822a2cca101c203131246bc39093e6840708fc0c4ca6b133e4fe4536411597ce01a45f240d3935a08ec513408186c24692015c52d00a625040154053a7fe13c4989908b27422b0c5be842525f2157c343886f26b100ae27886a7005646bc3a78a4d01a646bc3a7874b09e214b4078924d01ea01bc03980cf0aaa21bc011809118d500ae27891af0e9e1a9c5268e1701a61d2c9ff852d0b3a493453088232052062480f870f0252144c0158313234e0bf417d83571f924db405980530406270494c811d1ba500ae2968e17235e1c3c09493ff09e21d2c2ce90251e1a034c9268153037a073c0ee8fc91ed600ac2b881150eee1e040408053087a02dc1b080b48313385c53082e114820c54814902505c2385c29681290a261c7c268924526c601bc0c9819f0312481c241809b0b12408c7d98407087a073c8b5863919ae088c4694a419e1a1ba43768c6b04d60774520900694c314b404c841d18d6144a52ccd2d00d22e3a526d3150042))) (q (q (ReplayFast.packedGroup 6 0xd1c1a5834f062a2d145a9836316b2454462882c316852d662708841108644cc3fa8e952776313a5a9cb45194231348378c8b193e46fc5a8d12524ed2d1e55485dd068e0d2c1a783151896325c6498c8709b60b0c64a8abb8e462e72554c34706960d3c56b8b45168e2aa455e8abb157246fc5a6c519108244cc8cb4b4786960d3c4f8834b13de0d1c1a58315168e276a56bc34706960d3c6258c9719262ad464a80cb0e462b5a5a3c7270f392d165a2872d0e72328a5a2cca10e4e327a5a1cca12806328a59bd0591e452cce197879d8d761e748df4b09908a1f640224aff8b4e1e6a561c3b508c2181472592729547055c8074aa1987601a46144a618a261074905479d8f3a2962326c48b0c992966065825f228529362788751237124464e491cd1222293452c853100ce478461d8c2900d245c45a44a59a39a019c015932f13aa272c4ec89d70fa62732526c9c9122229068f083e0929703449a1491192222722498c0b123b924464b689311222252a10ac217042a04224a5c4ef0a72115c99791cd138e019c4eb89cb25a6273428f894b13b21b7c30284b1105e4fb24a5c9c72766275c28f92d300ce041c4ea89c305b6139c35b8699161124c68f089d2922327244888775239a019c89489311856302c54f8c2d01960c3456b8c14926324448f0932f13ae44a43ba80670a3e24c45008c3b12962a8c165830d09ce1d8460d49318a3e44a43ba80670bd624c46208c11185e1b7c35d88549263147c894877500ce24c45538c1309ce0c3435b82cb0ec2307a498c51f2252019c35987d31542293418684e70ec2305a3e9c6b30dbe1f4a488c4ef239a019c4888b4d168647848dc851f265e2d2c5a4933d0e9e2d145a78dcb24321b7c5a388410d2e24c2488d1cd139614c4033858780d22752033c9d51222019c4e389d50e76275a033c58714b2019a2c3ca410b0e1c8429b89c880cf161c3ba898b0b0e1c848d789cd0a4e0ed44ea84e31482161c39091770d52275c4b6843513960324245851b0d2e019c8d486cb23cd29665208ce90b0d293660682cb154129064ea89d30e6e275a01dc03b0951019e26c839508b20ed403349cf84124e0a07dc0fb061526d612f90348d8f154436389b384de0aca4cdcc071315161e2c389d692fb1afc135431980520c6230ac349279218543e048098d42030c90f82c11011256e1a482b682db3ee40b68fae8d5b0e54356494386961e9a499c34f16f1248e23b92508b8f15442e3491193b21c8c4eb458792222742190d0b90b0d033635d80cd06421b9c12f918292231ce44ea490d85f609aa483c2ff220523fe9e486c5042203623bfc21125c904f62c685b10efe04f2473c03921fa482a46ec4ed228d1ea633a875a8efb012c941814f00f203548c0456f82ce16341e680290ade1df43fb85ef0f51234e01690fa8f7b012407680748ecf1ef43b38064902315e41d6c039075a431487245b38b66204403248c795a217f244cc68d04dd0eae9b983aa90e700c403b483d8e8a01a23e7c7f109a51f2616f86c5056d1e8e30791fa8873141421c44fb8e5a138422f84fb257646b43ec87fb108a14d427e870689f71384359850509f620f22eec4ed2655172e082852f002e0074364835b016d16a634b86b323b51676023803126c115ae1aa91168aab3f3c30787fb235a44f490693208a7f458c1ac86ed0a7d133644c84cc8937138c34b92b088f7177420541f7808a10cc0fb831506e510668bb86a720d10f868d7802b0ea9014e9d0852900a503e626983e101f1101e091811f055d0c6e395872d17e90c662b5927a85930d84058871f0a221154267810a852f147434b9184851729cc3938a6484b328943938a2c8313457439c87431a9d02a634d82d7118d00ae01591af0e9e4ffc278828b014e02a44d040d387f61062054c0d304b20464053802b235e1d3c3a584f10a5a02a40c4805327421c8450b8297063603f428e940114060354203418981fe08b48d787210312285c52382c9063617ac4dd82cd233d0b2607f87210312285c5239221063603f42f5851f10720b248cf87e5057627f413a9193086a42a424d8a388153034c12c8119014e00ac8d7874f0e9613c49ff89b301520c64187899a86331bb42968357061e42bc2fd92310d4e27545018a470be20c8483940a9805646bc3a7874b27fe13c40544259814e29c208cc69127422502029c0530d4d029e27891af27fe1d2c3a7802b014e02a620384c514c1029e08a80a9005646bc3a7874b0e4213c49ff852d04b2029c4d98053234e2ebc34c8bab0d4e2e9c26d851d02322d9c35b8b090bda0c3c5a1411981aa0b8401f8e2d0231029e12c852d00a6029a12cc2d101a5029e12c80a7022a02a401591af0e9e4ffc2788b7b051702042e590b0814f045405480d3235e1d2c39093ff09e20a2c2418319234a041c0538315095a237218cc69917562e9c57f8b9885171a6408a80a9235e1d2c390831917562e9c26d851d24ee1d8441a86b70fea2d9c14590a9166d0c668d7874f11a5096608a80a901a600ac11691af0e961c8427893ff175e24cc8d280d1020e0b440538315198e120c1b986b726b21ebc5f08d72822b02a406993f91492034c015822d235e1d3c3a5852d04b202644d98257215e4fe416893ff08f603fc8d78721031228ec41180530b4e0c8408a4259a7fe) (ReplayFast.packedGroup 6 0x9c62478270818f00d4176848f018e14a442882718eea3022063c86d018e229445384630e86138445685190a6a0a643fe40c7806a44a403f80c721160dec021855d0a961a8c176802104e2003c18890d7032d0dee01a837b229e13441a79129078a1c74739821505d20e1a1e2c54b0aa6171401a837b263a453c063836d071a003c00b872100ea127c24387990d9a0f14841831111890f16577933711690d8e04c85f886370c6c1b1437b8a5e2aa2063c035003a005c25f810506f6468a03fc3df006b219c063888300fe172c41e887b0e8a21d42778893239a14e442f886b08ae1adc1639327110e0f1401a48938fa6214241ec87b107a24a443a468388c621ea23fc01d002e14bc06891a5020a11fc3644239847209822e5c8670b961936089884c8b97031c433801d002e13cc52c80d1234a04142e5847f86c202da1f7c69713810fb61c6800f071e005c27783ed08fe0fba11cc2b10969031e341852905da123c604807f10ce031c490891f0e8a00ac449892109ce4c9c492891b021a1a5c11c88a3106a041c3fa8d6711b5031e03f886710da0ed40158523003a005c55787d326ae4c9c55580b706c2468c25f80c723722134390888310f610d442f85a70c992aae0828109097e1c3c8dc407f90ce1a0c555807f155f00ac426810d10a101fe3a5801d002e46e425e84bf00fe1efa555c52915530bb4549c48f1811228608988a08d0721d4549801d002e02dc43382ed02262964084884d0d060412549c86710ea2a4c0898a5901022132549c2ed0ab21574379935714b3044442843ef80ea0fba2c7c0fd0b1d270637d913323890fb61c6838f09de11fc1f645b789ae16da0cbc1971e2209dc13d92ea87bf034400e801707bd26a67b78ffd037e3f3237ac51f09160e5426c87eb0f961f7420a86f50931234e350913690ab15642ae880f8de64d5a3e9c0dd003a005c1ad87bf816e04123cec6e70c0a1c223ccc38d072210aa3b9c6ed0b9b14a4720454389ba150a23ac2db0d6612d2200c4f101a2172a0cbcf11263609d413c8f868267065c09943dfa34a04141bdc34b016d0d1e1a3911f1b510d8e600874317f50d1e9708d570e72352a0d3c569079a234a09bc1a7026e14641b18341068e0d2c1a7831506f6280462e8c9d0e4e1e7491f8ab710821774899927719110dee1a3834b06f6276a1bec519272649da1bdc341069627741a7834b034e04dc39e837d12de17741bd834716a50df61a0834b13ba0d2c1a783150f3a27c209bc1a7026e0d8c1a0834706960d3c18a8c4b18b6325c648872506fa147464385dd0f3a2ad21bec315034e0d3c1a58137192e0d8c6488725068e312c35d91f3108244cc1a08c5b195a270404c92e918f50dee09b834f06c6069c9ca8341068e0d2c18a837b1896316c64b8ad7247e17744208c871b2244cc11c437b86820d2c4ee81a706f60d3c1a586e513e20c5434c85cc86f704dc1a78363034e4e541a0834706960c546488a0118ba32745a6923e853344cc74a41a7869627ba09bc34b13de1dcc42a880f0f7e0d1c1a5834f062a1f4c8bb872106f60df452c8299026e2af46288c8109ce1adc16591fe826f45dc3908e7508ea069c09b8c451b96311a14cce7509de14bc068923b07be0f949ed90f0834f2abc6e58ab0826f403442187990fea032c27382cb2126100442e82990d22168c09b932907ca069c4d44a598e420d8c1a3834b069e0c545008c9d0bba1e7455b47d3901e0d8c1a3834b069e0c543e98a01193a322439184db0b520b2c52c47d38f7e1b943b98855101e0d1c1a5834f0e6e1f4c6288c8f19021adc26d851d0d2e17ac37b8839106a1f943fa8499096a2174368909307260aec5ed85a31f7a2af23e9c80f0e6e1efc372877310aa0d2c18a900d108244cc3e989e18a3a32f23e9c73718f21f4c9978c828ee7215440787730f7e0d8c1a5834f062a31c463b8c6d0e564544420913325d231d242ac773069647344f0480f8ee60d2c40791cd18e5203e3df836306960d3c650880f193e322c64c87251551203e1a58c9f06960d8c28e8c99069e0d2c6508c7f0e4a1efc3738773068e0d2c2f58c73189a4cbc35d88551909112e39b844a8ee70d2c1a789f106c60d2c3b9880f19321c8c64d480f8ee60d2c392872b193d1dce3b98363068e0d2c18a880f1402313c626900d0d6645b43cd4a59a2e22ada407c34b13de1efc8df87bf0ee614745a8479b89b2169c54947738f361efc1b1834706960d3c6448c49191e203c3b991711565203e3928c8c8ee71aec8df88430fea1dcc645479b86960d3c4f891770e421efc1b1834706960c54373880f189e327c64d84e30b4e0b0c3cd480f8f7e45dc3908363068e0d2c18a8aa9201a1acc407884314021e642ee8a59156d2aa61a3834b189a1aec8df88430f322aa42ee8ab895530d2c1a38c4d062a2962407d1770e42403427186b30b4e210c3fa86d10d224f823dfc36306820d1c1a5834f062a310c6318c5d0d761efc3908c6118be47cc42187f5101e314c1619160901f473462a85eb0a3e2b5434b8c591cea372c23a8c568f7f0d041a3834b18860d3c631836318ba0c548bb8c59237213542788aab18be1cac16585a918c10d8e1b18751254e0d2c8dc92af097e04141888433810a203c3cb43d3876a0e541fd83d30f7e10ca1b1c341069627745548b470bba)) (q (ReplayFast.packedGroup 6 0x22446ea80e71b7a00940a9817d031a06446f78dfb1c0201042c680f71bfa0f3403287630f0604fc146828f026a37e207bc89110263752073ce07112237540738dfb031a03dc8658e0081ef36f44488dd501ce37ec0c690bd1bfa125c2b684c5096e03cc26084b70ada168c1f98db51bfa0f3424680e315e5039e2b68db51b7a00944488dd5091a131425b82bb01ce03dc098815302fa06446f78e01008216342b486cf073a37f486683c10b6504c62b68db501ce22446ea811d0a1e143424684c1098642f46fe8497152a058c0bd8def1c0215ec09881870b2e084410685e51c0a115458d8b150c0a2c2a2b6c8911baa3ed444881d71ba9056e2b6815b0b1a16c22f2c66b0cc21792448c8cf11a50e2e246838a868f0d1c448911f1a8d234e703848d0d4d233e1428dbc91971a8434c8c3287170f041e683cf1bfa0e2c6ff44f98aee4b02247c031091e124c04284f8918b12dc9e348b58afa4b02456c48d0a2522967e0908902ce3a7a059c017003a02ca1a3c34711221cb43918d4891470bec0cb489589b245e22d2c6df0b49224e51784691469111e29584c1088e144a448c3470e6a1cbc3948da6911f29c43948a7282cb06140b2421f8552087c936488d97d227ba436c51909c244fc3e948698d2e46a20edc66b03b512b639d84ac8cfb1dfc33e40018052000242fc74322412156395920e909b1d3449940cd857a033202bc06b00ad1f2606a87c8907b1b1448c48298e723a522dbc2c32805145e28b85b68faf0a6c48647d38e4648220a2c35d0289112628684488f7f075c985408f811e40e23bfd30f0069051e203814681d71394075406d800e01b23b9c73723f11b6e39f8dd08d9b139c91946c98e7631f235cc7450db51a0e3918ad48c7f1cec8ca46338e6e4e2a315c51b2401181e26d8e0e8b9b1c9c71a45cb8a3a49da2d5c2d1105116a639d923687530ca41d442338c7e08ca032c0e700c90596025877e82bf09e413e8fa482bb05740af863302ee05d4737415f82ba39b47d781791f7105760ae816502be0584746416582ba39fc0b3900e82bb05740b281631d0505b60b685a9263e05740b28f6682db16ac0b6816902e23ec22d5cf471e8605dc7a445a982aa056c551458b88b62942045c08b021104be09790bf0a8e00240dc457181c63c922aac699146513267d18f3d04f2411224dc57125ad1006188849b011610049af90bb096901c6279807101e512d629791a3098a144a24dc10908030c441a5876487db4bbc4df43b781ba2c721bdcb95171e1a5c5c942c98e7e0c9c30342718c520b22053c0a70e721cb44b340a792aa1c8c4ab407f80fe255201ac3b710ce00d444193f9110d00d644180a7006a0fb4447837b11ee21449ab86dd04e223b416d8401020e23ec99388d70e7623cc35b851d08ff1a5c8e584b488030fb442a885084e3214401a837b07da23dc297827087db0c341f6837b10a2255444180a7112a139c4858c6905b6100447186b708fe24e406192a888ff25541c684a726ae1a443768d6724c2255a200d12b10a10fb6428912b080212fc1f691b90b9a1bb4186875487db11fc4368883014e100425f852301420e342ae854b002e46e41f6908b0e421d4448086a31212224448a88d9260621cc34b91ed1d2d11fe05390e91106029c3b98401097e11fc24d836d0aaa1d5426445558142003c00e830f013513262ae854b22ee1a8c843906889371cec397896688ff0b6c163888c8803214400e801726861efa053c8510a5e0344053840108fe13c42d5447f88022144053915901a20dec29788831216255c397912b234a238c3648315058e135427689390b522552200c851234e029e428837b110600d447b80a708010f7e3eb884315850dee1bd83b7861a00d4431437b90a200d424d88ed06f600d4428849b11da0f7c44184e110da0e340689313234a04144798315013a145423f88ef1f9e13ec3ff88fd0fea041c47d83b711ad11fe42884f30fa611fa24dc3df110621b424d84c90b16245c35989150a32422c25f84eb120215549a188ce8b5744ac364458b89920e34989864c8993126c29887570b16219c443855d0a961a8c21a851907be220c34b84c9022644ac2d588d3119516ae4a5884c8b17126c44544c990da15642a981e30c1e18d4847449f8c1e0c9c385449b8dda4d5a236c46d22950f7e44180350e421d1c1ef88ed2622121e90b846d89a2458a1efc8830e7200d447d88830e5a1ce44b3872109910f1628e88d2845702d4115437b8226223a176c5ab236d031e376852d1c8100d601a888280ff1a5c49c4035806a21b406382ed00fe0fb499387510d5214f422b843510d2221c24d886a869f0d3482d42ed85da01fe03f80c718410bb603f862b00690a664a4869712cd045649d869712b9031e14c838d262601fc01a886d022a18ac063888a822b0e3498982ed022a0d3c07f82ed274a1a0c43d8435110e4c141be434f8aba008416f834904de447214cc07f006a008414c837b11161d341a7437b90be2d04443434f85be162a14cc035149a0e34989807f10da031e35986e701fa0e341c88875086a138428a872d09161ae46a88cdf08ae21ac4208887085644cc34b846c80ff2144063803505da123c00e80170a5e01fc14c824b016e04241a78c08853314bc176848f181244a48a7834f0e9a12fc1c3908b2471) (ReplayFast.packedGroup 6 0x136c34b849c88c3118432947c38f8625ca59ac2c7166a359a3e1c6b7058e08e2250ce7508ae13a48a3839309424bfc4bb897b09c6169c1da87c307bd10c623083b50fe643042184b99863a4d4211cc51d0471231e37388c692b70b446124385870a141a436c73910d92526362895a84c314741304611871e1842285c6ed129111262858448842f085c8c644178a36105a3bec0310ef923fe85b88fe81f313cc07c423f8a3e08fa11cc73b04711f7e18787de90df132c4374b098a564432463c32f212d1e6e39b879a84c31cec13044758e4611d240cc57d118d18563a686148153030c05444ad862e12b21fac98527f225a21dcc3b907e91db6344933a8c4704345e9421184222062309c8132661127e3078b09093d18462a5855d0c2515b636280dd06be1db43084455871e0e4422a45638ada188a1edd177086901e61ed807881f70fdc07d85628c9f17ac32743d389b211641e94b8d859e2a325c1c31d06522e0a5c0c32306522db2309c61307224a2401a4b7993b208c44f84439864e183c24f843925851cce1938733046e308c5bbc2bd21d51276967849c8ef71e543cf877a96df1a846d34b6b8bde17b46be4b6993da08d44dd4aef8d8a1bb41a9863084e30d8408580d7006a2bba085c36104e202c408541d183a24efa5b3c35921452d9690b835902171344085494986b20c2a1cbc2351319033e00980cf24c900161cb80048ef70a4c0f282f285db1184176464f88d2193a056d269015a008a361c6e50ef512a625486c2873b1464372839c928f25244a380228c2316f49c0861125392d860e1902688ab115401a4503866a03f437390968a03140c28091668d8f44ac3634b5b8c72403a3e5d09b27c11e8e19e80a30f4512c68b385012451015630286df0a3e17ac1fd84b10f9620bc02a46f7866a1e72176c4e500be0bb2047c305011e144a260d15727c105b627886f6811b01442608513088e02320aec55b0a9a43ba019c16d02ba00cc8734b59868e0fca5abcf1d1ef609e48164b539e06405413e8ffc96a340ac7d2816b1d3d16362c690371ef20a048234b4d850a401a47dcee702be3de2358cdb91bb609f46f346259bba36ec13e8de88b8f15242e3417582ea3d4a2c6c6b11f1209ec834417591da09d447d406380821634031416982d23e247b681751cd105a63128e9302d23a1a312c16f0c4911361c78391089a00d25a3c19521952d0e68a8b6d16fe0cbc5e34b37810e06e244ac51b1129184e30f80350c252bce5798c0f16b60ccc5e348fb91c623ec526ca4d1da92c760df901496273f2c0e28ff696173d7c5518f6c952b04947e948ed952a23b2579cc0f16fd2bbe052810891db23b47b14ad7806e065a56ac12504763d8a561c0d50282255e8ea82b6878f0f1c4ab4ab38066060485f4ab195623bcc7ee827d1f992ac65588efd04ea3f52558c28304ee3bc2557c283203d2aae0da81b30a8e436a554c91f251a435a551c1bf03823e8a4abc9571ec92a567ed8f5503823e0a526c8e303823b8a51ad3cb166d0fce9d483f31dcd28ce0e28f3c93674d7c2894957a036070c7e3494b84ee376a47dc1ab037e23ea499c2851e0606fc77949299e7e2486490828105063b9a490cf27050a3e2248fc5470a9247940dc491b835a0ccc77a4919a09a3c741428f7a921b243480543c7878e3e2c0df8fe0878f07041e34917a016412c0e28f7a841b245c1068f12922f09cc13a8eda921b407c13b8ffe921700cc85f48fd84d609a42ab8019037123ee476827f1dde23de0e18f0891db4c5c7e248e39df63bbc0e28ed291b30fec31548d7809239623e4c3490f91234e37486850e3d233e29d848286370c6c4dd414d8296053436291a091230b0c8b940df81be4322363c0d701ba042c1db86c721b91fde3fb8bd717b20cbc5ed47f78fee0ccc1958bde8fef2f7419c8be28e2b1c545fe8bf68e2b2ff45fc873717e91446288871508a91ede3db816f02ea3d9a3dbd00f02d63e023c1c7550a791dee36c85ed0f3e20bc37f44fd89fa2c4a3b1c2e322fa03c237bc0d101e504de09b91a48dd71bb418546cf8a3a1b7c39482db08ff1acc23f46b184e609dc7d2466b8eb6428a330cf190cc2044c086899c8cc328940878992864b0c94193832916ad0c9663b8325174918c638f86650e31189e6bc87291aed1796296852b0c6116ce02087f7079e00943bd45b18a2249e429c43b38e7a0eca2b6c6e90dd6189c3db40df8dd21bb436280d91362166c0a6801301be26ca2b4c32b16b5143639b92b88987047c090822489531ba437586110f6d124639c8ab487e73e2413a8f78876711a41d992e882cb0d240b289b0873b33d429a438b85ba49ba147d0790702413201fc2dd007d0a3685386f6843b0b5c061869b1e49086e3588679042315e42bb9146841b09fc7b8416585be1f241c3816501e1069e0058078832313a45be417f8926124209fd0eb247d04d610d938282630f9490340f7843a072c17e91f681cf0604979406591223754032803303ba12a4703812d032636f41418dfa80cb22446ea80e71bf601940ca812c80cb38040328df71b6a05e44488dd501ce37ec01b81dd071604b40ef90d70952204c0bf8e031b7a15947038dfd1bde19140d3858d101a16c2073c8911baa36f401b81dd09520a0c7034065912237540eb88911baa039c85c856d1b6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc44093ff08fa292c03489a491031ebc3a5888127f22692440c623165d1ebe8f087210a621ebc9ff847d10fb21f49fc899711022e5e34c851f226d220641182d1106203549a5843490fb1acc43e8ba3175e0b448ce9367177d21f60348a488f5f1c8434ec0c127f21b7c35991e10d3a39d423e8997093a0c3c5cc89908d3b0b443c886990daa207c89989e10869136640f9133223512769fc82d107ea262c4cb869909ce147c587435189b61a5c28e849c858b1d2c3a887210cea0b141a893ff1aa639d469f8d550dbe150c5744351858a19d43a587510e4213649ff8e7518e20c542d891e106a209343498d431aae147418980a922564dfa349c3150a7118363598c75201914e65158539086916c65768aeb15ca14e636f900d224a278226cc67527fe0b1462a86730cca1d4439085290a62136405c938d226a4cd43058e750a7216c41a884b7049a482a280cb9700d234da1a8c50106a1182e60d8a8089b319d4162874b0ea21c8412484d886a30bac2d585ff0d4e3a42162cc550cca19d4339874b0ea21c843d78a7318ca18dc0ec8c71042631ec538853909aa39d4129815318fa0b1410989ed110221f44ea8435140614741a88a17139e039407481ad093a39e473b86930d3a18343054c7d842602745388315045a0dcc3d691330f5644f48d686df13da275421c8b8514a64cd45234c7ba7fe260a63cc35125c531969ff8c6c8f5f19d43a5872118ca4ffc8f08e750f2231c411687af14ea31de18a8987086a0b6c34b8373166a1eb4503913306a2098450d47afa7fe478473a879118e20c541168435052e261416d83730f5e1fd44a0927098cb19d43a58c6498e3468c25f853898cb4ffc73a8c64818303044d14c558cea1d2c3a8872118aa09246388a2918f24ffc5158a2d18ee25d263cd1f10a7131de35989df13263ca463ac84318e71fd43664c718cea4ffc3a58c7098ab19d43a58c5527fe31c673a8539097e04146328c6d930631a608689a098cb0fd421a8c63821a315e4d286cf1345315633a87210ea21d2c26cd1e11cea136260bcc1712d1311e83d8f9103863f9a5eed3f9133120c628e869709b620c226cc9ad145228ac5168435143a1acc36f84d90a3a2f725fac469143d2ec62a28bb0843712f410d458b8b16298a5d8c54f0bf9230e05e8268917322e45fa41cd917e230c39388b6801300240e64b1f80224a2a44ec08722e9056e5d8815a836f227458f40618b364c8c0db4027804e018424d48d591aa311a622cc571889037e1a480de8687177c1a1880518a9315e62b8df31b521c946d34c578e561d0c39b8daa98ab0d0c62b4bb197621d0c39b8a66976342d453248d591aa324c39e8c9e91ab1d0c46a41899762062462a8d470e7e369a62ac74518a900be1e6802e98c314bc3304c5f809e1e5a127c251049e437a62ed0a325b61c6a62cd24505cd315e9af871a834b0b9c0d24c539afa35b46cd83d31b0d223e6298749911e1cec3978a74836b06f40da41898e920622467c8cf0a79315639b8d488f9f14bc3e7483d8fe20412406c68d04d5096612c8a2a8ae720342b947f9907a1fe2629ca2d18a628aa626d3f3257131262438660976331245d88da10e8236b2313c6271899314e3918a2897631d1c5d84c518e5a2f4a39aca2714d61cec53646278c4e1d0439a8d7e989b34d469b87271a5d0a2e9f9828b14e11da63b48b2a988f311c64d4c4983123512623cc910e7232625a2cb45192e4bd464a4c459bea4e5496e8db08ed31da458f4c43a4b61c5a406c80d14e21d1c533480d8e761d045324573945628a439c8a2482b7298c5368739216900be2b9802f073620340ad45df8416177c0e49284987b39ac89c4c3b8226289a61bc1bd21d91e263c482408b17162c5224c2f837a204a616c1bd276128be5178469274530ae0de85fa945f29142358a2e971b0b445c646039712180c6954c29856218fa609cc131339119e2338a62984f06f404d489391264cb2612c0311999224e42487b505a20dca288c61b0a221c5a12dc1bd04b5119e52184671125028e4c989df01462882611c9e3014628fa609cc1314c928465088a2898372b8c0348ae8982f260c034897889bb26544d085a7133d0fa606184dd07d1304e0348a42981f1a5c9c74c0d821a302e1fa898298130c744c84b7b8a3e45ba567c335159d29365258a4d16f60c745c54c01948e0e5451c4a4d86520cd467548f791ee368c97e8d7691ef300461b85eb184d17462a485d08bc3178437943ef8d661b7c1f748e3949a238c0df88f6980f1b7c26c8c1d18361acc2d383ee88ff1b7c676847f19e530062f685f11ae92ff636f854297f707947764bf7921603c25f4d125247d00ee2768813007623725f3ca5507aa28ea5f2cbe5164e17c45814be58bda17bc5834be3a39e21a25f0c6a125422caa5efcbdf0bda17bc69a4bdf9a9e17c46984a7d8be229f23b6c4ed0eda1292280c9ad00be2872258c0e105ae2b2222ec6df0dca347a1efc4e50d760f7a02ac45d00a90f7e30283b509610f56359860507aa0ed428043d58d6614942d383df076a0f52360c4e322c2169c13b86d0856713b406a933b094a1b0434482b297bb1a5c2d689c097b7115c33d4bd9999e1bf25ebd00904f23db25d3cba713fd2ec63a2873b1b452e9e50984ad14cd08d64f48235136d2e760a0939c8ca7) (ReplayFast.packedGroup 6 0x16a635385a90b8625041478a7514320cd44d145c3886a20c45df89868b5329c43538941051e260c5df8a17066a26822cbd13313c1138e899823287c70cd42718afe817706a40d083e30b2e02ea24ec335142d11868dd8b62886f15c47484409942e4fe44c843df8dbe10242308841108a44cc3ec8cad122227341da860507be10dc91289c288c30c7436f82c922761e744fd835b13c9102636f8a0f138a18142f68bd90db50ca61948c088487090c1b680450eaa0c5c189809906da0114121875507c2041c18b831305ce10243538461265e09c601a8107012202540ee8197024609a41388da51079118620486a706da0114121875507c2041c971831706260b9c3c1810703c2076404a81dd032e048c8b28269118609ac13881050a9215443748da50b862c24323440986da01141218755062e0c4c20483d9874639d42749327091a4f845be93310122455c35f83d90f9d10c65068a47095a27e218bc6ed10d214fa121c36d008a0f8412142ed950a2e3454690b32721090e605849d239a0c5c1b680450eaa1e0c39082cf08060c4c63493f90d32264426e89950dca12b436985431046207440f8825086a46b489987c509d239d42d492ff08ae26643d882ed131a26241ae82430861100e16791cd06da1c841878403021a262c4d084dd132a266411e85ed0d321b4c3ae8460893b0c5c1b680450eaa1e0c3908531182e034e167849d18d24fe434c8991132e1b949a9851f0bd6150c41c8835086a1f443fa8e750da6115c26e932f01a6266224ec2cf0a620c3c3768587047a17b46068c69132e1a6424e8633233e1abc41c8837062a1c7c3f288170c02487c9ba87ed0869161e4e5858713151e0e1b6804507c222043c1831706da01143aa93d9020e280454eca15095a29aa306c60d164926d65508b488f070db40de8313153a01144408783136a29ba3c1c53f14dd100e201847125fe4cd43c1870d11892a761b6804515392ab61b68a9d8e061d5250dcd070a062eea440c0451093212450d8a8a909304344c04317862e0db402283e08fe702743f94317862e29c21cfca751432220442487b5059e0e7a440cfa7237e22021cfc31d06e60e7c1ad8b331409288e89582e6943704344cf460d951601a4581431786da01143aa860d0e420c5a29fc6ed06b211b425a844902110c5e06082d1130a1f542048529091a14fc08383a3110a281450c82710d6e032c84c8317073e1e548a947d5820e292450293c10869183630687d5018226d6376886986b231c420e84b48fab0db492546bd8d4e28144a089b514311ab635392a1153a40d2306c36d0b6301143aa44b18dce2bfa208c98112e625a42088976858b1f94434416d88fa39d2022c0450ea228a4022874b0ea228b402287510e420b149ff847d02da29049b3853108fe10d4920883088ff1af45ca42c5808a1d4439082c523c216c44ba86ad061e28ac204860d0bfe0c5491684b105964a6c23f8ceb0a3633b229cc4e7143e14e450446ad8e421d4402282c50b6225d44e386ad0d66287c2f88b7b18e620d2356c0450ea228aa349c51b0d5916c623e8c711cea1a4a29cc51f27790b1602287510e4214c451180450ea2264c162847d008a1d443908e7513be0cf429c44e5955a0cf42d842c5808a1d444c9847d008a0b143a587510e42028473a84e514551ebe19a8a0889cb13540fb833b09ca10d416b88308c1f2b3c2d844e595ca2b04418851d057616ac5ce83ee896312c44188cb083ef18342d840458e9607dc53987af03ee1c848f0804527fe11f423c816d09e2139418789a1142e140c50180d501e513969ff8457082f1b7c20aca3914a6291c4ea83fb0a3e2e142f888390fa210541c98395262610d2022ca1b23c21ebc0fb8983159a115c23e8479148e28e45298045081210d2022c3fb076a13942458417157a1f54501804506b6183c4f64ae18a863582566ce750f5e1b7c390854308692af629286bb2426176a50dc1f718d91ebe0fb8a708d931b7c3598c290d9107de3d7816d03ed1d8621a84db0ec1136651d8435233a292224fc49f086a286c91692c90471127e21a8c7714362de411c835b259107de26c849f0f5e4784162874b0ea21c841688b1b08ae11f423c866d149607dc187912b05ce102434c86a720ca17c44ec423f87f608fa0fbca4b05a207dc27387618a3e28f450d8a57232e1d841da83fb105e4b248d680dd235507de28f82d115c22bf458884ad232e0ed41fd8acd105e20ec1ad922d235a1ed40fb8abc96370b448f08e7518e21a643538b1b061e44ac1aa82e716f2405258dc31318aa292c58d8bbf886a2e6650d8b978dca150a58dcae115fa2c6c5f185ca89b3127c3d78721177e11f43598b9922564b8c5cb84e71836147c34c84d90d99306e4fc832315752e5e4bc8b9712e12e665cc84e705b6306c18e8aba98371acc50686990d9a147c9664b9992e62e644bc4bbf9cea31c418a84c1852e10d224fc74b14ea1ebc16286b323c21d443908bbf08fa11e4336803509820c3c4c28a3b1432292452a8b33093e2206502835b13dd1306168831313ae44ac17388810c26130447682fd0f4d22061688880977f478473a8bbf061e306a62ac30f2495306e359898514322504996916d267d2efe73a82d1062644ac440c6b30a4a261451d8941140a10d406580c307851ebe3a587210a62)) (q (ReplayFast.packedGroup 6 0x469418687211a2e2f242818221a2f6280210ec74f043a29d411983110ea20e041c18045042208cc110821d06220c343a8874f07020de439085310d321a9c4ec85ed05b24f5c8328e9d177e44a460b42d9977e47343538699056e191a119c05327fe115c1bc91a504420874188830d0ea21d3c1c1804500b21c8434c86a7046617b437c82d900e6473448593d7113a4a6216cc435106a1dcc67f8ba50dc645ec66142339222307c61a87730dca20d44f04221843a1d3c539421d86220c343a8874f07020e0c1bc80450e4214c411089d7046629c410e93d704221a9c16c9129234631c422588c307d60be49d786ad0d36334c5998d0a85f30b5c36642d9862e297c16b86db0939087629491cd043a113c52f421da39a112c24a82d90d4e087216cc4db092a473415b82f8846708841c08721074e08cc16c93d508690b669ff845709e2473402992ff1ac60f546c14233874e4ffc22b8379234a088418687510e9e0e041c180450e4214c424a86a704664f5c34d82d900e60fac9d782d517e201a459f42d98d36136c16c80690782341216ccbaf05b22e8a1e0c0691506169c6ad423389e2473497f8232874f29c4110c311061a1d443a7838107060de4022872104420e9c1e0821108690f0624a88310d4e0fbc2fd82d7056d0e9e390837907060e043a8822106220c34022841127ae0e9c1088b171a120f04599912919a1084629484e91cea184c10883e509450f066848c33177a17b419a83c088231d4429491cd074e1044227c4e90c260842208c411162d112e8d1804910e50e9e3908bfd13050886188830d04420e9c9eb93d50d4e10d41f7c6df09b6147434b89e107de20bc2d3913d12221f4c2f6863d20490e9e8d284f1239a4bfc02982f7086908868d28311061a0e9c9eb93d508960884619444ba34a0c342f683c113420cec19a917b19550f06353894120e50e9e8d283a700a610d21d3c4f125fe14741108a17195a20bc89e89a1237e1bdc4d78cca8443147424a917b04410846416848d00fa01dc65f804904210be656f8afb0d5e12c217bc51d0dbe136c4f083ef105e169c89e88551736337c67b4191a39a13a41d393e12662064497f807717d6472434288d684872e245c9844b171d02ee17c8974813f11fc6a940458486027c17b80bb008a0f8416b897485ef027c1218a2884432d2c6198911180e140c608409f86f202ec390809f05ee0882161c2c314010bde16b82f6862f2a3c0348b0685ef0aec17b8531245a0c5c60b42f7a482170a110c04514d6011404f93d7062202ec15d822105ee0f044888b6b1cad01565fe805508690bde3a78a73008a02ec15d8383062208841698a710e422ff421a89bb0c261f2c0d4422181e2260a04fc3110e9e0e0c186837901760114390809f05ae1d3c5398a7106f20c343a78311008a02ec15d83830e42027c17b922d0442113c73a84570c2611748e682d3134228e452989bb076a1e8c41989ec889f117439084110a863672208c72117fa297217bc721008a02ec1bc830d07061d3c188809f05ae1c8402280bb06f20c341c1874f0622027c1608a02813f0aec07891cd056e13a497f85c3245a26144c185c31cea115c30982bb013e2a2c5948b0d15ee4f4c16a83b50f462a5c4198ab6813f260c4c3897312d21acc36f869901fa0cd466f884110861e8489987f505ee027c3608910856f47342e1922d0822260a110c52925fe4cd425b84bb097a12fc22782b7215a166c110862c8823261c3c884108b87170c4c146cd85862b2a2e1c2c312e114e67f18ac8862f13c492742f985ae28a2119cbe714e902ee17c8233020e00ac05d82430e4228ac514897513ea1adc18b8313013214e217cc0bb0486011451382430176170c18789c70e4214c451585ed1452240c8e6869905f228722e1c0bb04861c84298924b120516c660789e08ae31fc48d145018a023552250ca2d094228aa271ca8106762b02250c6df08c105ae0b592e719711276805891720961914876904888c310d42a1897487531ebc4c94233817616c20b5c3a908c102ee02287210a520de4186838307021d3c078823301762394549816b093a138a0b5c7211b5e345c5998b2481771c84022837907060e043a7823306220c3429484a1091a184c05d857114da1a640b58ad10a42480c8c888ed13a505ae74890151f0e05ac4dc45718e4201141bc838307021d3c1198a6a89431c84022837907060e043a7823301e20c34353843f051e12842b88db11b322ca49e985428ae33a442b885a9964e20c458a44e38b8629b2250cdaf1a2e0cd45e442338b524c9c119849da7c20f8e8ab87a684670c3418885a90176184c2468529093a08cc271869907c62b442909203232223b44ec43e39d2240547c3816b137d08ce18683110b52184c05d849d0d660f8c27384e30d321b342508b2d103e2b445f591130c0244cc9018e1304662d6a271c9d715aa26f2250c4e70d661a643669015165a138c40f43e3861a0c4407885a90c2602ec24e848d0a52128456885212406464447689d7122229e454d86df07c5128629884a1182d1276539875d093a26ec59d89d48ebb2d2c56a8b3c8177184c73a80bb266116a607885a88db70874357cadf066a2a3a323caa715fa17b42d390650ba6417a2d4c30d0b5244a48d188c30c8e170c35e464794e2260c21a8bfd14e5) (ReplayFast.packedGroup 6 0x17c35b89bd007e2812065c00722ee10d48dc84bf061a44a43ba91a3020a4f8c1a58da504d2032c0a08a171012280a0a0c4350a3a13dc96480a8819729c416b86bc814329b45378a6b0e462ff202ac5ed256500ae02a8a29000e28ac0158a090dca01142308737254e289a015c055145628a400390a1143a25d402285ff0d4e02ec21a851d018600ac51690b713ea0b9c06586b71c5e0f0a02ac05513060fd402a8983130a1cec00390a112ee14f48dc80a108fa12fc27491a312e6260421a83150dca169c14b85b1130e0b1c04fc10712e101560a0805501821cec63640558282027c02a816c832310d45cb840882db030400390a1254e31b400383db05b64fe420484dd02d71b942d84055800e42dc02280548283001c29e847d02821cd439f874514e1050600391b909d2027c08380558d4e250402a409f813e001c8bb8435021a315c4d0409f800e14f423e809f237213a426a847108ae1d24050839f013210d428e83df14e60b6c24f40cd947628e414b8a3c8143001c8dc84bf234613a48958c7912820b9c20c409f800e46e4274843514de29ac3678a6c81071d1439f8b2a80b348e429c906880ab0b9c971906880a7092433f40498dc205aa022c00722ed00ae3918652802b0b5c302872b0439001e003801500a600ac02a8083014201549ff8049002a014c02287210a620f8452084790bfe016404f8501056e44644178839227a1f94066814100d2293480641419a66349c44a8d3e80b317fc02c923d234a027418a8141056e365c37d882f107244f43f2816d032207dc6aa89f71a5507de806923f196d064691e835b27d105b669b8d3322a233aa0a0cd411a5234ec1e98d3481430054029804500aa4ffc02487210a620f8423c80a1120503360c88b8a814348f4068934327d101560248007002a014c02287210a62182c11982268093001c00a8053009200ae01589748093089c003801500a60114390874b08fa4ffc5748aeb15da0334024816d03ee183c2728ae5062a05042714049819a2a02003c01500a61c8429880491422012411f80a101c2005402980450e42289c50f8993000e4cbc5108055145a08a4022804901c2014c29f800707b20c4a15bc51d0869012611f80e100a601143aa822909d220b48e680770092090e35f8b7c84530284070801500a6011402c8721145210d405d84e70a3a08a211fc0e1002a014c02287210a6208cc48180e10e960054029872102da12820a0c6df1062278415d85ab105e09240a0883f227a0c048e187d283230dec5c78895171103368e680068143014c5158015814200ac0668c0b019a02840158c6d0e420114050802b019a08fc060801505b630340698403239a102426e86e50b62064421a423f802a0334050802b10910336050802b008a041c00391cd0a7e03344b98985130612b44b840cd814201140158007239a0334029853f0626041c11f82b7142e280c4048242856f473429f8107086218cc41c87e5243e090e1ec8434847f0284022802b000e4734029853f06261c8453883d90fa90336050802b020e011400391cd0a7e00545008a9d002a29b2050c227002b033402987210e96005427893ff1482020c050845708f2292c11f8a750a3e090c6868d9d1aca36148cb93f907f620bc5e091ad0fe648f2121ca7327f2090c5c38ba517c60982121d3ff08ae0b443b0423f8e9600540418435008a0164066874b00a60054520808327fe11e427880a114960c3c12184570e420adc6208d890d4208fa15bc04500b203343a58053002a290404193ff08f213c40508a4b061e090c22b87210d2e4fe415b8b4f047e2eda15bc045002a4ffc23c856b27d248f2121cdb31ade367c1218d8a8453030c90f876b0151005600a82290e9603344d293f918d908ce8f0800684531d2c0668b2f0c4600563a58014844f014c3aa42218bda17c45d540cd8e06014c3aa82b704664ffc27882210e06014c33a808305862e0c113836904522da415189a11406033450b42a381aa4b52114c6a71282407a113c72104420adc11991e127fe11f423c8703008a29c41618457082e014c33a866305b213c4114836701aa03d415181cf044d08a60e7822885b3024496c42c3844208cc8f093ff08fa11e453886df08ae1c841878414856f1c0c0298755008a08cc91e8047013a4ffc110870300b2478423e8479056e020c3cb835b05860f1421a42c399a2331466083d319950ade91e809d27fe011402c91e108fa11e40418c52846708cc1108c6c8467011400391e11559020e9ff84f100a601149d09313105a0f9404191ee844308cc27882210e06014c39085310eaa2904050887c8487136c349423384421c0c02987210d3a1d52024c049009a3962110c70300a608848d283150eaa0b4427886b30e424784050936709821362110c703002b014c022800723c21d52003c007002e21ca003c873163e001c00a80471079087627386b301521a6c27e421184862e2a029c751043a29b4029821d0e9e1d4418693d306220e041c18379008a1c841108211046636642a18b28846708cc89488e5158e20c42d48b331a0d08ce52d93d30a6220c42a182b70c1908863a88a6a80a708743a78751061a0de48d280531b5e346c5e68b410441014e0298751043a0de48d2830d0e4208cc1618a1b04410b0e418917b058508ce3a8821d06f2))) (q (q (ReplayFast.packedGroup 6 0xcb61968b6d0662312a196c32d0ad10e56198832d189d0dee2ca8d10869f0d3c66c43519a1e1cdc68841b786a233620a5d09f036d05260a581490aa243e21b4c10f13450d764ed833d131d0d461628bfe869f33743918cda86870ccc4c641a78026069a194c6b70f350c5e34b920485b70c5c5e98731179502be05782da862f1cf43938bcc85f32f4439c8c5085ef4b1c5e742ed8b463ef216dc3bd00ad0b6616c87390e86346216cd3971a390b16500873d0e86338a161c5310b2a34743938d1e856f0adc39c82b70e4e3392121c4bd04850ade673872d19c509c623b83f084cb0aec42c42638a622c643b4423f86520ea2119c7430fd108a624a8be080ab092c02a4227a5c614e20e4c723106100560e48014843308643fc421d800a1d6a030c21900c1083e1078c5e82cf158430840cf8926033a031c16700c5086e1708ac284230a0449941f7916a438a0c8c1850ef905b61ae88fe811b131c046403382a600ca0a0c1670b6502960588035014904c639e864e81d7119450e40d3a7424d6a066d1330b99032e10791de819326140898a2a818327bc0588a5480bf1cf402f405981fa0162056cbef238d02861af91a480e303448f480710159020e0898a8e80bf146492e846320f90176002866080b71d340b2405986621b6202ac61d069a130c3a6861d069a4a4410d8562808b0d3433e861d098500560438342800f0d8431480b10999001602d8005000e14c48d78015061a0c4499c87750d4e01142fd805513ae019c46589b5211a17ac21a8a9f172e305202ac0150622001402285fb00b64ce43538007237212f4186852900ba020c2f8805f211a015439b88cf24ea27b402c8a1680ab17c484691b9097a14f43ba93390a7646bc294805524ea27ac50a805980b2030202ace391c7a0adc06480a115162b6c57b80551619028671c8e3d056e115c06580a120fd03265dd8d071b021b9407e83fb25d9028605083950191032e0988af08193357467d83fb243e1b9407e850881432ed40508b9e8107001c02d8015061a0c4499c86a7008a00142fd805d00be020c8dc84bd0a5249d450c8a6d00b227bc2f780c1835a3fd2041c045000a001c467405fa672250202ec0150622001402285fb00b64ce43538775061a001c02e855500be233c99c82b7237212f493a8a45141a278c07e83310d85017e5d58bad04424c9202ec0051491016625b85bf25b63922022c01500b61dd418880050a6201140338586808b005400391b9097a016c1a78ce90a7a115c99c86a70eea0c3429d91af000a14c421a8941008a016402e897b12e6305c4b4805512ed017602c85f1086a146c4a080c307d244b441a86ff0a0a1b943158a0a80b3250402f8a70808b02e44bc8997141a291c61189e305ae3b1419883751d91005602280591452005402c8007235e31b202cc01500ba001429880590106287c51580c1019a01a2060c2111721020e00391af00b60014060873b27f2212406982ec80b3001c29d401580ba001c8d7805b000a46e429f853d020e14ec25b84bf05ce120c0828b090dba01645648a290a76490c8d78a7101922c9404180148193032c0648d690e7e2b82065ccc51a06202421a4059800a016c29f8007020e14f402e853b090646e425b84bf020a2c24374826b235e0b9c35380cb0bfe14e402c86bd019b1cdc51340cb8d4e001c16886bd0d321cec834405d800e46bc066805d18da28a202ec0cd000e14dc02d8ce90d4e46bc002814105ce032c2ff8539143e28ac02c80eb24fa0172075c0b901463b12065c007235e14c407580cb018103ae00391af000a03aa0a0c0cd000e14dc02d8ce90d4e001485b930d017205042ff80a31d9e287c515805d943a01744c94141a35e14c407580c10e7601a40c8896881d730344cb40cd80b633a43538007235e001429f810706260b9c13840cba5c61cec353806913ce41a2064c0c9072a10d2064c6a71282413a02ec43514120154510405b80ba001c002805b111e0c448bb806714e646bc523898314e2250421a851b0dbe4ad202ec00700b629cc53891af13062ff41ed405b800a001c02d91af0a760c4429e917708ae017403384f7128210d4957805f0e46292c4c38a3d14ae17c4050c0c311b1017e21a879114920e948528a5480bb001c8bb830d0a7646bc0028941086a017453a8b99130d0176359805d0a36017c41883512232039441c82c512ed017e951898480bb29245fe897880b7223c003917700b6001c8d780050a62305c21a8c630941016e00391b9097e468c18a84ef000a13a492191af086a1a9c44784a11282420406683a5072a0a5c525405587f6116437a402b8d22449a00acb05237213a427792430d4e2c5c57c839517c24202002c007235e001c850802b0d520c4429e917708ae11c43538941000a260c4bb8981130a25b42d3873700b500160039177128210d48dc84d5097e0c4418680cb002a14740028a6b142e275490f86e500a900168bb8941086a017c002873705ae150c20c86dd27a248e202dc5ed2112174c84640058a3a122c5288a15146e21dc43c899f05ae030c90f8523076a1b940648cfd07861f743f1854304ca098c35a86cb0fd61f1407583ff07fa0f4402e805b0009017e21a80a109ee0bdc5df401594e2268c51d8a1914aa29b429380c90b4e0b5c06180150b1e03ac1e18a7513de) (ReplayFast.packedGroup 6 0x1e84197831100ce097c17981ad026d001e003932710ea001c1c693130c9a219c0078007264e21d2007c00f000e0e3498985310809003e003908b097e15642ae830d229e203a003c005006a0e4403f88c910ea031c00389151226242448286970a2e2404007878b100e248c42b87570c02029a007c07f000e245448989090d2e031c48288c90aba152c35185590bee1d6c8aa890e800f003c42b8017110e003c42b80c710ea08f403f88c90aba152c3518035071a15642fb875b003a256449d8115125e13849fc9081211a104c29a88a70ffe001c1af87f512be11d444b401d80fe1d6c2a580c70ab217dc44388c90aba1a8c2cc908d0bd621aa00bc87502ce2962007c887018e21ac05988751106138411e807f119200d41c88131089a248c22b85350ff644f40e9800f0d3201fc4648875047a138422684570a6a1ffc3fa87fd22664d4c6b380170a2e23cc65388de802f23bc65388da801f21d403f88c9001e008400e8017128e0a6428b892683a70c9c80641318166220c03f80350c020fbc30d8699014f031c43a807f119215742a586a3006a0e3484080a7210a21b423b9300814f0e3403f88c90aba152c351908103c621d411e8413211a074c0538ffb03ce1a0c44540b38466078c2ac8553016618b4300807f0eb6152c06385f710ea220c270823d119215743518035071a4fe4098893b022a24bc4539081211a104c29a90850ffa110c8998b6504c223e2098c4e1046e21ac61e8130846702cc300887511061384063807f1192257449a913908d208dc40088170d72194411988c10b46249498c88a08167221c03f88c910ea08f4441875b0a96031c2ac85f70aba1a8c21a81e308aa02cc270844d08ae14d43fe91330ff644f434b8261211a0a3449788f105922d9c49b428d8bd621ea063c0c707f6215c03f809900b60a341188866851b00d406384730f32166405340c78ab2152c1b180c6847b145428c8944818f166403f875b119215742a586a3211a003c2a5809900b608f4815825707b23fec0e190d71f49029e03f88c90aba152c35180a7081240aa053c7570cda1dfa03fc0a7051a254403f83110aba152c35180350ab2154c21580c70bf21e6423788bc818f00d41c780c6851b25541888067006a0e3c2f685f1129a24b4063c9a70805029e188844f110e029c03380c70ea615642a585f90aba1a8c1468458822b04544ac428d8bda21ea063c3110ab2152c22785f9110e029c033842b0f32031c22b828d0bda256449d88f924561b942cb87fc851b146422e8959127623e408a922b0dca0a3222ec8830a32138429a87fd2266497443144598b324232227c311006a003c1c7801d089e100e01a852b080510ae188915a814f0c44033855d0a96003c2ac8561003a154c98380a708b2258c4ae872d0856026a22cc311006a003c1c7801d0e721c9c4ac8965089f269c04d40a78aa615842ae854b0ab24c1c01a8391071e254449c895500fe25340538807134e1dfc48e892d08ae29f2225c8e31ea609f494c443189be44c2215c035071e269c4b344098cde196c226440598422142201c30d15250fee01a84730c3e11321e9cf611ed609f476a423d90f608f4433435f801e00842b080a52479046e20290e30855016e4ea83fb00ce016c1e989d9086246941af89c306b2046c4e2406780b644a418689d707f6270c4e285b713a9016e1fd898b0222271c20483fb131627541e989d90222271c201806713ae14642db9197138620e406a82df00b6200c4e9915f2302272208dc5b713ad045e08b811b0525106627682a2818b00dc86c80c5274d0a2614480351285105e16b869910410ff616b926a87a70fec1e9810f082e271c033898b22520c341fe89c287a725b41e98435082e271c99989c3082e271c1868419138a03f403388c7138910661e98435082e271c2ee898a882f0fec1b681130222106420b89c28833262c8958312882f0fec4eb85190dbe176c4209133082e18fc552441787f614641e9843527421a4488d43d393ae106420b8b4b07a6271c1fd84d70a2a1b2220cc9d7083244ac1e989c7078a270a20cc9d508320f4c4e3932d108244cc13089d68863271c1fd811312d9106660e83d3138e0fec26b85150d92275a20bc3d3138e04441fd44158d664622208c6b30dce03f419a8cdf1082210c3d085b50fea35649439186862f1ffc3fa87fd22661fec89e831687a70f4c4b683fb00ce275435980a88807266c1fd43d388060fec18689d513ae0f4c4e24409861a2712201c067131644a48ac89c3138a46fc42187f50c0e27521ffc0d7014a04221fecb3313890fee00289d087eb1f243a943ef9c4e1d5a1f5c9a3111a186c53643e98222213a1f2d12b04dd0f7e0e7928487b70e1c0c283d483f308bc7b28f5103f23d0a066c0cd10810f66105820908a90f5606a895687a70cd416243d18fea181a1e1c11d22ae065a19cca2f08cd0cde19c83368153145405443a789ce0e9a1e0c095219d0e9e16b8aba82df3eec738816f1e9d0d766c88b6f1b1d0ce61d3898d06720d7219bca07134a0cdc4f842c5a49220a20dbc2c5036d0cb61968b7f065a316c19b8ca882af055c73442d585aa497a1decf9f20c205bc74d43a989ee0ea453943b589e64ee21d4ca710e4a29aa1d3c33b06b90e7e59f8bf9021e2a62055c0ab1af50da64c2836914cd)) (q (ReplayFast.packedGroup 6 0x19c0a5880b025e06dc9d3825f0086410c8018715047610fa0a5c2dd02590366390800506220e1c0a381d5101603c4747814b255a1b1437480d902fa04b20b0c30d02ba0c4405993d7000a0dd40a3880b069231120aec31101664f5c186816102ba419c09690d9274e010a0b0c311016643640b34147828e0584819827d20c9059e0598381061a0c449eb81671c564194791803704fa026c819416787020c3418880b327ae05840e682831b92059a0fcc2410f0e15020e6c30d062202cc9eb8e3f02cf00dc04d4161828e0a0c13a904282bb05748468e811e7a09d4822415d85063cf20a3cf3b1e2e09dc7914137861a1002091c311061a0472059c30d016503a650085ef0bda331a059c311024602cc9408268816702cc09183112502001c1c1837f001a001413790c30a9215440a3892881670c4403380e9024a07e409193d7000a238c13f82851fb64dbc1c090c30d121ee4009800b05be0b7438a86a716fa13ac03d80b30386071455f8be481d307e4091817f27ae0014188806701d2059c47188ed06ea0e041e38b0b039a05846f28f69026e44a414e82dd02ba1c542e485930476431421f8fa0826f00141348c1901ae04da0b0c0050622058447b41cd87020dd400282df183231120b0c007001a0c440338be502c2043c3d381cc82cf03a409193d7000a0c441bf83831bc23e0c76c8f8911ee14cc7bf8489013600c41d180f102c103a609193d70622019c0b3823701d23b8c1418fa12502430a11bc2bb062203c4018809a84670a0c94c409b82fe026c9058019113103a6188800503f2019c9eb8be501d2039416b8e4f11c600c41bb922702124ae20b3c2bb0972132c6f28dbb01ea059a0fcc123062243dc2ab8705001644220b3c0e517c9051e3e08c44825f0b641a88d128247001c09193d7001a00141888067028e1c84097837f06ea3d4c1e388e304f209f494c81670f4e31145f582430e321a1c8a6933b0aee074c7b48f5b1f360bbc32482d91a1d074e188806711ee2f9408781cd84420bda0b3c37f0622019c9eb827d0d4e4a620b0c31100ce2f94061843482bb3da47cd8f4b0c92058445c4137826e2d0a097c12327ae0c44033817527ae048c0a380050622019c1bb819702ba04bc0e6905902ce23dc2468533205e12241d191150742499a0e6ced31dae3b6c77182ef03474e2468085ed1a09059e353819682bb057413c827f20b2070c7e6415d946a070c77982731de1051e0a3815d07060fca0aec31102ea019a0a3c31100ce0dfc1c08f53161609e45198f0e826f0b6c087909e825f37846ee82751b75048e0918ad121ed048e0918375032d048e1888123025d04c65e585ef175d04be31286b10239048e003831100ce4f5c09181970702003400281250eca43dc2a383ad0ac6129c021831b1f5a057c9494123800a0c441bf8383139e494c2c68c450622019c4d88c5d099a091c0db8715090a031c15f81251efd04865558247025d047685d80871365031e2c59355018e118c52140c7a6aa28fa048c1f72215007e5f485cc801b00344328091003e21fa048c0c70122041c42d401f803e048c09080c70122142c44285b710c1031e1f4801e8123222400f8885022a044c2af80912676226a048c01f110a045436f8703012214c4006855f023a153409186ab127a1d5c06341158a32138436440c78d421f840af90468133026402d40a781a210849b1934a8123007c3a0874712c101fe3978892803f0014438401b82be4a4c773400d801a156c03f83810a9a157c1c1831100ce048408e81230e9a17e435288ed1ea609dc94c400d800e156c00f807f0702003400d854d0abe0de40a383830622048408e811f02460c3404885f90cd205740d18033044a22ec45987f7112222c2048c07f07020e0c188806702420474091817480ff01fc053855f0a9a024402186a51806031a048c091014e0e1a03fc07f014e001418880670abe156c090811d023e1534098813706ea0d3419f86f3022a073409282bf1be223b46ef91030bf904de098807f014e001409b88bf116e0c3445985b7117504de1888067024a048c08e800502420c3409b88f504be074c7a941378986047c09082230622019c2ad811d001a006c2a6813702ce048408e811f078e0a447a58f411e85074e261811f0242088c2ad811d001a006c2a681678bf2195430f93ef0de104de18880670ab6048408e854d0246059a098c07f014e001418880670ab6048408e811f0a9a048c0988137024a07e4468830d119a097c0b3cf531ef217f421385331ee504de098807f014e22bc72e825f061a22ca098c07f014e0c44033837510a6156c090811d023e15340918125057e37c447689a91ec6377c2fe825f045e241c4664115823a048c1f9407f80fe02461ba8123078501fe05380050622019c03f88e111d6157c2a686a5022a23a203fc0a7000a0c44033855f024204742a68123080e0b7416f86a5061a44a4048807f25721a648038fd5037e3dda048c09100ff01fc4a940918122045444d810f11510456090811d0d321ce48158ffb037e3e92048c121023a23d445b894f024a1a640488f8c818f0c440338121023a048c22540b39fee06fc81340a7a2ae04741bf8123032d02461778f5c80ff227c08788aa806b024402d4021a02e3f7c0e09066803b0c3c02d4017a74210d2007d1bf1082) (ReplayFast.packedGroup 6 0x1034128824903b2179c0d2818d0ede03142a285470aca18d406180c904b210d44ba82cf930e0f144b84259800a044c21a825917fa28b2061c1d908aa10d406182cf0746089c6e142cf818618dc002867707e21c8457a82cf1a9216946a542cf859e395479083891e3d11560028b2115ce1154562415f9fae057c77f446f988e3be424b8ff088cf1bbc7304215988a24a20cec19b033a03c40ec84650f7e066c00681d908ce031c1bb80670165031e00681d9000a0c4c12b818906aa24c410a866b00ce1d640634467833600143398251062644ac24380e9068e0fcc883892888cb0014330846504a20da42f6899e88cb00143308251273217b41b44461950e044c5dc413197be0444098445d857a0b445b84061994e1b1403086ea856b463c15a40c7818e1214829445989da0d721a5d0e30afe0d2a227c01712e50db600285728223044422740d386da001433086910d42034a22ac005156a2c8c11885db0e522dda227c36d08864fe407f844d800a4242221c00514cd110628e9118887f0de4219c00d00cd0ae634893a113cd018606a911d05720b84030442b8af619ea20dcf0f201209f48154417800a1d5a204c487068d101e2498da508820b8a0dec1bd166d04760de811c880b06f45544321837a4412062c1bd0189026e0de809a812306f4048405b837a0c82003c00700b5100e0de8bf686230c4402d4401837a2ec21fdc1bd244d0fde0de90d080c306f403043f5837a18621f7c1bd113908660de821887d306f447b403b837a00ea1f1c1bd22810f660de890a87ab06f45a343c3837a247a1e0c1bd21b10ef60de88fc876f06f48c843b5837a1d921d6c1bd08650e8e0de8a60874306f440c439b837a239a1c8c1bd18d50e3e0de935e871b06f4901437b837a2e821b1c1bd26f50d7e0de8bd486bb06f49184351837a42ea1a7c1bd10150d360de90d683c3078402d41dd83ba016a0e7c1cf00b5075e0eb805a83b3076402d4095812a016a0e5c1cb00b5094e0de825284ab06f412a41b3837a06ca12bc1bd04ad0936126805a848b091402d434b837a17f20dcc1bd037104ae095805a862706f4189433f856e03d219cc99f06720f843ad433981a2453c8b88752864f09f47a94325a7e20b6a18dc3d501e20ed407a40cb81ae09a41db80cb0d8d098e13193f4800f001c1e0430f800e42aa038c00700e10156003805485ef001c1f142e3800e1f3a16dc00710790b66003856c81f7001c07d42d7800e1d8a164c00709510b0e00386148583001c3f842b7800e21ba14cc0070b390a460038814851b001c2f44273800e478a130c007270106be00381ae8483001c2c8423d800e1e9a11dc00722d508de00383f68047001c01142298d661b7c20b417585fa0bec0ba41738d3226ea0b8c3bd045205c40b98e92845346d47c4415986fe0562110c2b7069d08460fc8a95168907e6161837a82bb057471941e78c5e28920e9c1d31bbe38b413d8e1e83a7074c4a58de683a709cc1408e2282bb37b41408e4482af00141ae402d805a046e18690f4805b077c0558429084e05741bc81590622046c90191490bf2159482a802c80cf024c04b815a805b0c44033802d02ae3b547b182831ed5055e0ab821104fe3c320abc211202900b6188806702ae00b40df81d304223f720e9c1bf04fe084477e402d805a07367cb8edf05063dfa016c0ab081a0db40e6802d0c96074a016c02d03a73b841418f9c839b3e1c76c816f892e10d2016c3c902ee00b47728ed31db6106c0f381f8805b00b4141839b1f1a3d743dd81e70f11055e0ab8edd1f260a0c7be4157837e3f6413f8ef68237077c05584290846109c0ae837902b20c442e885d502de0c342a38005096a1a940d5811b02ae0194708936b1c1a0bbc95b41ab9b8237641428e1a82df17542a381df0156108c0ac83110ba2019c18686a502de068c0df82111c11068e6dd8de902fb0a0c6f0416f82ae065a0aec3110ba244040ef815c82cf38740df8dea82c73e947ca84971dcd05660ef83110ba205645d9838302bb052c494415b800e15c20acc3110ba202ac2149101094d055e0bf8512829700140ad413584522c5a07bc3250c0503a606b82fb23d103660b780d902c6055a06cce9302b23e22055c31100ce0014059881301b2052c0ae88f702ce02ac894813101d20b741c38349021e2f9498990a9188a250419c8489210903a609680b2815702cc09680d90622019c0748375000a23dc0a580b31026010c171914717ca12fc08791a3015503a6188806701b20c340d180e904be02cc4058167000a23dc0ae814b10260e1c18a817d035642ec555813501ee0bcc1a6834b0f4a04c4401810f17ca4c4c21a93b5188a031c915417d8622019c869857b156207043f390070c8240020b3c0d90622019c0b3837907020c340d1800511ee05740a580b302fa202c8948131021e2f940788ab307e904c6110813082fb2ac40e0890d0f260bbc7808283200d059e059831102c2151c8694161861a43da090c31102410576186815d01c2052c1bf8383062202cc98580d9000a019c47b81a3021e02ac894880b01d2097c1609031206e190481a40ab81b20014188806706da074c1108bcf175e17bc055415d81b20c44033837f016607540788be4829702cc18890d881b302cc18890d927ae02cc0ae830d02c203641bf80050622)))) (q (q (q (ReplayFast.packedGroup 6 0x4c2030c35300c1047608e81ce87731cb420843098e5e105216ac72305a905e61168178812302440f0407f863a01fa022c24b0089047e3468308809f047c02743af880a072a1c6c38d03c10eb61d081e085ef0bdc35340ad8bca02b2184c3090bc104364d6896b021a26221c7c58108550d361a68c2d0855013e042804f00450e260c983d886d710ec23d4355860a0e3a106c20d16ad0cde19b83552022400c13a8f0886ab0d541b582751e1618e4783436ba01e18e48094355a00a18e48004337866e18ec3228f35207e09d482e43379c260cdc13a8f330c7a3ce219bd03d0c7a4102185caaf1e090b5e06e88c2859f1a3437941f19f5207c47fc42b58182277425689da85530aa493641779cca05dc7314237846e262214fc0050a5a0d1c3ab8d6a834b0f4c0d28f0104f63c320d2c279169906760d2819c85233d7c77f82851ff509b63eb80d707ca09b212cc29f0d121f5c8d14149853a052212bc4ed0d4d08ee7b68f0f050a40aa112c225269108de08889ac844b37ac13d8e4283a705fc0e9421788421a9a10ad02f0f720732107c29d053608920e6c1cd041e3cbc1408f20841f09fc142905684132f5c78741e7801a08ec6214183967e2ce45988b9714ed006e00d8f790306411a0d2c1a51f1a09f47b841a5850a1f1a0cecf131db609ec795417982f21eda0c7d0791f1e0a14796415382a63e5c7b9827d1dbd054e0a9903b04f23cba0c2cf99210a0a147984183850a3c6a0a9c27b050a3c5209ec005062228942218a1312fe27fc5348729166503ae28791650615031e05282da818703ac512406380de018c0f3406f944a11a4513406380c601bc5188bf51a6101be02b8a2680c7298c6978a3100af28942318a20804b00145d481111a5d0006000837f01860764012818f01e21192012c1d90002094405580c306ee0dfc1c1830d001a0014049846505ae031c078936b26da0f6c0938c190429000606180050cc2031c00080f126d647540c78185000a1984037802503b100be002899d02222892012c005212219840068313024e4e840cb894106020c0c09e82b7056a00940e1827f1fb900964ad8f868003030c0028661018e06740ec818d030606649b8924500ae069400081272742250409e802f1f3a399c7a6802500c63e5c10b87a9251e0d1c7d2413d9dfa070c77241278d4e4cec9898687073500be142827903b2070c093820f1fe23ea47ea806306063fb41d1802f04924e32000c1a500ae030c0028661033249149b891b105c2060c0c680c7033a076409e81c300023a8c13c82851d6a3adc0a0c76d0d4d00060ec81c3000a00043d4802f0492199c9478208805f00143d481d904ae062409881e31cfa3eac7f984250ade3faa000c1d90386054c0028001005e095c0c481e31cfa3fbc7d58eff02823fca017c1d90386001484885e7049219dc017820986d60d1c19b8fe4805f18dc0ec81c3072218c428883eb0736028c2f8873b005d00060ec80052122198407087570eb60e4417a86650736114c98980a30d4e000408885f1134504f60d28057018600143309091033249149b891b105c2060c0c680c7033a07641168209046e04f439087570eb60e4431882f50cca0e6c18a845326260fc40518cc90222279c59a8822827b0824002909102a6179c12c8637049219dc09e8347072218c428883eb0e76028a09ecf991ebe3d3c7cf8e69079e159c09e425984ae06240f18f991e9e3e7c73481411dcd08de0ec80050f5208dc12b81890262078c7a78f9f1cd210942b78f94846f1ea41248667251e0dac1a383371f1d08260028e471d4e3a84756802500c63aac3d48eaf03120d1c33383910e2d018e2b383cf0c86018a0d2c31303b100062f381c3041e10d4237869b00023fa2063c4b9018d015e06180050cc20664922937123620b840c681d9010e032402b838f06a2047446280c78996182202bd36d018e177c00292550eae0d1c02b8d6b0fbd015e043800d03b2092410480570262025c01140c986020ef2063c2fd1009030e0ec80c30192081c12b81a503b2081c12b800d07fe00dc0634207801a0ddc03380aa82bf0824103810881930764061837f02be00140648a6318762602064c1d901860dfc0af800d000a17b411b806701920fa211bc0c303b20dfc12b81a586aa0c4a0afd1a507ee48f2061c1d904a2030c18941519eb23be413c8fd081d33d34768827d1e8900be73e8fab1fe600bc7f540c384a20924297800d03b2001489580c3247a041408484bf098a133c268831506b20bfc1ae812905c6025c0a886270be203a20a8c1510be210d40af8259059e2b8a0afc00508aa2ff46bc4151800a03a60648a6681870944124852f033a076400285e7010a030c61383ad0a7e00c407491a526e20bfc95f8b09046d03a60ec80850186309c01b803104920fd48958251033a03a40af8beb02a1057e89581a481d3076412480c3075a02146138037007214fc8958251033a00142f3858902be03a425a8449087a08de3ab8676841f39ec1428e5082bf003417f8303046e468c56b8617077613440c185a081d30b9c45140c3810a03a48958251049214bc0ce800d03b200140338097062a0d6417f82fb05fa0c3c9f4820f02be030c6178425073612dc246806507720ebc0e186b082bf00340788291031a1d5c353834702be070c47d40c3812e) (ReplayFast.packedGroup 6 0x7e01580170226030200bc00f005600340bb801d00a6007c00b89a327f603448d2923d140a4d0c18a82fb05fe027435d82bd073227bc1b987330f561ecc53691ad227a200c21c870b14aa18040388a3b086207ec5244017803e014c007802b022a005c9fd89a0802f00ac00b801f0a3244dc08a8a02803f014c007830d005605dc4c98a2b27f6469400b89f5062a007a029c00f061a00ac0888a2b002e014c2e640178d221a8400b40538222003c18680b1067a277c41a87f51072200c417913d0056003c18681111456146436f80ff000a05dc3818a290eae1384359869905aa1f4c7e189c1046e180422b85a300a6018a058c00f061a044451586df005605dc5148699019a1c1a007c02b02ee149406e81190dce003c19a80fd118e281428c810f12e2055c41788390ee244f440191f30e1212cc25584af0c02040c7e187ef013a10bc22b83f908a227ea007c0dd001e02c44b8802b140a08a450140b181ba003c4c781190056469418a8a05058a280a007c11902ee2ccc8df88c7108213fc899800f12d2055c4d1400f823205dc058800f02320cbc0bb8b330056260c1628984801f003c18940b1862205dc08c8b33016203060d1898481630c4408c8177237e211c40188c709fe0cbc06e802b0e0603448d2923d06ca078c05893630182294c7e78a388183027401582c5018213ec51d4119823225cc09e817b132104f606e89f3067604f20bdd1a5062a04f650c811901ba27cc0158177247e210489985cd0d221a84227411981c204f450c40dd81ba01fc504802b142e045450c40dd80fe00ac0bd80dd02321acc1fe41198056044c51440dd82f61c0c03f80050eae0c4c0f0802b0a3205dc0d180d501ba10d4353894109ae172c1be908d10721f9424c84130232468c18a82c50132291a08cc02b000a08fc162909081bb068c015800501ba464c08c90910576475a0d1c02b130604544ba417b80fe28ac015817b086a135c538934d061105ee03f817b01ba28ac01581131309037627680dd001a48f43b682a3053203ca0bdc07f047e268c0158177022228a42709151021e210c4ba87f5274209948c9407f805644a403f8a19134629c41dc810f086a4ccc4c2407fa25201fc21a9333005604f40bd8335021e0b144c1417b805625a411489a0827b00ac4b98229142d01fe015912902ee135c5fe86a1088220bc41a913d0fea01fc09e817b066a0d0a0bdc99113ba3ca450b413d862a04f419a8973142e086c16a89aa827b25a44d0821b05aa262203fc02b092a1a9c3508177088220bc89e879f0dbe1f848948311201a285c4d080fd00b24a1c4f68345051d00ae002817714ce00ac03f84350d421104417913d027a284c18991bf13fe44a44ce8cdf14c904f603f8435000a299c1868a25005e0f1489589fe80ff0014533807f12fe05ec1868a25005e44ac4ff8323027905ee002807f12fe05dc0158a6714260c4c59989ff2252267419a813d874e299203fc00502ee00ac276807f061a4cac509899d0a064ccc4ff407f89da00bc189852f234a0bfc1ae402b800a299c3818177062200745128a13063a01fc4ff813d0d760f14463843509fe00ac9d0407f800a0c44017801d1426289418e8a6706b6299414b83a700fe10d44bf8419046905de38180050515055e08c9144829f371c71d827d1c4101d60d1837f02360c441d081570062068c1888c0300860c341908375029e05ec03a414f801a46949f8815a80eb068c0ef81571806010c1888c2b0702006c1ba819d000a1004186803107ea0fec03a82df029e2504111832d0a66054c32c81f513ba2fb44c6415786220c8488081a306220c840d583bb061a09bc2008375070202ac00283f502ae077c0d2801b0622071c0a782e9234a05dc96f8cbb1035071e188912905be41dc1318369257208bc887849082ef067400d814f05d2088c9228177065a1c74299865902a506ae02191011805055e1d681a303be300c0d580e1062206a40ab80e31cf606fc74241ab81c206a477280e31ccd06a691c912900d9068e1d6830d06220c840ef819702f70eec137417784220fb20abcf0d037e3bf209ac57d2202496c881832080670c441c180b3070200b4390874d0cd20c34019406d93ce055c08792a10269012e7ee8b1d1f0d00ce019936b00da250435381a3032e012c2fa85f302f501b69d0931308520eb2019c0050bce0da495c86990df220dc3c2800506d24ae434c800d034600cc02580970631012e1d6832104de065a019c5e700da41dc0928033038e012c0bb41a38032002c2498c270bea17cc0bd8197017e1484265910282f7438416791030356068c0df8e0881670e0c188800506f20e0447682b30e9a02cc186809711c609fc141827525323d4c34486a721861ee405e90ff267620ac009817b10e606a2159c30d07060c441c088ed06f20f1c00288e304fe0a0c13a92991ea6430c3dc80bd0d12004c00590ff02f60e2c19982b30d4d0cce1998af282f70c6c8ec907702ee05ec7b34333a56e0f3419980e5134a246c4c6433395220ccc53d43cd866a4bea18cc09300450abe1b492b7276e4ae492e84e11072200c7e14029879a0c640148766829b0cb4579814d055d022e8d1808b05810f3e2a3876e877b04249db43bb8032002c613417b82f6397a0bcc03101e1002600483e282ef05e40bb41318156)) (q (ReplayFast.packedGroup 6 0x47494c406f8ce6066c12d4053800a141a015c05300de00ac20b801d000a1d6c32e80bd02fe14b407881330d1603e42e3413382fe14b4135826f0d8a03e40d34053a1e600ac9d08941082e00143ad800d04c200ac32e801d00a604cc90e923d04d605ec2ab81ba826700143ad85c1026600143ad865d003a105c006826102ee00ac02982a900de141c0bd8307075e0682029c0812332015c08889911346014c4c74133805648f403790f3000a1d6c32e8671003a1c8409981cd013203d425d81ef08a6040c0614133826603c20bdc0050eb6197400e8417001a0984879802b0b8201bc39085a302f60c1c078417b82ee0aa49d08435062a487413480572496002c6d289fd075610b482781c9180101be879802b274200143ad865d003a105c390800d0b460aec0bd82e504d609a42e0818b04c2155c0bb8099062a071c91e80811b4a06ec216806f128210d40e48a39148e145c53241c9856a0f740f881eb03ca3efa0e3d3a1005e015c21a8111132a265c5ba89a082f743cc01593a1000a1d6c32e8507082e14b414d91a502f506e615c81110bfd05ee14d801d02fe0474107894103ea05ea015c0050eb6197400e8417001a00ac17582e7053609840bb402ba1e6105c00e80050eb6197405e817f0a5a017408391a3020a492c1348227055a1c3c0098811094e06e44a0802b23b210da0dcc5c10b7213d402884d282f7263408889de817b02f4461817b0fb64a7207ac0f501aa230a0d5c30b201505f60be8e311bd209fc6e6417d82fa0a041428dc482fb05f46dd40118022004c93f81b88347153c2a891e5037104fe23386ef1d120a147294119827e23b2028c051023105ee15588c282ef1c7c94e897c818303045a9413f8466238a09ec3810cd200b208cc447077d0456451826b032d015602a86a6818303041418275200d030678682771e0102ee0608057020e264a031c063018102a6129805b04b5015e00280570cc215cc06080bb14120d6402b8045144a27d44328a290d6e02a411e8434817702ec4fa40579452080c5128a2b13ea0304432895b0d6e015c39c84e10b6e4e7c36a8a09103e1bb4899801d275a287c04b91bd14420adc22f9363143902ee5128a2b0b6e28a2037c0d7062a28245128a2900de041c51682c5145501be4fa8a29141228942db8a2a80af289c02b806f2496287a02bc0570d4e015c348875b144e289451585190ae6138405d9313072604544fa86b710be28744158a1f17ea44e43fe87cd22660f5a05dc0570d221d6c5138a251456011405d89f5022b42dc06040bb8a321adc165885f246a28744158bf480af015c21a93a10175015e3ad857325a2289c5128a2b0a32138408a80570a6904563fe87ff062e16d43fa8a2d093242dc1c989f50d6e424c42e83290daa1b4402289ad143a0aec17640579c86289c512805717ea2fbc37680c081774b443ad8573017641a4511866080df28ac2f58737141218dc08a83e1144a01bc270839c822b28ac2f58737141218dc02284e7000a2894037839c821700dc1fd4103813a116c6094029914a3a7c84080292111027652a8bdd14a5016e125805b013a030206ed04504fa3cf2069cfd71dfe09f47fd40c1801e28b204ec24b048a030404e84d1097a092402f80d28163003c4d2405b80b6091412582490162017c04e84bd09a2034e00280f50cc1027630e82450496466c189405b80b6030404e40b180b602760318113001e02744c34063801e04444d2405b800a092c06e866101ba0014088805b178e0914125861d00c64e8498985830d4a0c4c1ab88d280c7001408880dd00b62f1c122824b1786092402f80b1059a04945dc869b08061a9c7c3405b8496044400280dd01620b341228125049208b40818bc50e52016c5b68b81027d016e0028111178a1ca4069866100b6097413382870f1e20d4031933b0869016e0028bc50cc22f0c0e48435091a016c9d0829f024d040e12583130489037606080cd800a003c53440c1848a092c189861d08d902c60028249136e02c410980c1234a044c01540b1818204240608361016103061258249046d02c6124809f801e26fa04ed1a5042648f2038c3910e35017e30e839123320b9202cc3710bfd01562a48b7c80a712b44d04045808a25d44c28983001e261c02c884b1816041c1b08971047a468c16386b7086a134411c8973000a0bd2015c983008a25d4007898700b22614425861d005614c49fc896906c2007c11e846d12e21f0c21a40458622003c4c38059130a212c02289690eea0a24085884d12fe10d44bd898109ae017c94a404580560c3429880ff0622003c4c38059130a25cc4c184e100a6011421a80551302017c1d9897b055e25e4527846b12ed01164c1805309c2261437285190622003c4c380590916278434b882f10721fac40187e50a6a335422b840f12f201144c0805f22be25ec527897680c71a84220405980b2003c4c3405980b226144c1806312ea1dd44bf912912e216dc94a4063930601644b780631306261439d8699020e25c418f8005003a25fc11884e11669018e02c898512e612b404f405980b20c44605897480b325a44b7898500c625cc02c879f105e26144b9800512fe20a44c1406398160c344ba4053930a1ce4015c00512fd007e0838660802f011c011400f801e0c340158017003e25d451582291451) (ReplayFast.packedGroup 6 0x5fc1a78311078203143b7812d13ce4f7c050851307f2028c05b807f20c63fd471e90731c7202c205bc1ab202a3c3470a8e191f920394058ca87151e2a4453f85cb0a3a1b7c178929680ff279c18881c11fba3bf4072807f1521028e07891d50302197a050ce091c36070471f409d80160e041c1831100561c840198099032e0324180817f023a0ed425c8295071603d4252818281332b440b0408d861a06f2044c00b0e9a022435380b100160de4006823c8113002c03a83790866020e005838103be065c019830121e90096006800500ce2a22005c00b004a0172040c6210102191431d906c810304f4835406f800a01bc08881330d42020c5e2406f9c521a84037813280f30f3c1ef406f925634f2030c75f0782063400081468017009400582e7000a041c3ab400b800a002c3ab402f883e0d2a005c00b043a1234297800d00560014121823d0e1e0d841ac871302520c4c92581e1012a076416d82c10cf6023458490f10901002e0058359043a458c084846d01b6186c30e8796801708743538025062600bc037810703c200ac16b826923460414009801900160d8438980b7199a486c23b8060805f0c4c353802f00dd0186126867a805f0b5c18981e1043a0094006802b000a041c8d1810504d609a41b087110e26492c2a4801900163694872827109ea101c0bb4025804a00ac00287210eb61d5c296802f234a0344050808122c60c5438787130626029c0f0806100f2022404e809908690276168843503c2469418a8515140a055c1be883b08ae1ed49f5867a8113469418a89f309c20b4435b80991a161a6491a80891669026635b84e105a21a6c28a8b35245e02261168bda80f3285c83781e1234a0c5403c8a7114061b9431b82bd04be4ff43d587ad0f2a1e7c899811705260bcc2e591450dfa04e42e7893f19161a7c34a8bf3027607f42d7824d204101e68d28315045a19ec22b80791b36327c671922b057a097c3bd87fa80f30df421a4061800a2e9c532402f805e009404e935d00d200143ab875b022200ac3908099003a30e41a98aef0112018405c830100f2263435382311d86407c0ff8fc8813314640348111000a0c4c22682d100f226449ad919701f60df441c87e519aa0e4c1e48099132a07bc2798701020502769ae80050eae1d6c0888721013a42444c785b713210276088898f0dda0074088845d00d2028c8de8069022211740518005212214640069257104e02744018fcf012e265415b93628147146408880051342138435b8b0f03dd00960128a2a80d31a449d081b8804b05ac00287570eb6015c03c86a70bfe009400e8c3915de329c04480610cae0c0405180b91d6e3b0c0e08ecc804b00143ab805700f217fc0b58721062602ec21a80fd000a351c0348099004903f61898721141214742458527000a1b948a280fd06fa20bc41c87ef0fca3354207809903dd01e606a848d2626464c27685e326d20b84079804d00f105ae00287570a5a1d6c0158721234a041c8d3870f0e260c4c053817b02ea05ac69e4175800a05d46778d471966172c158860682f7078422b817783b219ea0bac37d245633cc65283d10ffd05ae69f8ced0b6e32c2053c0a71159030606081c1156100460bf80870022032488883b5023a0a6c14e835b0a5608aa0a9c301075d053e0cc80a8828b05140a7904304f23cea0a7c28504f63c5a0a2cfa11dc609f47ba413f9bc6064c97b413d8c7a41c2099c461171d030e18083b681672fec77f405f8eda06e2029d0e116b100ae02f8053001a030c92d86a7026600ac2768095067d00ae01580b300a6030c27c805f24b62b4400287570a5a00340028095006a0264289840b0cc247a418782da826702cc029801d2496030c35380b3000a1d5c07c84ed26261d6c1f391b30b824be2061c053003a02cc0158721000a168c06182bb0eae1d6c3388145274204f44a084350a2a04cc07d810705ca06540cf85c1029e1b4c8c5881f2266492c0a9813f074a0f2c4148a0a829f28e428b924b148d051600280b3018603e43ab413d8056014c00280b301861d5c347875b0576007439085a3142600bc512844314ca1b9425685b113fe10d416c93a105d504ce5158a0902d628a207dc111000a42449ae816b132103e6002801f05cd030e015805300df07740cb405f8aee15ec02980b3005600140cb83850eae1d6c0d28671013216ec2de815305ca0bac0068005012a00d4083936d004605140f78237018604441cb4053816600ac61b8053032e03e42ba805f00de112a02fc05301f2151c61b802b032e02cc00283df0eae017c3ad4053986e02cc015800521fe13e40298313053e1d5c3ad81350cba329c4698175024e0b9a07ccc37016600ac0cb806f186e00ac0cb80b3001a00140d280fb0bce0714358862502661d5c3ad868f0cba0a3423680f88267047405e832711c503ee61b802b032e02cc006800506260a7c3ab875b0d1e1974334828d08da053c07cc2e505ce16e49d080fb03720bf494c40538166014a02fc5bd00bd02ce1888c37027a0de41868381005600340cb86a715a208f487b80b2805743cc0158381061a05fc07c83af02fa047207cc02b027a0e0c1c0831121e630dc08c402ba1e6001420b802b01f20c0417d85070eb619c432e866924aa12f435f934100162df41a68941253103e6189802a817b))) (q (q (ReplayFast.packedGroup 6 0x3cf2011c02100450056010800f0012002c7ef8f89038600548334021801e002400581dd03aa077c01081dd03be07541e080470506014402681d500163c3a028c1dd03be07541e080470506002c79e404d83ba077c0ea83c1008e0a0c004800b03823bfa01ec311007a0f040ea81df008e0c440628940808f00240058ffb211a0704815403d8622008c0088377001e002c186892907e61ee487085450322431c02a4023801e002c00ac079001624a2007d2bd001e0c441bf801100ea10a4005801502ce008c0df8ded1dce3e5401e8c0302de3e9201ec1350621008e005823b1a42082200ac00f257a0c441bf80110012002c0328e0b026a0a42008c00900162c2c01f8b12801f00440028015001e005e12c8660801f001400a8c61257a00c4006809d0cc247a400b8109020a0b6c15280350252003c0228057072200f200ac011257a00c4006800b01de03b400a924d028235ac04e80bf008e008a00ac01102820044172801501da03bc95e8031001a002c6b5809d017e011c011804d0bc6018a023c1270069005e0188085002d00560068259053248f2008d2bd0062002c00d808d002a011c07780ed00e60b84112800b003a00d413582690aa21a2c346805100be391400880cf09a6144c222871680a3003491e805105c5011e95e80050052198200ac08d014200c43de800b257a02340ec823b0036003407782e5053a0a6c150818f002a0214247804726ca008c8e980d725b10056004800b0212088c11b808b002a0554758408da57a00c40a7800b00360024148823b02ce00fc0df8ded06260c0c8819376811700240058223002a3aba043c00d000a1984666832481034cec35340799a420fca035c159015101260078a730d32020201fc00900162c2c5518b60807b044c53440298016006c49482e7053648b200ac1f302020dbc5aa4011801600141a38367009241e2004c1cf00220054004837f061a00b412581d08013004400a85d906260c041828029116a0e3402d837b00120a7a00ac015007a0044035805b007e057c002800b002a0bf410590a3054e01e41828301013a35ac0468513042e198203cd0d5002101ae56883de807f0c3400ac313002a00fc035401580220c4c005801480d700441bf812103a6002c03581a30786021c02d8205048e01e42e2815d0ef23012043c1b50366155c00c870480f3047c061406b80220dfc0908196802300440358029062501ae35383c10022003418982fd047a0c040438355000a0a7c0354071883a0daa035c4590cc1004608d800b000a0c3404390f722220ed41aa85470aae2b443b7806b026e1c6c00880c9003606746c980668023002c18683b521ee155c56885470ede01ac1c38351010e0d544628b7d05be00440d28145038a06a431286b1017901ae1ba83450229019e17c93f6807b0c34014c08b05fa0034002802900ce1982014c2fd234a01c40e58c2f01162374180936d01c21034006800b000a06e40968c37006e01e40438023007a01ac0a1802901e202b41a3408b80e2072c047808b07de03c2045c301011e0bf40068ad701160172047c07103960e2417e800d006e021c0ad805d1bc64dc4180936d001a1f7c047812d006e021c0578022815b002c85b8c59242901c603880ac811342dc4474071803a02c418082fd001600140c4834700e24b1410c808918cd02c617e800b000a06241a3805b06be01c2056c3010016006a044c19d034a07b404440ab86220034002801d012a00d433082db02b6013c10f91e881473a2c13c8e5a81434fc4188800d000a025461282db0cc102760058e251bd609e46e7409b8016043403781251f490236005800502620a9c264408981d2022414282791f6d0226775827b1dd1020e00580dc8103003c53a407f82b61982019c577048100ae2fa82c8804b14bc1a082cf0a25002e005802501fe00ac019403f95a206f2015c00b070201fc01680ab004a03fc1bc83830622003401580050e4230bc1e0808d006e1dbc09680930a8a151c2a48363013205fc1a7826f014606bc009939906d217b404082cf0e1a161401f89491c26115c15780e71cae25fa03fc02500160c443a6838300fe0f0407f838106f2020c188876f0a8e04b41e0830d018a25049ef81bd0142022404cc0c1028d02263b78547037a15242a2803702fe0d3c137809b074604a40098bef071e02d483a863480ff002c01280ff006700cc1c08099032e0c040bf817d02450096002807f0112009419c93b6804b01fc046808900160e0401680ab06f20e0c1888005004a17b404e83c10126025c3b7812d06d20d8c2a480a304d6030204ec00b07020de41c1802b006602748888336813b0274188402580fe0234044800b070200b4055837907060c44015802500664f3404ec0c902fe0c4400680050126025c1da8123035e0e2c14a831b20ed009603f808d00160c440558089070200b41bc8383001a00ac0028721185e0f040a38093012e1dbc096815302fe0d3c2a285470a92028c0d7826f00260204167870d0b0a25247098457055e060472b802481032fbc96f9075015a4a7404083331c250226005843f015501fe005838106f20e0c188800d011201fc11e813702121a9c08c806702150236186800a80ff0224005874d07020de41c183110e4202741e0807f028e1dbc0608547011901fe186831102a6) (ReplayFast.packedGroup 6 0x1e0008007049e001c1bf800103aa0044078800e8023081c003400f8006001400a40078002075c1898007015206340ea800b000a03c46244001800a000414580028003000c000831106d9000600780010012002c1bf8375061a006c00986c504863064008401380020dfc004801b061a0dd400587190dd2004c353844b253209ac13682df00d9004e000837500161c64374871d00060034002933b047a2df4275801317d600cc00a800900020dd41bf801b078e0c3400180050c3a007416e832d003e1ce45af86d7072a0cac5b9401f800a4ae200ec00106fe0dd400e802100fa049400483c711c6000400286f1029243747a9801f00462ae45ae810f1925008e7e981e901c62b7200fc0030e72007a010c125001200145af8fd30dad007e0048005003e316c63782ef0b5a054200fc125001200147e981e901c62b6200ec00520ed004e004800106fe006c1ba8b7d09d6003411e933b061a00142259299094e09ac137803905ba0a74009807b003a0b0c2bc86f102e60e7a00ec00106fe000c0028b010e29006e0008375001601d4006802b002f052c00140118d4e112a000c0010622003e1b680028003003c0008009001600440e98119032e0c4c016838700ea17cc211801b059e005c46280f4803701d42968349101a440a00bc075084600b42f98003000a00946264011802e003c00080030012002c0028313070e01d400840178006005c45a84271a4215f481786a50a661a1c066852d2205005e000800b001e0c4c1c3800300120014008c8ed11c609d40728f530f721a241a4808104c5003e00780030016001418683470a5a0e4422c91d50d4e228c90a400f861a00040048011001e23b2008c003000a00442968346802300040018009001e004460188a30096016448c4011801a001445a8091012e024c483807e801f000c0058005068e42dc1134001801e000c00580050626005c00880a923aa0d1c00082fb2429005e00783130006002c002840880230174007c3770006003400580050022005c0cb86a7047a090c38c86e90102003c1258014801f00441bb8003002e065c353800b04861c643748b7d187e1c74006823d17d60834186800f000a053429982150cce095200bc0170022006c1bb82f7032d006e186800f06ee006a008c30d001e0ddc0658011002e006e0018009000a0fb45a281f900ce04940d683311ead005e001800504963112008c3770016306495680df0d1a05b2007c3770006002c002824704a20c34007800100223064083801586d214349db40118752000a007c0030012002c00288d5025e31140b281b718321e32000c00f00024f32007c00f002a000c00281890006001432d8011068e15f4005852d03ee079a008c65b0626000c0058005068e228c851400f8152003c0018009001a002c002837700ea01ac32d805b00562d141f681251eaa3e141008f7a801f000c006800b000a01ac054837700ea00ac1f682bf05a60884131817901aa0c6a003c88f0007000c188801d001e001c00880c5025a077c00f8043005e03c40369129069e008a008c00700060c44004800b12520a441bf803f047601d460181bf0852058c21a400780060c440058007002e0dfc00880750afa22d469084231ad64f7200bc00306220074007800b01e20fcc3dc90c32252004c690801b0022000400b401b80164eaa00bc00306ee0c44007800b000a41dc1b4812502e203647d192f1030e17b412583bc800f1a44001801f0621000e01081dd0042076401080070052003c0058095006a000c00d80171cd23b9c0718044802f005c01480070042009c00140178042025401a8029000e000c00d800b000a005c10440278042025401a801b000e003c006800b000a198412c82db23d2031c02780a3000a198407f80090016011407180bb022602cc4f4401b801e0034139825701e5000e0f0801d001e00240058ffb1d3e3e945a8801b211a357c24d80270eee000c02087811f8206c414e81e324d9001e00e8313000d007e00583c1025a077c0188046800f0074007800d001600140ec81dd01e205a449483f30f721984003801f245a041410f81a1013d00a600e8313005100be004800b1fbe0a0c77f40298052002c0ee892080531a440248941274203e2010c313003b00bc353801d005e0084186800b005244ac173822720a210d2014c021061a017200ec02f00420074186800b076230bc008802900de026c018c001211900be00e800b091a00bc25284a7097230bc00d8303073500be2468021003a0c340058005078200bc25184b9026a004433080a922560004173822720cd00be00e83c1091a0c342c190e124b60a7c1cd4021803a002c01086a7091a4c4c99d803b0eda1a1c6b5839a8043003c078800b061a00c40348e431d3e00247fd8e45003a008417d8303015a41e42898129007a3e940df81c3047642342118c2b005e175c0ed805b0cde09c48408185079603da01ec12d031a077c02340218016006c010812c80630074186800f0012002c29791a527f60bec17f80a701e21a9c17280d3003600860c681df0041008e03080218016106c02381c101050056128802c801f002c010800f12520fcc344801503b200c401e801d04d6430c009808100160014043801f00ee02ac0958052802b008401e8023002202a40008021004600540058fa304fe)) (q (ReplayFast.packedGroup 3 0xc4c001800b0111001600380010012003c1c49371000204b409f8037000600140089376800f0024000812d001e002c00383d50cf21a041c48003000a11cc0068661027e4dc4569801187220d1a006c09300021dbc2a485470a8a00dc006800b04da0b6c8f480a50c6a121c189400f8012000409680c500850026003800107820024005800f0022026461b876f0d0219e42a285470a920c340bf834f04de4f7c1c38019068a01c49e18634802300140018347001f001c00083c10012002c296800f0722026461b876f0d0219e42a3861b062642dc17d80eb15a630c2007c00700020f04004800b0132167c000830d069d) (ReplayFast.packedGroup 0 0x2e00040ef800103ba0014004800f05ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29605 : (runProg 6 (evenMask 217) (s29605,get4 s29605 0) p29605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h72 h78 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7638,(R u1 Z3 1)⟩,⟨Z1163,(R (R Z4845 u8 8) u72 72),Z1163,Z1163⟩,⟨Z1913,Z5414,Z1913,Z1913⟩,⟨Z2787,Z6430,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4039 u8 8) u72 72) u124 124),Z7832,(R u1 Z206 1)⟩,⟨(R u26 Z1322 26),Z4927,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2097 u72 72),Z5565,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2892,Z6821,Z2892,Z2892⟩⟩,⟨⟨(R u16 Z732 16),Z4556,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1497 94),Z5030,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2306 45),Z5728,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3184 u30 30),(R Z7227 u74 74),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z1018,(R (R Z4747 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u94 Z1664 94),Z5264,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2555 113),Z5839,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3517,Z7448,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7679,(R u65 Z32 65)⟩,⟨Z1193,(R (R Z4861 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u70 Z1976 70),Z5477,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2827,Z6518,Z2827,Z2827⟩⟩,⟨⟨Z318,(R Z4116 u126 126),Z318,Z318⟩,⟨Z1390,Z4959,Z1390,Z1390⟩,⟨(R Z2202 u110 110),(R Z5585 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2965 26),(R Z7038 u74 74),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4612 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R Z5049 u126 126),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5752 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3264,(R Z7251 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1036,(R (R (R Z4781 u8 8) u72 72) u124 124),Z1036,Z1036⟩,⟨Z1771,(R Z5282 u124 124),Z1771,Z1771⟩,⟨Z2626,(R Z5863 u124 124),Z2626,Z2626⟩,⟨Z3591,Z7484,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7727,(R u1 Z91 1)⟩,⟨(R Z1226 u8 8),(R (R Z4877 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2029,(R Z5507 u124 124),Z2029,Z2029⟩,⟨Z2851,Z6709,Z2851,Z2851⟩⟩,⟨⟨(R u26 Z469 26),(R Z4308 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1416 26),Z4992,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2232 107),(R Z5677 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7115,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z967,(R Z4684 u124 124),Z967,Z967⟩,⟨Z1601,Z5210,Z1601,Z1601⟩,⟨(R u49 Z2490 49),(R Z5777 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3280,Z7398,Z3280,Z3280⟩⟩,⟨⟨Z1099,(R (R Z4799 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1837,Z5302,Z1837,Z1837⟩,⟨Z2673,(R Z6188 u74 74),Z2673,Z2673⟩,⟨Z3653,Z7566,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4006 u8 8) u72 72),Z7762,(R Z162 u8 8)⟩,⟨(R u26 Z1258 26),(R (R Z4893 u8 8) u72 72),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2055,(R Z5540 u126 126),Z2055,Z2055⟩,⟨Z2873,Z6782,Z2873,Z2873⟩⟩,⟨⟨Z565,Z4494,Z565,Z565⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨(R u43 Z2248 43),Z5704,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3111 45),(R Z7197 u74 74),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z996,(R (R Z4722 u124 124) u126 126),Z996,Z996⟩,⟨Z1618,Z5247,Z1618,Z1618⟩,⟨(R u113 Z2520 113),(R Z5804 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3339,Z7423,Z3339,Z3339⟩⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (R Z4817 u8 8) u72 72),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z1873,Z5368,Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z6312,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3710,Z7608,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7642,(R u65 Z20 65)⟩,⟨Z1177,(R (R Z4849 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u109 Z1931 109),Z5426,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,Z6444,Z2797,Z2797⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4046 u8 8) u72 72),Z7848,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u26 Z1330 26) u30 30),Z4932,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R Z2101 u72 72),Z5573,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2928 113),Z6837,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4568,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1510,Z5035,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R Z5740 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(R Z7234 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z1023,(R (R Z4768 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5268,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2574,(R Z5851 u124 124),Z2574,Z2574⟩,⟨Z3550,Z7452,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7685,(R u1 Z39 1)⟩,⟨Z1198,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1198,Z1198⟩,⟨(R u70 Z1988 70),Z5484,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2833,Z6552,Z2833,Z2833⟩⟩,⟨⟨Z342,(R Z4242 u124 124),Z342,Z342⟩,⟨Z1397,Z4967,Z1397,Z1397⟩,⟨(R u43 Z2211 43),Z5658,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7070,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z906,Z4626,Z906,Z906⟩,⟨Z1582,Z5053,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5759 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3268,(R Z7267 u74 74),Z3268,Z3268⟩⟩,⟨⟨Z1041,(R (R Z4785 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1778,Z5287,Z1778,Z1778⟩,⟨Z2646,(R Z5867 u124 124),Z2646,Z2646⟩,⟨Z3613,Z7499,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,Z7743,(R u65 Z116 65)⟩,⟨Z1234,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1234,Z1234⟩,⟨Z2038,Z5526,Z2038,Z2038⟩,⟨Z2858,Z6735,Z2858,Z2858⟩⟩,⟨⟨(R u43 Z519 43),(R Z4364 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1422,(R Z4999 u124 124),Z1422,Z1422⟩,⟨(R u107 Z2236 107),Z5688,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3047 u124 124),Z7150,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z983,Z4692,Z983,Z983⟩,⟨Z1605,Z5218,Z1605,Z1605⟩,⟨(R u113 Z2508 113),(R Z5781 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3284,Z7406,Z3284,Z3284⟩⟩,⟨⟨(R u70 Z1124 70),(R (R Z4804 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1849,(R Z5307 u124 124),Z1849,Z1849⟩,⟨(R Z2679 u124 124),(R Z6220 u74 74),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3668,Z7576,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4016 u8 8) u72 72),Z7768,(R Z167 u8 8)⟩,⟨(R Z1301 u90 90),(R (R Z4897 u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2063,(R Z5548 u124 124),Z2063,Z2063⟩,⟨Z2877,Z6792,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),(R Z4502 u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5018 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),Z5708,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),(R Z7204 u74 74),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1000,(R (R Z4734 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1622,Z5251,Z1622,Z1622⟩,⟨(R u49 Z2524 49),(R Z5811 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z7430,Z3432,Z3432⟩⟩,⟨⟨Z1151,(R (R Z4821 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1880,Z5382,Z1880,Z1880⟩,⟨Z2736,Z6344,Z2736,Z2736⟩,⟨Z3716,Z7616,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7648,(R u65 Z24 65)⟩,⟨Z1181,(R (R Z4853 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1949,(R Z5451 u124 124),Z1949,Z1949⟩,⟨Z2815,Z6462,Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4084,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1371,Z4936,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5577,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z787 16),(R Z4578 u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 (R u78 Z1559 78) 94),Z5041,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u109 Z2325 109),(R Z5744 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,(R Z7238 u74 74),Z3244,Z3244⟩⟩,⟨⟨Z1028,(R (R Z4773 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5273,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5855 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3569,Z7469,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3874,Z7692,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1203,(R (R Z4869 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2017,Z5495,Z2017,Z2017⟩,⟨Z2837,Z6564,Z2837,Z2837⟩⟩,⟨⟨Z346,Z4266,Z346,Z346⟩,⟨Z1408,Z4972,Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z5666,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3002 43),Z7094,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z932,(R Z4640 u124 124),Z932,Z932⟩,⟨Z1586,Z5197,Z1586,Z1586⟩,⟨Z2435,Z5764,Z2435,Z2435⟩,⟨Z3272,(R Z7282 u74 74),Z3272,Z3272⟩⟩,⟨⟨Z1065,(R (R Z4791 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1782,Z5292,Z1782,Z1782⟩,⟨Z2651,(R Z5871 u126 126),Z2651,Z2651⟩,⟨Z3617,Z7507,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3984 u8 8) u72 72),Z7753,(R u65 Z127 65)⟩,⟨Z1245,(R (R Z4885 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2046,Z5531,Z2046,Z2046⟩,⟨Z2865,(R Z6751 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R u107 Z545 107),Z4402,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1426 26),Z5003,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2240 107),(R Z5695 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3073,(R Z7188 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z988,(R Z4700 u124 124),Z988,Z988⟩,⟨Z1610,Z5223,Z1610,Z1610⟩,⟨(R u113 Z2512 113),Z5785,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3310,Z7411,Z3310,Z3310⟩⟩,⟨⟨(R u94 Z1130 94),(R (R Z4808 u8 8) u72 72),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1858,(R Z5311 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R Z6232 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3677,Z7583,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4030 u8 8) u72 72),Z7812,Z182⟩,⟨Z1306,(R (R (R (R Z4901 u8 8) u72 72) u124 124) u126 126),Z1306,Z1306⟩,⟨Z2077,Z5555,Z2077,Z2077⟩,⟨Z2883,Z6805,Z2883,Z2883⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4524,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1480,Z5022,Z1480,Z1480⟩,⟨(R u107 Z2275 107),Z5713,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),(R Z7216 u74 74),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1004,(R (R Z4739 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u16 Z1635 16),(R Z5255 u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2529 49),(R Z5825 u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7436,Z3460,Z3460⟩⟩,⟨⟨Z1155,(R (R Z4825 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1886,(R Z5395 u126 126),Z1886,Z1886⟩,⟨Z2754,Z6356,Z2754,Z2754⟩,⟨Z3733,Z7625,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,Z7662,(R u65 Z28 65)⟩,⟨Z1187,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1187,Z1187⟩,⟨(R Z1967 u6 6),Z5459,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2820,Z6487,Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4109 u124 124),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1385,(R Z4950 u126 126),Z1385,Z1385⟩,⟨Z2176,(R Z5581 u124 124),Z2176,Z2176⟩,⟨(R u26 Z2959 26),Z6876,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1574,(R Z5045 u126 126),Z1574,Z1574⟩,⟨(R u45 Z2332 45),(R Z5748 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,(R Z7246 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z1032,(R (R Z4777 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1746,Z5277,Z1746,Z1746⟩,⟨(R u113 Z2613 113),Z5859,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,Z7478,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3878,Z7710,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1212,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1212,Z1212⟩,⟨Z2022,Z5502,Z2022,Z2022⟩,⟨Z2841,Z6693,Z2841,Z2841⟩⟩,⟨⟨(R Z350 u72 72),Z4300,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1412,(R Z4976 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2227 107),Z5671,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3015 43),Z7107,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z941,Z4676,Z941,Z941⟩,⟨Z1590,Z5202,Z1590,Z1590⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5771 u124 124),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3276,(R Z7287 u74 74),Z3276,Z3276⟩⟩,⟨⟨Z1093,(R (R Z4795 u8 8) u72 72),Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z5298,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2661,(R Z6174 u74 74),Z2661,Z2661⟩,⟨Z3633,Z7526,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4001 u8 8) u72 72),Z7758,Z141⟩,⟨(R Z1252 u72 72),(R (R Z4889 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2050,Z5536,Z2050,Z2050⟩,⟨Z2869,(R Z6762 u74 74),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z554 107),Z4476,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5007,Z1431,Z1431⟩,⟨(R u43 Z2244 43),(R Z5699 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3077,(R Z7192 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z992,(R Z4712 u124 124),Z992,Z992⟩,⟨Z1614,Z5229,Z1614,Z1614⟩,⟨(R u113 Z2516 113),Z5792,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u126 126),Z7418,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R (R Z4812 u8 8) u72 72),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z1864,Z5329,Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z6304,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3684,Z7590,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4035 u8 8) u72 72),Z7817,(R Z190 u72 72)⟩,⟨(R u26 Z1315 26),Z4922,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2083,Z5560,Z2083,Z2083⟩,⟨Z2888,Z6815,Z2888,Z2888⟩⟩,⟨⟨(R Z616 u80 80),Z4540,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1490 u30 30),(R Z5026 u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2298 45),Z5719,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u30 30),(R Z7222 u74 74),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z1008,(R (R Z4743 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u94 Z1655 94),Z5259,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2551 113),Z5831,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7443,Z3495,Z3495⟩⟩,⟨⟨Z1159,(R (R Z4841 u8 8) u72 72),Z1159,Z1159⟩,⟨Z1890,(R Z5410 u126 126),Z1890,Z1890⟩,⟨(R Z2782 u126 126),Z6406,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3756,Z7630,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z7639,(R u1 Z8 1)⟩,⟨Z1164,(R (R (R Z4846 u8 8) u72 72) u124 124),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R (R Z5415 u124 124) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2793,Z6434,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4040 u8 8) u72 72) u124 124),Z7833,(R u1 Z207 1)⟩,⟨(R u26 Z1323 26),Z4928,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2098 u72 72),Z5566,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u49 Z2902 49),Z6824,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,Z4558,Z750,Z750⟩,⟨(R u94 Z1499 94),Z5032,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2307 45),(R Z5729 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,(R Z7228 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1020,(R (R (R Z4748 u8 8) u72 72) u124 124),Z1020,Z1020⟩,⟨(R u94 Z1666 94),(R Z5265 u124 124),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u113 Z2556 113),(R Z5841 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3525,Z7449,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7680,(R u65 Z34 65)⟩,⟨Z1195,(R (R Z4862 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u70 Z1979 70),(R Z5478 u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2828,Z6526,Z2828,Z2828⟩⟩,⟨⟨Z320,Z4220,Z320,Z320⟩,⟨Z1391,Z4962,Z1391,Z1391⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z5586 u126 126),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7040 u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4614 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,Z5050,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5753,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3265,(R Z7253 u74 74),Z3265,Z3265⟩⟩,⟨⟨Z1037,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1037,Z1037⟩,⟨Z1772,(R Z5283 u126 126),Z1772,Z1772⟩,⟨Z2628,(R Z5864 u126 126),Z2628,Z2628⟩,⟨Z3593,Z7485,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,Z7728,(R u1 Z100 1)⟩,⟨Z1228,(R (R Z4878 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2032,Z5521,Z2032,Z2032⟩,⟨Z2852,Z6710,Z2852,Z2852⟩⟩,⟨⟨(R u26 Z475 26),Z4310,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1417 26),Z4996,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2233 107),Z5679,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7116,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z968,(R Z4686 u126 126),Z968,Z968⟩,⟨Z1602,Z5214,Z1602,Z1602⟩,⟨(R u49 Z2505 49),Z5778,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3281,Z7399,Z3281,Z3281⟩⟩,⟨⟨Z1102,(R (R Z4801 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1840,(R Z5304 u124 124),Z1840,Z1840⟩,⟨(R Z2675 u124 124),(R Z6194 u74 74),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3654,Z7567,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4008 u8 8) u72 72),Z7763,(R Z164 u8 8)⟩,⟨(R u26 Z1260 26),(R (R Z4894 u8 8) u72 72),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2057,Z5541,Z2057,Z2057⟩,⟨Z2874,Z6783,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z576 16),Z4496,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1456,Z5013,Z1456,Z1456⟩,⟨(R u43 Z2250 43),(R (R Z5705 u124 124) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3113 45),(R Z7198 u74 74),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z997,(R (R Z4724 u124 124) u126 126),Z997,Z997⟩,⟨Z1619,Z5248,Z1619,Z1619⟩,⟨(R u113 Z2521 113),(R Z5805 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,Z7424,Z3351,Z3351⟩⟩,⟨⟨Z1148,(R (R Z4818 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1875,Z5372,Z1875,Z1875⟩,⟨(R u113 Z2726 113),Z6332,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3712,Z7610,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,Z7644,(R u65 Z21 65)⟩,⟨Z1178,(R (R Z4850 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1939,Z5446,Z1939,Z1939⟩,⟨Z2802,Z6448,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4048 u8 8) u72 72),Z7849,(R u65 Z232 65)⟩,⟨(R (R u26 Z1333 26) u30 30),Z4933,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5574 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z6838,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u77 77),Z4572,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1518 u77 77),Z5036,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u109 Z2319 109),(R Z5741 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3236,(R Z7235 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z1024,(R (R Z4769 u8 8) u72 72),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5269,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5852 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,Z7464,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7687,(R u1 Z43 1)⟩,⟨Z1199,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1199,Z1199⟩,⟨(R Z1990 u110 110),(R Z5485 u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2834,Z6556,Z2834,Z2834⟩⟩,⟨⟨Z343,(R Z4246 u126 126),Z343,Z343⟩,⟨Z1398,Z4968,Z1398,Z1398⟩,⟨(R u43 Z2213 43),(R Z5660 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7076,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z922,Z4628,Z922,Z922⟩,⟨Z1583,(R (R Z5054 u124 124) u126 126),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5760,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3269,(R Z7270 u74 74),Z3269,Z3269⟩⟩,⟨⟨Z1042,(R (R Z4788 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1779,Z5288,Z1779,Z1779⟩,⟨Z2647,(R Z5868 u126 126),Z2647,Z2647⟩,⟨Z3614,Z7500,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3974 u8 8) u72 72),Z7744,(R u65 Z117 65)⟩,⟨Z1236,(R (R Z4882 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z522 43),Z4376,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1423,(R Z5000 u126 126),Z1423,Z1423⟩,⟨(R u107 Z2237 107),(R Z5690 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3057,Z7165,Z3057,Z3057⟩⟩,⟨⟨Z984,Z4694,Z984,Z984⟩,⟨Z1606,(R Z5219 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z5782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3298,Z7407,Z3298,Z3298⟩⟩,⟨⟨(R u94 Z1126 94),(R (R Z4805 u8 8) u72 72),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1850,(R Z5308 u126 126),Z1850,Z1850⟩,⟨(R Z2680 u124 124),(R Z6227 u74 74),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3671,Z7577,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4020 u8 8) u72 72),Z7808,Z175⟩,⟨(R Z1302 u90 90),(R (R (R Z4898 u8 8) u72 72) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2066,(R Z5549 u126 126),Z2066,Z2066⟩,⟨Z2879,Z6794,Z2879,Z2879⟩⟩,⟨⟨Z589,(R Z4506 u126 126),Z589,Z589⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5019 u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),Z5709,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),(R Z7213 u74 74),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1001,(R (R Z4735 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1623,Z5252,Z1623,Z1623⟩,⟨(R u49 Z2525 49),(R Z5812 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,Z7432,Z3433,Z3433⟩⟩,⟨⟨Z1152,(R (R Z4822 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1882,Z5385,Z1882,Z1882⟩,⟨Z2748,Z6346,Z2748,Z2748⟩,⟨Z3719,Z7617,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7649,(R u65 Z25 65)⟩,⟨Z1182,(R (R Z4854 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1955,Z5453,Z1955,Z1955⟩,⟨Z2817,Z6476,Z2817,Z2817⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4088,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1381,Z4942,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5578 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2952,Z6847,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z796 16),(R Z4580 u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),Z5042,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5745 u126 126),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3246,(R Z7240 u74 74),Z3246,Z3246⟩⟩,⟨⟨Z1029,(R (R Z4774 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1731,(R Z5274 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2603 113),Z5856,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3570,Z7472,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,Z7693,(R u65 Z64 65)⟩,⟨Z1205,(R (R Z4870 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2018,(R Z5496 u124 124),Z2018,Z2018⟩,⟨Z2838,Z6568,Z2838,Z2838⟩⟩,⟨⟨(R Z347 u72 72),Z4270,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,Z4973,Z1409,Z1409⟩,⟨(R u43 Z2224 43),Z5667,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z7095,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4642 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1587,Z5198,Z1587,Z1587⟩,⟨(R u16 Z2455 16),(R Z5765 u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3273,(R Z7283 u74 74),Z3273,Z3273⟩⟩,⟨⟨Z1089,(R (R Z4792 u8 8) u72 72),Z1089,Z1089⟩,⟨Z1784,Z5293,Z1784,Z1784⟩,⟨Z2652,(R (R Z5872 u124 124) u126 126),Z2652,Z2652⟩,⟨Z3618,Z7510,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3986 u8 8) u72 72),Z7754,(R u65 Z128 65)⟩,⟨(R Z1248 u72 72),(R (R (R Z4886 u8 8) u72 72) u124 124),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2047,Z5533,Z2047,Z2047⟩,⟨Z2866,(R Z6753 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u107 Z547 107),Z4406,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1427 26),Z5004,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),(R Z5696 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3074,(R Z7189 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z989,(R Z4702 u126 126),Z989,Z989⟩,⟨Z1611,Z5224,Z1611,Z1611⟩,⟨(R u113 Z2513 113),(R (R Z5786 u124 124) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7412,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1131 70),(R (R Z4809 u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1859,(R Z5312 u126 126),Z1859,Z1859⟩,⟨(R u49 Z2700 49),Z6296,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3680,Z7584,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4031 u8 8) u72 72),Z7813,Z187⟩,⟨(R u26 Z1309 26),(R (R (R Z4902 u8 8) u72 72) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,(R Z5556 u124 124),Z2078,Z2078⟩,⟨Z2884,Z6806,Z2884,Z2884⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4532,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R Z1487 u30 30),Z5023,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2277 107),(R Z5714 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3153 u126 126),(R Z7217 u74 74),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1005,(R (R Z4740 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1647 u30 30),(R Z5256 u126 126),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u49 Z2532 49),(R Z5826 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z7438,Z3464,Z3464⟩⟩,⟨⟨Z1156,(R (R Z4838 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1887,(R Z5405 u124 124),Z1887,Z1887⟩,⟨Z2763,Z6364,Z2763,Z2763⟩,⟨Z3735,Z7626,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,Z7663,(R u65 Z29 65)⟩,⟨Z1188,(R (R Z4858 u8 8) u72 72),Z1188,Z1188⟩,⟨(R Z1969 u6 6),Z5460,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2821,Z6488,Z2821,Z2821⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4110 u124 124),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1387,Z4955,Z1387,Z1387⟩,⟨Z2177,(R Z5582 u126 126),Z2177,Z2177⟩,⟨(R u26 Z2962 26),Z6877,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,Z5046,Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z5749,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7247 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1033,(R (R Z4778 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1754,Z5278,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z5860 u124 124) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3578,Z7479,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7721,(R u65 Z71 65)⟩,⟨Z1214,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1214,Z1214⟩,⟨Z2025,(R Z5503 u124 124),Z2025,Z2025⟩,⟨Z2844,Z6694,Z2844,Z2844⟩⟩,⟨⟨(R Z351 u72 72),(R Z4302 u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1413,(R Z4977 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2228 107),Z5674,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z7110,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z954,Z4680,Z954,Z954⟩,⟨Z1591,Z5204,Z1591,Z1591⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z5772 u126 126),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3277,(R Z7288 u74 74),Z3277,Z3277⟩⟩,⟨⟨Z1094,(R (R (R Z4796 u8 8) u72 72) u124 124),Z1094,Z1094⟩,⟨(R u107 Z1827 107),Z5299,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2666,(R Z6176 u74 74),Z2666,Z2666⟩,⟨Z3639,Z7530,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4002 u8 8) u72 72),Z7759,Z150⟩,⟨(R Z1253 u72 72),(R (R Z4890 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2051,Z5537,Z2051,Z2051⟩,⟨Z2870,(R Z6763 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z556 107),Z4480,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,Z5008,Z1432,Z1432⟩,⟨(R u43 Z2245 43),(R Z5700 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3078,(R Z7194 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z993,(R Z4714 u126 126),Z993,Z993⟩,⟨Z1615,Z5230,Z1615,Z1615⟩,⟨(R u113 Z2517 113),(R Z5794 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7419,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z4814 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1867,Z5339,Z1867,Z1867⟩,⟨(R u113 Z2718 113),Z6306,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3690,Z7593,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4036 u8 8) u72 72),Z7823,Z191⟩,⟨(R u26 Z1316 26),Z4923,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2086,Z5561,Z2086,Z2086⟩,⟨Z2889,Z6816,Z2889,Z2889⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z4548 u126 126),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u94 Z1493 94),(R Z5027 u126 126),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2299 45),Z5721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u30 30),(R Z7223 u74 74),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z1009,(R (R Z4744 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1658,Z5260,Z1658,Z1658⟩,⟨(R u113 Z2552 113),(R Z5833 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,Z7445,Z3498,Z3498⟩⟩,⟨⟨Z1160,(R (R Z4842 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u45 Z1892 45),Z5411,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2784 u126 126),Z6410,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3758,Z7632,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7640,(R u1 Z18 1)⟩,⟨Z1175,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1175,Z1175⟩,⟨(R u109 Z1924 109),(R Z5416 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2795,Z6438,Z2795,Z2795⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4042 u8 8) u72 72) u126 126),Z7842,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1327 26),Z4929,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2099 u72 72),(R Z5569 u124 124),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2921 113),Z6827,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4560,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u94 Z1501 94),(R Z5033 u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2309 45),(R Z5730 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3232,(R Z7230 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z1021,(R (R (R Z4749 u8 8) u72 72) u126 126),Z1021,Z1021⟩,⟨Z1669,(R Z5266 u126 126),Z1669,Z1669⟩,⟨(R u113 Z2557 113),Z5842,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,Z7450,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z7683,(R u1 Z37 1)⟩,⟨Z1196,(R (R Z4863 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u70 Z1982 70),(R Z5479 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2830,Z6530,Z2830,Z2830⟩⟩,⟨⟨Z340,Z4236,Z340,Z340⟩,⟨Z1392,(R Z4963 u124 124),Z1392,Z1392⟩,⟨(R (R Z2204 u74 74) u110 110),Z5653,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7041 u74 74),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4616 u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1580,(R Z5051 u124 124),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5755,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3266,(R Z7255 u74 74),Z3266,Z3266⟩⟩,⟨⟨Z1039,(R (R Z4783 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1774,Z5284,Z1774,Z1774⟩,⟨Z2633,Z5865,Z2633,Z2633⟩,⟨Z3595,Z7488,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z7729,(R u1 Z104 1)⟩,⟨Z1231,(R (R Z4879 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2034,Z5524,Z2034,Z2034⟩,⟨Z2853,Z6712,Z2853,Z2853⟩⟩,⟨⟨(R u26 Z479 26),Z4340,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1419,Z4997,Z1419,Z1419⟩,⟨(R u107 Z2234 107),(R Z5684 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7135,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z979,(R Z4688 u126 126),Z979,Z979⟩,⟨Z1603,Z5215,Z1603,Z1603⟩,⟨(R u113 Z2506 113),Z5779,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3282,Z7400,Z3282,Z3282⟩⟩,⟨⟨Z1108,(R (R Z4802 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1841,(R Z5305 u126 126),Z1841,Z1841⟩,⟨(R Z2676 u124 124),(R Z6196 u74 74),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3656,Z7568,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4010 u8 8) u72 72),Z7764,Z165⟩,⟨(R u26 Z1261 26),(R (R (R Z4895 u8 8) u72 72) u124 124),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2060,Z5542,Z2060,Z2060⟩,⟨Z2875,Z6788,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z577 16),Z4498,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5015,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R Z5706 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3115 45),(R Z7200 u74 74),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z998,(R Z4728 u124 124),Z998,Z998⟩,⟨Z1620,Z5249,Z1620,Z1620⟩,⟨Z2522,Z5806,Z2522,Z2522⟩,⟨Z3357,Z7426,Z3357,Z3357⟩⟩,⟨⟨Z1149,(R (R Z4819 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1876,Z5374,Z1876,Z1876⟩,⟨Z2731,Z6336,Z2731,Z2731⟩,⟨Z3713,Z7611,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7646,(R u65 Z22 65)⟩,⟨Z1179,(R (R Z4851 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1943,Z5447,Z1943,Z1943⟩,⟨Z2805,Z6450,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z233 65),Z4076,Z7851,(R u65 Z233 65)⟩,⟨Z1360,(R Z4934 u124 124),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5575 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),Z6843,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z783 16),Z4574,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 (R u78 Z1548 78) 94),Z5038,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3239,(R Z7236 u74 74),Z3239,Z3239⟩⟩,⟨⟨Z1026,(R (R Z4770 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),Z5853,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,Z7466,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7689,(R u1 Z44 1)⟩,⟨Z1201,(R (R Z4867 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1996,Z5487,Z1996,Z1996⟩,⟨Z2835,Z6562,Z2835,Z2835⟩⟩,⟨⟨Z344,(R Z4248 u126 126),Z344,Z344⟩,⟨Z1399,Z4969,Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z5662,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7077,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4632,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1584,(R Z5055 u124 124),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5762,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3270,(R Z7271 u74 74),Z3270,Z3270⟩⟩,⟨⟨Z1044,(R (R Z4789 u8 8) u72 72),Z1044,Z1044⟩,⟨Z1780,(R Z5289 u124 124),Z1780,Z1780⟩,⟨Z2648,(R (R Z5869 u124 124) u126 126),Z2648,Z2648⟩,⟨Z3615,Z7501,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u8 8) u72 72),Z7746,(R u65 Z118 65)⟩,⟨Z1240,(R (R Z4883 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2043,(R Z5529 u124 124),Z2043,Z2043⟩,⟨Z2861,Z6740,Z2861,Z2861⟩⟩,⟨⟨(R u43 Z531 43),Z4378,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1424 26),Z5001,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2238 107),Z5693,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,Z7168,Z3063,Z3063⟩⟩,⟨⟨Z985,Z4696,Z985,Z985⟩,⟨Z1607,(R Z5220 u126 126),Z1607,Z1607⟩,⟨(R u113 Z2510 113),(R Z5783 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3299,Z7409,Z3299,Z3299⟩⟩,⟨⟨Z1128,(R (R Z4806 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1853,Z5309,Z1853,Z1853⟩,⟨(R u49 Z2687 49),(R Z6228 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3672,Z7578,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4024 u8 8) u72 72),Z7809,Z177⟩,⟨(R Z1304 u90 90),(R (R (R Z4899 u8 8) u72 72) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2075 u8 8),Z5551,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2880,Z6796,Z2880,Z2880⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨Z1466,Z5020,Z1466,Z1466⟩,⟨(R u107 Z2272 107),Z5711,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3147 109),(R Z7214 u74 74),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1002,(R (R Z4736 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1625,Z5253,Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R (R Z5814 u124 124) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3436,Z7433,Z3436,Z3436⟩⟩,⟨⟨Z1153,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1153,Z1153⟩,⟨Z1884,Z5391,Z1884,Z1884⟩,⟨Z2749,Z6348,Z2749,Z2749⟩,⟨Z3722,Z7621,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,Z7650,(R u65 Z26 65)⟩,⟨Z1183,(R (R Z4855 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1964,Z5456,Z1964,Z1964⟩,⟨Z2818,Z6485,Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4104,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1382,Z4946,Z1382,Z1382⟩,⟨Z2155,(R Z5579 u126 126),Z2155,Z2155⟩,⟨(R u26 Z2953 26),Z6861,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4584 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,Z5043,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5746,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3252,(R Z7242 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1030,(R (R Z4775 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1742,(R Z5275 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z5857 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,Z7473,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,Z7695,(R u65 Z65 65)⟩,⟨Z1206,(R (R Z4871 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2020,Z5498,Z2020,Z2020⟩,⟨Z2839,Z6622,Z2839,Z2839⟩⟩,⟨⟨(R Z348 u72 72),Z4280,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨(R u43 Z2225 43),Z5668,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3007 43),Z7096,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4644 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1588,Z5199,Z1588,Z1588⟩,⟨Z2456,(R Z5766 u126 126),Z2456,Z2456⟩,⟨Z3274,(R Z7284 u74 74),Z3274,Z3274⟩⟩,⟨⟨Z1090,(R (R Z4793 u8 8) u72 72),Z1090,Z1090⟩,⟨(R u43 Z1789 43),Z5294,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2653,Z5978,Z2653,Z2653⟩,⟨Z3619,Z7514,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3992 u8 8) u72 72),Z7755,(R u65 Z130 65)⟩,⟨(R Z1250 u72 72),(R (R (R Z4887 u8 8) u72 72) u126 126),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2048,Z5534,Z2048,Z2048⟩,⟨Z2867,(R Z6754 u74 74),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),Z4407,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1428 26),Z5005,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2242,Z5697,Z2242,Z2242⟩,⟨Z3075,(R Z7190 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z990,(R Z4704 u126 126),Z990,Z990⟩,⟨Z1612,Z5225,Z1612,Z1612⟩,⟨(R u113 Z2514 113),(R Z5787 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7413,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u94 Z1132 94),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1862,(R Z5324 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z6298,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3682,Z7586,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4032 u8 8) u72 72),Z7814,(R Z188 u72 72)⟩,⟨(R u26 Z1310 26),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2080,(R Z5557 u126 126),Z2080,Z2080⟩,⟨Z2886,Z6810,Z2886,Z2886⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4534,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R Z1488 u30 30),Z5024,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R Z2294 u124 124),Z5716,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3169,(R Z7219 u74 74),Z3169,Z3169⟩⟩,⟨⟨Z1006,(R (R Z4741 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u94 Z1652 94),Z5257,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2549 113),Z5828,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,Z7440,Z3465,Z3465⟩⟩,⟨⟨Z1157,(R (R Z4839 u8 8) u72 72),Z1157,Z1157⟩,⟨Z1888,Z5408,Z1888,Z1888⟩,⟨Z2772,Z6384,Z2772,Z2772⟩,⟨Z3737,Z7628,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,Z7664,(R u65 Z30 65)⟩,⟨Z1189,(R (R Z4859 u8 8) u72 72),Z1189,Z1189⟩,⟨(R u70 Z1973 70),(R Z5461 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2822,Z6490,Z2822,Z2822⟩⟩,⟨⟨Z300,(R Z4111 u124 124),Z300,Z300⟩,⟨Z1388,Z4957,Z1388,Z1388⟩,⟨Z2178,Z5583,Z2178,Z2178⟩,⟨Z2963,Z6879,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1576,Z5047,Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R (R Z5750 u124 124) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3262,(R Z7249 u74 74),Z3262,Z3262⟩⟩,⟨⟨Z1034,(R (R Z4779 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1755,Z5280,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z5861 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3579,Z7481,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7723,Z88⟩,⟨Z1216,(R (R Z4875 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2026,(R Z5504 u126 126),Z2026,Z2026⟩,⟨Z2847,Z6695,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),(R Z4304 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1414 26),Z4978,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2229 107),Z5675,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3019 43),Z7113,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z959,(R Z4682 u124 124),Z959,Z959⟩,⟨Z1592,(R Z5205 u124 124),Z1592,Z1592⟩,⟨(R (R Z2485 u80 80) u110 110),Z5774,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3278,(R Z7289 u74 74),Z3278,Z3278⟩⟩,⟨⟨Z1095,(R (R (R Z4797 u8 8) u72 72) u126 126),Z1095,Z1095⟩,⟨(R u107 Z1828 107),(R Z5300 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2667,(R Z6182 u74 74),Z2667,Z2667⟩,⟨Z3641,Z7544,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4003 u8 8) u72 72),Z7760,Z156⟩,⟨Z1254,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1254,Z1254⟩,⟨Z2052,Z5538,Z2052,Z2052⟩,⟨Z2871,Z6779,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z557 107),Z4482,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1444,(R Z5009 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2246 43),Z5701,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R Z7195 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z994,(R Z4716 u126 126),Z994,Z994⟩,⟨Z1616,(R Z5232 u124 124),Z1616,Z1616⟩,⟨(R u113 Z2518 113),Z5798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z4815 u8 8) u72 72),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z1869,Z5352,Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z6308,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3707,Z7595,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4037 u8 8) u72 72) u124 124),Z7825,(R Z192 u72 72)⟩,⟨(R u26 Z1317 26),Z4925,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2089,Z5562,Z2089,Z2089⟩,⟨Z2890,Z6817,Z2890,Z2890⟩⟩,⟨⟨(R u45 Z634 45),Z4552,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1494 94),Z5028,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2300 45),(R Z5723 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3182 u30 30),(R Z7225 u74 74),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z1016,(R (R Z4745 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1660,Z5262,Z1660,Z1660⟩,⟨(R u113 Z2553 113),(R (R Z5835 u124 124) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,Z7446,Z3500,Z3500⟩⟩,⟨⟨Z1161,(R (R Z4843 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u45 Z1904 45),(R Z5412 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2785 u126 126),Z6422,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3759,Z7633,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7641,(R u65 Z19 65)⟩,⟨Z1176,(R (R Z4848 u8 8) u72 72),Z1176,Z1176⟩,⟨(R u109 Z1930 109),(R Z5417 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2796,Z6442,Z2796,Z2796⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4044 u8 8) u72 72) u126 126),Z7844,(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u26 Z1329 26) u30 30),Z4931,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R Z2100 u72 72),Z5572,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2924 113),Z6828,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4566,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1503,(R Z5034 u126 126),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z5739,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3234,(R Z7233 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1022,(R (R Z4750 u8 8) u72 72),Z1022,Z1022⟩,⟨(R Z1676 u80 80),Z5267,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z5850 u124 124) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,Z7451,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7684,(R u1 Z38 1)⟩,⟨Z1197,(R (R Z4864 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u70 Z1985 70),Z5483,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2831,Z6532,Z2831,Z2831⟩⟩,⟨⟨Z341,Z4240,Z341,Z341⟩,⟨Z1395,Z4965,Z1395,Z1395⟩,⟨(R (R Z2206 u74 74) u110 110),Z5657,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7068,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z900 26),Z4620,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1581,(R Z5052 u126 126),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5758 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3267,(R Z7256 u74 74),Z3267,Z3267⟩⟩,⟨⟨Z1040,(R (R Z4784 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1775,Z5286,Z1775,Z1775⟩,⟨Z2645,(R (R Z5866 u124 124) u126 126),Z2645,Z2645⟩,⟨Z3596,Z7490,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,Z7732,(R u65 Z115 65)⟩,⟨Z1232,(R (R (R Z4880 u8 8) u72 72) u124 124),Z1232,Z1232⟩,⟨Z2035,Z5525,Z2035,Z2035⟩,⟨Z2856,Z6733,Z2856,Z2856⟩⟩,⟨⟨Z512,Z4356,Z512,Z512⟩,⟨Z1420,Z4998,Z1420,Z1420⟩,⟨(R u107 Z2235 107),(R Z5685 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7136,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z982,Z4690,Z982,Z982⟩,⟨Z1604,Z5216,Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R Z5780 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3283,Z7401,Z3283,Z3283⟩⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(R (R Z4803 u8 8) u72 72),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R Z6218 u74 74),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3658,Z7570,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4012 u8 8) u72 72),Z7765,(R Z166 u8 8)⟩,⟨Z1293,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1293,Z1293⟩,⟨Z2061,Z5546,Z2061,Z2061⟩,⟨Z2876,Z6791,Z2876,Z2876⟩⟩,⟨⟨Z579,Z4500,Z579,Z579⟩,⟨(R (R Z1462 u90 90) u124 124),Z5016,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z5707 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3121 45),(R Z7201 u74 74),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z999,(R Z4732 u126 126),Z999,Z999⟩,⟨Z1621,Z5250,Z1621,Z1621⟩,⟨(R u49 Z2523 49),(R Z5809 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z7429,Z3359,Z3359⟩⟩,⟨⟨Z1150,(R (R Z4820 u8 8) u72 72),Z1150,Z1150⟩,⟨Z1879,(R Z5379 u124 124),Z1879,Z1879⟩,⟨Z2734,Z6342,Z2734,Z2734⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,Z7647,(R u65 Z23 65)⟩,⟨Z1180,(R (R Z4852 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1944,Z5449,Z1944,Z1944⟩,⟨Z2807,Z6456,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z239 65),Z4080,Z7852,(R u65 Z239 65)⟩,⟨Z1362,(R Z4935 u126 126),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5576,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,Z6844,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z784 16),Z4576,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R Z5040 u126 126),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u109 Z2323 109),Z5743,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3241,(R Z7237 u74 74),Z3241,Z3241⟩⟩,⟨⟨Z1027,(R (R Z4772 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5271,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2591 49),(R Z5854 u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,Z7467,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7691,(R u1 Z45 1)⟩,⟨Z1202,(R (R Z4868 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2006,(R Z5491 u124 124),Z2006,Z2006⟩,⟨Z2836,Z6563,Z2836,Z2836⟩⟩,⟨⟨Z345,Z4258,Z345,Z345⟩,⟨Z1407,Z4971,Z1407,Z1407⟩,⟨(R u43 Z2217 43),Z5664,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,Z7081,Z2999,Z2999⟩⟩,⟨⟨(R Z931 u90 90),Z4636,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1585,(R Z5056 u126 126),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5763,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3271,(R Z7281 u74 74),Z3271,Z3271⟩⟩,⟨⟨Z1064,(R (R Z4790 u8 8) u72 72),Z1064,Z1064⟩,⟨Z1781,(R Z5290 u126 126),Z1781,Z1781⟩,⟨Z2650,(R Z5870 u124 124),Z2650,Z2650⟩,⟨Z3616,Z7502,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3982 u8 8) u72 72),Z7752,(R u65 Z126 65)⟩,⟨Z1242,(R (R Z4884 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2044,(R Z5530 u126 126),Z2044,Z2044⟩,⟨Z2864,(R Z6749 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u107 Z542 107),Z4384,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1425 26),Z5002,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2239 107),Z5694,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,Z7172,Z3067,Z3067⟩⟩,⟨⟨Z986,(R Z4698 u124 124),Z986,Z986⟩,⟨Z1608,Z5221,Z1608,Z1608⟩,⟨(R u113 Z2511 113),(R Z5784 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3300,Z7410,Z3300,Z3300⟩⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (R Z4807 u8 8) u72 72),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z1856,(R (R Z5310 u124 124) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R Z6230 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3675,Z7580,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4029 u8 8) u72 72),Z7810,Z181⟩,⟨(R Z1305 u90 90),(R (R Z4900 u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2076,Z5554,Z2076,Z2076⟩,⟨Z2882,Z6801,Z2882,Z2882⟩⟩,⟨⟨Z611,Z4520,Z611,Z611⟩,⟨Z1477,Z5021,Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z5712,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),(R Z7215 u74 74),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1003,(R (R Z4737 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u16 Z1633 16),Z5254,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2528 49),(R Z5816 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3439,Z7434,Z3439,Z3439⟩⟩,⟨⟨Z1154,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1154,Z1154⟩,⟨Z1885,Z5393,Z1885,Z1885⟩,⟨Z2750,Z6350,Z2750,Z2750⟩,⟨Z3724,Z7622,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,Z7651,(R u65 Z27 65)⟩,⟨Z1184,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1184,Z1184⟩,⟨(R Z1965 u6 6),Z5457,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2819,Z6486,Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4108,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1383,Z4948,Z1383,Z1383⟩,⟨Z2175,Z5580,Z2175,Z2175⟩,⟨Z2958,Z6867,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,(R Z5044 u124 124),Z1573,Z1573⟩,⟨(R u45 Z2331 45),(R Z5747 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R Z7244 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1031,(R (R Z4776 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1745,Z5276,Z1745,Z1745⟩,⟨(R u113 Z2605 113),(R Z5858 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3574,Z7477,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3877,Z7696,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1210,(R (R Z4872 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2021,Z5499,Z2021,Z2021⟩,⟨Z2840,Z6682,Z2840,Z2840⟩⟩,⟨⟨(R Z349 u72 72),Z4294,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1411,Z4975,Z1411,Z1411⟩,⟨(R u107 Z2226 107),(R Z5669 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),Z7105,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z936,Z4648,Z936,Z936⟩,⟨Z1589,Z5200,Z1589,Z1589⟩,⟨(R Z2482 u110 110),Z5767,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3275,(R Z7285 u74 74),Z3275,Z3275⟩⟩,⟨⟨Z1091,(R (R Z4794 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u107 Z1815 107),Z5297,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2654,Z6122,Z2654,Z2654⟩,⟨Z3620,Z7520,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3996 u8 8) u72 72),Z7757,Z139⟩,⟨(R Z1251 u72 72),(R (R Z4888 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,Z5535,Z2049,Z2049⟩,⟨Z2868,(R Z6760 u74 74),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z551 107),Z4472,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1429 26),Z5006,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2243 43),Z5698,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,(R Z7191 u74 74),Z3076,Z3076⟩⟩,⟨⟨Z991,Z4708,Z991,Z991⟩,⟨Z1613,Z5226,Z1613,Z1613⟩,⟨(R u113 Z2515 113),(R Z5788 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7415,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R (R Z4811 u8 8) u72 72) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1863,Z5328,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z6302,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3683,Z7587,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4033 u8 8) u72 72),Z7815,(R Z189 u72 72)⟩,⟨(R u26 Z1311 26),Z4921,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,Z5558,Z2081,Z2081⟩,⟨Z2887,Z6813,Z2887,Z2887⟩⟩,⟨⟨(R Z615 u74 74),Z4536,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R Z1489 u30 30),Z5025,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2297 45),Z5718,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3179,(R Z7220 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z1007,(R (R Z4742 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u94 Z1653 94),Z5258,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2550 113),(R Z5830 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,Z7442,Z3488,Z3488⟩⟩,⟨⟨Z1158,(R (R Z4840 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1889,(R Z5409 u124 124),Z1889,Z1889⟩,⟨(R Z2781 u126 126),Z6402,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3739,Z7629,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,Z7665,(R u65 Z31 65)⟩,⟨Z1191,(R (R Z4860 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1975,Z5463,Z1975,Z1975⟩,⟨Z2823,Z6494,Z2823,Z2823⟩⟩,⟨⟨Z315,(R Z4114 u126 126),Z315,Z315⟩,⟨Z1389,Z4958,Z1389,Z1389⟩,⟨Z2179,(R (R Z5584 u124 124) u126 126),Z2179,Z2179⟩,⟨(R u26 Z2964 26),Z6883,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4608,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1577,(R Z5048 u124 124),Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R Z5751 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,(R Z7250 u74 74),Z3263,Z3263⟩⟩,⟨⟨Z1035,(R (R Z4780 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1768,Z5281,Z1768,Z1768⟩,⟨(R u113 Z2617 113),(R Z5862 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,Z7482,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,Z7724,(R u1 Z89 1)⟩,⟨Z1219,(R (R Z4876 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2028,Z5505,Z2028,Z2028⟩,⟨Z2849,Z6696,Z2849,Z2849⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4306 u126 126),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u26 Z1415 26),Z4991,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2230 107),Z5676,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z7114,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z960,(R Z4683 u124 124),Z960,Z960⟩,⟨Z1600,(R Z5206 u126 126),Z1600,Z1600⟩,⟨(R Z2486 u80 80),(R Z5776 u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3279,(R Z7292 u74 74),Z3279,Z3279⟩⟩,⟨⟨Z1096,(R (R Z4798 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1833,(R Z5301 u126 126),Z1833,Z1833⟩,⟨Z2670,(R Z6186 u74 74),Z2670,Z2670⟩,⟨Z3652,Z7564,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4004 u8 8) u72 72),Z7761,Z161⟩,⟨(R u26 Z1255 26),(R (R (R Z4892 u8 8) u72 72) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2054,(R Z5539 u124 124),Z2054,Z2054⟩,⟨Z2872,Z6781,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4492,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,(R Z5010 u126 126),Z1445,Z1445⟩,⟨(R u43 Z2247 43),(R Z5703 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3108 45),(R Z7196 u74 74),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z995,Z4720,Z995,Z995⟩,⟨Z1617,(R Z5233 u126 126),Z1617,Z1617⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,Z7422,Z3328,Z3328⟩⟩,⟨⟨(R u70 Z1140 70),(R (R Z4816 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1870,Z5362,Z1870,Z1870⟩,⟨(R u113 Z2720 113),Z6310,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,Z7596,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4038 u8 8) u72 72) u124 124),Z7828,(R Z193 u72 72)⟩,⟨(R u26 Z1321 26),Z4926,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2092,(R Z5563 u124 124),Z2092,Z2092⟩,⟨Z2891,Z6819,Z2891,Z2891⟩⟩,⟨⟨Z724,Z4554,Z724,Z724⟩,⟨(R u94 Z1496 94),Z5029,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2301 45),Z5724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3183 u30 30),(R Z7226 u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1017,(R (R Z4746 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u94 Z1662 94),Z5263,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2554 113),(R Z5837 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,Z7447,Z3506,Z3506⟩⟩,⟨⟨Z1162,(R (R Z4844 u8 8) u72 72),Z1162,Z1162⟩,⟨(R u45 Z1905 45),(R Z5413 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2786 u126 126),Z6426,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3760,Z7635,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29605 ok29605)
