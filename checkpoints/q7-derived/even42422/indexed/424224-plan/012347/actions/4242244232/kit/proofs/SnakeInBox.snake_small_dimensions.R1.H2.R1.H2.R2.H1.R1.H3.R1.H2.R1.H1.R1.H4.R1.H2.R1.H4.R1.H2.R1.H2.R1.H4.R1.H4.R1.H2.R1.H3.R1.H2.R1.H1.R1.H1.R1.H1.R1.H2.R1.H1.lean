import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31565 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33484559065) (lf 3589) (lf 3589)) (node (lf 14864921996436) (lf 12806293058614) (lf 14864921996436) (lf 14864921996436)) (node (lf 16791892478100) (lf 12804403786792) (lf 16791892478100) (lf 16791892478100)) (node (lf 111255) (lf 7330049980126216) (lf 111255) (lf 111255))) (node (node (lf 4757210232804084740) (lf 203021) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8034428933981316) (lf 12388865697808) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17062723127) (lf 8951423231895604) (lf 17062723127) (lf 17062723127)) (node (lf 32815645) (lf 14315164835860) (lf 32815645) (lf 32815645))) (node (node (lf 10611335695) (lf 209815) (lf 10611335695) (lf 10611335695)) (node (lf 5372024291182003210) (lf 12802256303128) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28104298121) (lf 14596199980096) (lf 28104298121) (lf 28104298121)) (node (lf 64342725) (lf 16243072489508) (lf 64342725) (lf 64342725))) (node (node (lf 13383187) (lf 205711) (lf 13383187) (lf 13383187)) (node (lf 12118160657550) (lf 27681397788) (lf 12118160657550) (lf 12118160657550)) (node (lf 8389164252632262) (lf 14527762571272) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12885122300288046) (lf 16386423315560) (lf 12885122300288046) (lf 12885122300288046)))) (node (node (node (lf 99979) (lf 65922747) (lf 99979) (lf 99979)) (node (lf 3899402765) (lf 28505319488) (lf 3899402765) (lf 3899402765)) (node (lf 33065624726) (lf 8740315387177000) (lf 33065624726) (lf 33065624726)) (node (lf 31765065) (lf 7331836686534664) (lf 31765065) (lf 31765065))) (node (node (lf 22722978441) (lf 212253) (lf 22722978441) (lf 22722978441)) (node (lf 8104935923207842) (lf 28491950096) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 21998972989488) (lf 47743030) (lf 21998972989488) (lf 21998972989488)) (node (lf 30257029793) (lf 25271761940) (lf 30257029793) (lf 30257029793))) (node (node (lf 27824823943) (lf 221513) (lf 27824823943) (lf 27824823943)) (node (lf 49636005) (lf 14588962711576) (lf 49636005) (lf 49636005)) (node (lf 20748875) (lf 27432884296) (lf 20748875) (lf 20748875)) (node (lf 60657319) (lf 16792828831782) (lf 60657319) (lf 60657319))) (node (node (lf 4974933053049678340) (lf 215421) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 46489233) (lf 12390729017374) (lf 46489233) (lf 46489233)) (node (lf 28105874121) (lf 25275967012) (lf 28105874121) (lf 28105874121)) (lf 8813030826419378))) (node (node (node (lf 39129733) (lf 34290130142) (lf 39129733) (lf 39129733)) (node (lf 15277240431758) (lf 28505339988) (lf 15277240431758) (lf 15277240431758)) (node (lf 7664325145) (lf 7190417102631982) (lf 7664325145) (lf 7664325145)) (node (lf 47691) (lf 25269664780) (lf 47691) (lf 47691))) (node (node (lf 19682827) (lf 208165) (lf 19682827) (lf 19682827)) (node (lf 6587435529) (lf 10878095211544) (lf 6587435529) (lf 6587435529)) (node (lf 30788651653) (lf 13768878751802) (lf 30788651653) (lf 30788651653)) (node (lf 120549) (lf 25279152176) (lf 120549) (lf 120549))) (node (node (lf 10876099081) (lf 221525) (lf 10876099081) (lf 10876099081)) (node (lf 89647) (lf 12529507520540) (lf 89647) (lf 89647)) (node (lf 5984022775292528652) (lf 53540940) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16042568028328) (lf 14318930272304) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6565383) (lf 51195928) (lf 6565383) (lf 6565383)) (node (lf 25146779283) (lf 14177439088670) (lf 25146779283) (lf 25146779283)) (node (lf 43603) (lf 16246161070122) (lf 43603) (lf 43603)) (lf 32943483573))) (node (node (node (lf 52236935) (lf 201987) (lf 52236935) (lf 52236935)) (node (lf 85667) (lf 20438855696) (lf 85667) (lf 85667)) (node (lf 25416263323) (lf 8741140826210350) (lf 25416263323) (lf 25416263323)) (node (lf 108235) (lf 12113701527566) (lf 108235) (lf 108235))) (node (node (lf 9431338016052228) (lf 202035) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 31319216805) (lf 8737701899557912) (lf 31319216805) (lf 31319216805)) (node (lf 102985) (lf 8741142436823098) (lf 102985) (lf 102985)) (node (lf 30724709) (lf 8174203796737060) (lf 30724709) (lf 30724709))) (node (node (lf 28097979023) (lf 217441) (lf 28097979023) (lf 28097979023)) (node (lf 14910510607) (lf 14593515615260) (lf 14910510607) (lf 14910510607)) (node (lf 8318658068973708) (lf 58783840) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 61707947) (lf 32798468152) (lf 61707947) (lf 61707947))) (node (node (lf 7656975893) (lf 12803741611038) (lf 7656975893) (lf 7656975893)) (node (lf 15718443541) (lf 41482270) (lf 15718443541) (lf 15718443541)) (node (lf 8599858840176788) (lf 7327988395808776) (lf 8599858840176788) (lf 8599858840176788)) (lf 66973427)))) (node (node (node (node (lf 4650039322884967428) (lf 17144231350488) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 79387) (lf 15419383005238) (lf 79387) (lf 79387)) (node (lf 7664854567) (lf 44073000) (lf 7664854567) (lf 7664854567)) (node (lf 126663) (lf 8174887233413128) (lf 126663) (lf 126663))) (node (node (lf 4758337233298133508) (lf 213265) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 5299825684777029154) (lf 12526304652304) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471211567) (lf 47249460) (lf 8471211567) (lf 8471211567)) (node (lf 30122813644) (lf 12941312149524) (lf 30122813644) (lf 30122813644))) (node (node (lf 4865508142411944966) (lf 219457) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 49108619) (lf 15413589082136) (lf 49108619) (lf 49108619)) (node (lf 31329718981) (lf 27681397824) (lf 31329718981) (lf 31329718981)) (node (lf 29151847) (lf 12116922753062) (lf 29151847) (lf 29151847))) (node (node (lf 47001235) (lf 205173) (lf 47001235) (lf 47001235)) (node (lf 16378768215182) (lf 58769436) (lf 16378768215182) (lf 16378768215182)) (node (lf 8389164117101710) (lf 14522663851022) (lf 8389164117101710) (lf 8389164117101710)) (lf 34288291535))) (node (node (node (lf 68101) (lf 16809519725) (lf 68101) (lf 68101)) (node (lf 19528687039500) (lf 83520) (lf 19528687039500) (lf 19528687039500)) (node (lf 8739122741) (lf 44103720) (lf 8739122741) (lf 8739122741)) (node (lf 56994505) (lf 8388192490790920) (lf 56994505) (lf 56994505))) (node (node (lf 5921439234722948) (lf 220445) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 86569) (lf 37812240) (lf 86569) (lf 86569)) (node (lf 104131) (lf 27428165686) (lf 104131) (lf 104131)) (node (lf 15491736383648) (lf 12116681580580) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 7259957204161670) (lf 216397) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 62225073) (lf 33325903896) (lf 62225073) (lf 62225073)) (node (lf 53843595) (lf 15420038889544) (lf 53843595) (lf 53843595)) (node (lf 12674634408839208) (lf 13494294972458) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 24333593221) (lf 217471) (lf 24333593221) (lf 24333593221)) (node (lf 91699) (lf 12528167971870) (lf 91699) (lf 91699)) (node (lf 28105872017) (lf 15348109172774) (lf 28105872017) (lf 28105872017)) (lf 16808995381))) (node (node (node (lf 43326085) (lf 33356353) (lf 43326085) (lf 43326085)) (node (lf 30241275545) (lf 65095288) (lf 30241275545) (lf 30241275545)) (node (lf 16257413657) (lf 12805209093166) (lf 16257413657) (lf 16257413657)) (node (lf 63059) (lf 16243066198028) (lf 63059) (lf 63059))) (node (node (lf 53287563) (lf 208167) (lf 53287563) (lf 53287563)) (node (lf 14103628297) (lf 10878110940184) (lf 14103628297) (lf 14103628297)) (node (lf 7473132551373956) (lf 48791610) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120551) (lf 49365048) (lf 120551) (lf 120551))) (node (node (lf 9575653213215756) (lf 218455) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 14911036971) (lf 14042147085340) (lf 14911036971) (lf 14911036971)) (node (lf 27567950477) (lf 28508203086) (lf 27567950477) (lf 27567950477)) (node (lf 28628523) (lf 16792831453232) (lf 28628523) (lf 28628523))) (node (node (lf 14433815) (lf 24201947164) (lf 14433815) (lf 14433815)) (node (lf 8527149196461202) (lf 21238939678) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 108179) (lf 28369313840) (lf 108179) (lf 108179)) (lf 8742593090398388))) (node (node (node (lf 52252295) (lf 207763) (lf 52252295) (lf 52252295)) (node (lf 10277415441155076) (lf 12801165244432) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 17205151229082) (lf 34136980526) (lf 17205151229082) (lf 17205151229082)) (node (lf 104091) (lf 25270185998) (lf 104091) (lf 104091))) (node (node (lf 38083211) (lf 220469) (lf 38083211) (lf 38083211)) (node (lf 15966585310372) (lf 7049264343574552) (lf 15966585310372) (lf 15966585310372)) (node (lf 14114132549) (lf 34140126266) (lf 14114132549) (lf 14114132549)) (node (lf 28625477) (lf 8174890991509540) (lf 28625477) (lf 28625477))) (node (node (lf 23798817421) (lf 207203) (lf 23798817421) (lf 23798817421)) (node (lf 5442533085787212814) (lf 27669331996) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 14918915599) (lf 65075320) (lf 14918915599) (lf 14918915599)) (node (lf 16805841485) (lf 31724722238) (lf 16805841485) (lf 16805841485))) (node (node (lf 9855475836790792) (lf 41453086) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25414690469) (lf 23397948456) (lf 25414690469) (lf 25414690469)) (node (lf 61017) (lf 11291504691208) (lf 61017) (lf 61017)) (lf 64868023)))) (node (node (node (node (lf 83589) (lf 33356411) (lf 83589) (lf 83589)) (node (lf 15481371) (lf 51211318) (lf 15481371) (lf 15481371)) (node (lf 8470160935) (lf 8739490753450024) (lf 8470160935) (lf 8470160935)) (node (lf 111193) (lf 15961199505416) (lf 111193) (lf 111193))) (node (node (lf 27017941639) (lf 198933) (lf 27017941639) (lf 27017941639)) (node (lf 24607806119) (lf 13763241607184) (lf 24607806119) (lf 24607806119)) (node (lf 17062196767) (lf 7190418176373814) (lf 17062196767) (lf 17062196767)) (node (lf 48671) (lf 12114506833940) (lf 48671) (lf 48671))) (node (node (lf 23526186631) (lf 202053) (lf 23526186631) (lf 23526186631)) (node (lf 46487205) (lf 17475181248536) (lf 46487205) (lf 46487205)) (node (lf 31329718921) (lf 28486707264) (lf 31329718921) (lf 31329718921)) (node (lf 62771943) (lf 25276477478) (lf 62771943) (lf 62771943))) (node (node (lf 3898878469) (lf 214393) (lf 3898878469) (lf 3898878469)) (node (lf 8737021457) (lf 63516) (lf 8737021457) (lf 8737021457)) (node (lf 10892384785) (lf 41985592) (lf 10892384785) (lf 10892384785)) (lf 17486886587566))) (node (node (node (lf 18092549) (lf 33353327) (lf 18092549) (lf 18092549)) (node (lf 10069198377858070) (lf 52512328) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8739122713) (lf 7893692232788014) (lf 8739122713) (lf 8739122713)) (node (lf 65389273) (lf 12939162560524) (lf 65389273) (lf 65389273))) (node (node (lf 7048439728771718) (lf 217375) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14103629349) (lf 12802238986264) (lf 14103629349) (lf 14103629349)) (node (lf 13578310213) (lf 28501911606) (lf 13578310213) (lf 13578310213)) (node (lf 54885) (lf 12116950016038) (lf 54885) (lf 54885))) (node (node (lf 74257) (lf 215375) (lf 74257) (lf 74257)) (node (lf 62212749) (lf 17475181279256) (lf 62212749) (lf 62212749)) (node (lf 14649955909) (lf 17069306343496) (lf 14649955909) (lf 14649955909)) (node (lf 33481412297) (lf 16380513016874) (lf 33481412297) (lf 33481412297))) (node (node (lf 12389946041476) (lf 21917349912) (lf 12389946041476) (lf 12389946041476)) (node (lf 5516420955310679586) (lf 12803045880862) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253882001) (lf 14523476500522) (lf 30253882001) (lf 30253882001)) (lf 6705586425683814452))) (node (node (node (lf 51726981) (lf 32830049) (lf 51726981) (lf 51726981)) (node (lf 30107057304) (lf 63555) (lf 30107057304) (lf 30107057304)) (node (lf 5624718865319612440) (lf 14179586572334) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 63003) (lf 25274948622) (lf 63003) (lf 63003))) (node (node (lf 53302923) (lf 207147) (lf 53302923) (lf 53302923)) (node (lf 14107824649) (lf 7470652178059288) (lf 14107824649) (lf 14107824649)) (node (lf 101959) (lf 26892341306) (lf 101959) (lf 101959)) (node (lf 124651) (lf 27966652496) (lf 124651) (lf 124651))) (node (node (lf 21647138445) (lf 215387) (lf 21647138445) (lf 21647138445)) (node (lf 8468585999) (lf 47212572) (lf 8468585999) (lf 8468585999)) (node (lf 31867640517) (lf 34145369166) (lf 31867640517) (lf 31867640517)) (node (lf 62773995) (lf 25279626290) (lf 62773995) (lf 62773995))) (node (node (lf 48050839) (lf 51150876) (lf 48050839) (lf 48050839)) (node (lf 7664330277) (lf 27421874206) (lf 7664330277) (lf 7664330277)) (node (lf 6128983214411523140) (lf 49325624) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 31780407))) (node (node (node (lf 9802355207) (lf 214279) (lf 9802355207) (lf 9802355207)) (node (lf 10280715586651140) (lf 19359873040) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 49641141) (lf 24474840116) (lf 49641141) (lf 49641141)) (node (lf 25475669) (lf 15968188813326) (lf 25475669) (lf 25475669))) (node (node (lf 27552717445) (lf 219447) (lf 27552717445) (lf 27552717445)) (node (lf 15966585309320) (lf 7471614250740760) (lf 15966585309320) (lf 15966585309320)) (node (lf 14114132489) (lf 15420031537216) (lf 14114132489) (lf 14114132489)) (node (lf 26511909) (lf 25275953188) (lf 26511909) (lf 26511909))) (node (node (lf 28097979017) (lf 209257) (lf 28097979017) (lf 28097979017)) (node (lf 32124526251) (lf 33317486620) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485730830) (lf 15346490689544) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25030561155148) (lf 15969274613828) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 9857679021583368) (lf 22591371304) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 32930883237) (lf 12529510149160) (lf 32930883237) (lf 32930883237)) (node (lf 42519) (lf 12941309003784) (lf 42519) (lf 42519)) (lf 31779433)))) (node (node (node (node (lf 83591) (lf 32302651) (lf 83591) (lf 83591)) (node (lf 49102491) (lf 51213370) (lf 49102491) (lf 49102491)) (node (lf 5588619561984085014) (lf 14041354377256) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 23374361) (lf 15968187240456) (lf 23374361) (lf 23374361))) (node (node (lf 27015844485) (lf 214297) (lf 27015844485) (lf 27015844485)) (node (lf 31052354215) (lf 19359891472) (lf 31052354215) (lf 31052354215)) (node (lf 8740696625) (lf 8738530559816758) (lf 8740696625) (lf 8740696625)) (node (lf 114335) (lf 8597238751192084) (lf 114335) (lf 114335))) (node (node (lf 27829019279) (lf 211273) (lf 27829019279) (lf 27829019279)) (node (lf 49632933) (lf 27688737816) (lf 49632933) (lf 49632933)) (node (lf 8177644761352328) (lf 65073216) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64872167) (lf 14318927650854) (lf 64872167) (lf 64872167))) (node (node (lf 11416119813) (lf 201607) (lf 11416119813) (lf 11416119813)) (node (lf 20897309675536) (lf 11566111019038) (lf 20897309675536) (lf 20897309675536)) (node (lf 13040392777) (lf 15346766466084) (lf 13040392777) (lf 13040392777)) (lf 30729779))) (node (node (node (lf 9710085) (lf 34291445487) (lf 9710085) (lf 9710085)) (node (lf 21650814607) (lf 54085198) (lf 21650814607) (lf 21650814607)) (node (lf 16255315481) (lf 24473267246) (lf 16255315481) (lf 16255315481)) (node (lf 65385113) (lf 12941578488844) (lf 65385113) (lf 65385113))) (node (node (lf 7084555) (lf 199973) (lf 7084555) (lf 7084555)) (node (lf 7661178377) (lf 17062862796824) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336935760900) (lf 47773750) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 58983) (lf 22858985514) (lf 58983) (lf 58983))) (node (node (lf 6581132809) (lf 212309) (lf 6581132809) (lf 6581132809)) (node (lf 16241463478412) (lf 41434140) (lf 16241463478412) (lf 16241463478412)) (node (lf 14651005453) (lf 8951426453121100) (lf 14651005453) (lf 14651005453)) (node (lf 31332864681) (lf 23638601776) (lf 31332864681) (lf 31332864681))) (node (node (lf 14592728181380) (lf 13425302336536) (lf 14592728181380) (lf 14592728181380)) (node (lf 24609384083) (lf 8738527338591262) (lf 24609384083) (lf 24609384083)) (node (lf 15421268400272) (lf 28364536874) (lf 15421268400272) (lf 15421268400272)) (lf 32947153589))) (node (node (node (lf 4722237929827078151) (lf 197891) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 20003) (lf 66649155) (lf 20003) (lf 20003)) (node (lf 11056284949046314) (lf 23386423342) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 113355) (lf 6203875992292366) (lf 113355) (lf 113355))) (node (node (lf 10342373899) (lf 201009) (lf 10342373899) (lf 10342373899)) (node (lf 23800925833) (lf 6415533324393496) (lf 23800925833) (lf 23800925833)) (node (lf 52792967) (lf 7895892866672698) (lf 52792967) (lf 52792967)) (node (lf 124579) (lf 32798490740) (lf 124579) (lf 124579))) (node (node (lf 23794622089) (lf 207763) (lf 23794622089) (lf 23794622089)) (node (lf 6319525391) (lf 47737884) (lf 6319525391) (lf 6319525391)) (node (lf 7754883078391948) (lf 33341632596) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 65920747) (lf 27966611512) (lf 65920747) (lf 65920747))) (node (node (lf 48053911) (lf 33328787484) (lf 48053911) (lf 48053911)) (node (lf 15717393957) (lf 14589768017950) (lf 15717393957) (lf 15717393957)) (node (lf 32939281045) (lf 31730792556) (lf 32939281045) (lf 32939281045)) (lf 65400563))) (node (node (node (lf 5509489161) (lf 201993) (lf 5509489161) (lf 5509489161)) (node (lf 30783394469) (lf 22586347536) (lf 30783394469) (lf 30783394469)) (node (lf 8740697631) (lf 17066620911668) (lf 8740697631) (lf 8740697631)) (node (lf 32815701) (lf 16374323248142) (lf 32815701) (lf 32815701))) (node (node (lf 73231) (lf 210235) (lf 73231) (lf 73231)) (node (lf 10488934797427722) (lf 7471889128649752) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 5912387943877871624) (lf 53516352) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61196965) (lf 25275956260) (lf 61196965) (lf 61196965))) (node (node (lf 7330465535302796) (lf 207213) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 23533014671) (lf 26876088348) (lf 23533014671) (lf 23533014671)) (node (lf 32132931215) (lf 25268626952) (lf 32132931215) (lf 32132931215)) (node (lf 122479) (lf 16245763135568) (lf 122479) (lf 122479))) (node (node (lf 21649238665) (lf 24201953332) (lf 21649238665) (lf 21649238665)) (node (lf 32932981397) (lf 12529525877800) (lf 32932981397) (lf 32932981397)) (node (lf 6165082517612825622) (lf 12941577440264) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31773241))))) (node (node (node (node (node (lf 5639) (lf 17144231350488) (lf 5639) (lf 5639)) (node (lf 14863981684872) (lf 13425310200886) (lf 14863981684872) (lf 14863981684872)) (node (lf 16792832788628) (lf 13766462832680) (lf 16792832788628) (lf 16792832788628)) (node (lf 108231) (lf 12112896221192) (lf 108231) (lf 108231))) (node (node (lf 4758337232222555140) (lf 206093) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 85543) (lf 12526288923664) (lf 85543) (lf 85543)) (node (lf 8740691487) (lf 30112006196) (lf 8740691487) (lf 8740691487)) (node (lf 59095765) (lf 15964432289812) (lf 59095765) (lf 59095765))) (node (node (lf 10615529999) (lf 211265) (lf 10615529999) (lf 10615529999)) (node (lf 49110699) (lf 13764315349016) (lf 49110699) (lf 49110699)) (node (lf 31325523593) (lf 15420836846656) (lf 31325523593) (lf 31325523593)) (node (lf 64342693) (lf 16380511444004) (lf 64342693) (lf 64342693))) (node (node (lf 39660179) (lf 209263) (lf 39660179) (lf 39660179)) (node (lf 16378903745702) (lf 55617564) (lf 16378903745702) (lf 16378903745702)) (node (lf 7825252091006094) (lf 15352396292104) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288293583) (lf 16386960186476) (lf 34288293583) (lf 34288293583)))) (node (node (node (lf 83603) (lf 65918651) (lf 83603) (lf 83603)) (node (lf 19520230533132) (lf 30107549760) (lf 19520230533132) (lf 19520230533132)) (node (lf 16929599868054) (lf 30108860456) (lf 16929599868054) (lf 16929599868054)) (node (lf 23368217) (lf 8387367857063944) (lf 23368217) (lf 23368217))) (node (node (lf 27017945737) (lf 215325) (lf 27017945737) (lf 27017945737)) (node (lf 8104385361822854) (lf 30102568976) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 35395) (lf 17066889347126) (lf 35395) (lf 35395)) (node (lf 30255981217) (lf 13494289205268) (lf 30255981217) (lf 30255981217))) (node (node (lf 27829026447) (lf 211277) (lf 27829026447) (lf 27829026447)) (node (lf 46484109) (lf 30104666136) (lf 46484109) (lf 46484109)) (node (lf 20747787) (lf 27701320776) (lf 20747787) (lf 20747787)) (node (lf 8671741968485542) (lf 12942928535594) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 24333593235) (lf 221565) (lf 24333593235) (lf 24333593235)) (node (lf 23802499729) (lf 7471477617092638) (lf 23802499729) (lf 23802499729)) (node (lf 30253883085) (lf 28369307684) (lf 30253883085) (lf 30253883085)) (lf 125557))) (node (node (node (lf 43324037) (lf 17557085609182) (lf 43324037) (lf 43324037)) (node (lf 15277240429710) (lf 58803808) (lf 15277240429710) (lf 15277240429710)) (node (lf 16255314457) (lf 7471892081439790) (lf 16255314457) (lf 16255314457)) (node (lf 63069) (lf 13494287108108) (lf 63069) (lf 63069))) (node (node (lf 37558923) (lf 197927) (lf 37558923) (lf 37558923)) (node (lf 14105727525) (lf 7469964983286808) (lf 14105727525) (lf 14105727525)) (node (lf 30791801541) (lf 14043757707322) (lf 30791801541) (lf 30791801541)) (node (lf 124645) (lf 15966582919216) (lf 124645) (lf 124645))) (node (node (lf 10884489741) (lf 210263) (lf 10884489741) (lf 10884489741)) (node (lf 6589011495) (lf 44060700) (lf 6589011495) (lf 6589011495)) (node (lf 5984586550283113484) (lf 34144844876) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17073763356840) (lf 15968197726256) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 14430743) (lf 21917399064) (lf 14430743) (lf 14430743)) (node (lf 32664022707) (lf 15414394388510) (lf 32664022707) (lf 32664022707)) (node (lf 109267) (lf 16383600024618) (lf 109267) (lf 109267)) (lf 17075377129684))) (node (node (node (lf 43851399) (lf 203659) (lf 43851399) (lf 43851399)) (node (lf 87715) (lf 10464720334864) (lf 87715) (lf 87715)) (node (lf 33738290867) (lf 15416549228590) (lf 33738290867) (lf 33738290867)) (node (lf 128723) (lf 12942921195534) (lf 128723) (lf 128723))) (node (node (lf 9434636550935556) (lf 211253) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 31317117577) (lf 11977622576152) (lf 31317117577) (lf 31317117577)) (node (lf 14112034373) (lf 15418159841338) (lf 14112034373) (lf 14112034373)) (node (lf 27576901) (lf 12942121653284) (lf 27576901) (lf 27576901))) (node (node (lf 21647137417) (lf 220075) (lf 21647137417) (lf 21647137417)) (node (lf 8468057615) (lf 48788508) (lf 8468057615) (lf 8468057615)) (node (lf 106063) (lf 34150087776) (lf 106063) (lf 106063)) (node (lf 8812479994762410) (lf 26355992638) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7656975881) (lf 13425303909406) (lf 7656975881) (lf 7656975881)) (node (lf 15717386773) (lf 34132786206) (lf 15717386773) (lf 15717386773)) (node (lf 8600133718083732) (lf 12938356202504) (lf 8600133718083732) (lf 8600133718083732)) (lf 64874167)))) (node (node (node (node (lf 69253) (lf 33484820696) (lf 69253) (lf 69253)) (node (lf 8141339) (lf 47737891) (lf 8141339) (lf 8141339)) (node (lf 15986880051) (lf 17065010298920) (lf 15986880051) (lf 15986880051)) (node (lf 102039) (lf 7330599735944200) (lf 102039) (lf 102039))) (node (node (lf 20573393543) (lf 215313) (lf 20573393543) (lf 20573393543)) (node (lf 5299825134215644166) (lf 12801166832656) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471211551) (lf 34138553396) (lf 8471211551) (lf 8471211551)) (node (lf 49759) (lf 8596276678510612) (lf 49759) (lf 49759))) (node (node (lf 21378702987) (lf 222127) (lf 21378702987) (lf 21378702987)) (node (lf 61699755) (lf 39878680) (lf 61699755) (lf 61699755)) (node (lf 31325522569) (lf 15421642156096) (lf 31325522569) (lf 31325522569)) (node (lf 27577895) (lf 12942927487014) (lf 27577895) (lf 27577895))) (node (node (lf 7400970914441363) (lf 203659) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 90673) (lf 17072526508060) (lf 90673) (lf 90673)) (node (lf 107089) (lf 28369296398) (lf 107089) (lf 107089)) (lf 34288291503))) (node (node (node (lf 3412485) (lf 32828013) (lf 3412485) (lf 3412485)) (node (lf 19528687036428) (lf 34368) (lf 19528687036428) (lf 19528687036428)) (node (lf 7664855577) (lf 34135407656) (lf 7664855577) (lf 7664855577)) (node (lf 65385173) (lf 8599298724896776) (lf 65385173) (lf 65385173))) (node (node (lf 7047339141565572) (lf 210207) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6587436581) (lf 34129116176) (lf 6587436581) (lf 6587436581)) (node (lf 100933) (lf 14043233425462) (lf 100933) (lf 100933)) (node (lf 15491736379552) (lf 22053679140) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 7259959083474570) (lf 218445) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 62218893) (lf 39909400) (lf 62218893) (lf 62218893)) (node (lf 54367883) (lf 33338486856) (lf 54367883) (lf 54367883)) (node (lf 12673603213496360) (lf 14318928699434) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 28628560517) (lf 26210220048) (lf 28628560517) (lf 28628560517)) (node (lf 7933291059) (lf 24469072926) (lf 7933291059) (lf 7933291059)) (node (lf 30253883025) (lf 29974097958) (lf 30253883025) (lf 30253883025)) (lf 16271059509))) (node (node (node (lf 51714693) (lf 33354337) (lf 51714693) (lf 51714693)) (node (lf 30241275537) (lf 65111672) (lf 30241275537) (lf 30241275537)) (node (lf 16255308313) (lf 8949635720180782) (lf 16255308313) (lf 16255308313)) (node (lf 42523) (lf 16380505152524) (lf 42523) (lf 42523))) (node (node (lf 40705675) (lf 197931) (lf 40705675) (lf 40705675)) (node (lf 7663276553) (lf 6415121007530008) (lf 7663276553) (lf 7663276553)) (node (lf 8036082504795268) (lf 17067426218042) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124647) (lf 41974840) (lf 124647) (lf 124647))) (node (node (lf 9575653213215752) (lf 221527) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8468586023) (lf 14179586563100) (lf 8468586023) (lf 8468586023)) (node (lf 31864494789) (lf 30118821966) (lf 31864494789) (lf 31864494789)) (node (lf 29152843) (lf 8387373225773104) (lf 29152843) (lf 29152843))) (node (node (lf 40185491) (lf 24470383644) (lf 40185491) (lf 40185491)) (node (lf 8527424074368146) (lf 17475986554910) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 109141) (lf 29979926576) (lf 109141) (lf 109141)) (lf 16868812368052))) (node (node (node (lf 6977933276680327) (lf 208131) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10280715587439138) (lf 19344144400) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 17205151224986) (lf 17065816682542) (lf 17205151224986) (lf 17205151224986)) (node (lf 128667) (lf 25270189070) (lf 128667) (lf 128667))) (node (node (lf 27552717451) (lf 210231) (lf 27552717451) (lf 27552717451)) (node (lf 8174891678910600) (lf 24199063576) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 10890807817) (lf 17067427295290) (lf 10890807817) (lf 10890807817)) (node (lf 28625445) (lf 12254093272100) (lf 28625445) (lf 28625445))) (node (node (lf 28093784717) (lf 199017) (lf 28093784717) (lf 28093784717)) (node (lf 5444222897855679502) (lf 28476211228) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6020685853485732934) (lf 34156379256) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 25030561158244) (lf 31993158718) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 9857674860046344) (lf 51199006) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25414690453) (lf 7471478959269928) (lf 25414690453) (lf 25414690453)) (node (lf 45591) (lf 25274945544) (lf 45591) (lf 45591)) (lf 127609)))) (node (node (node (node (lf 99973) (lf 32831035) (lf 99973) (lf 99973)) (node (lf 15482395) (lf 24470419510) (lf 15482395) (lf 15482395)) (node (lf 5586648824694721558) (lf 13766476468264) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 25473621) (lf 25268616200) (lf 25473621) (lf 25473621))) (node (node (lf 27022135943) (lf 205077) (lf 27022135943) (lf 27022135943)) (node (lf 23532490375) (lf 15412515340304) (lf 23532490375) (lf 23532490375)) (node (lf 8470158879) (lf 7471893155181622) (lf 8470158879) (lf 8470158879)) (node (lf 115423) (lf 12942922768404) (lf 115423) (lf 115423))) (node (node (lf 27821153927) (lf 204101) (lf 27821153927) (lf 27821153927)) (node (lf 49636011) (lf 26883428376) (lf 49636011) (lf 49636011)) (node (lf 8177645701663940) (lf 58769472) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64869095) (lf 15965226037286) (lf 64869095) (lf 64869095))) (node (node (lf 7121154581) (lf 215971) (lf 7121154581) (lf 7121154581)) (node (lf 8737018385) (lf 66649116) (lf 8737018385) (lf 8737018385)) (node (lf 13040393801) (lf 49365075) (lf 13040393801) (lf 13040393801)) (lf 16455422287022))) (node (node (node (lf 5511685) (lf 33353279) (lf 5511685) (lf 5511685)) (node (lf 10069198377858062) (lf 53560908) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16257413687) (lf 6556823522405422) (lf 16257413687) (lf 16257413687)) (node (lf 59093657) (lf 12116139466764) (lf 59093657) (lf 59093657))) (node (node (lf 7048439728771716) (lf 218399) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 7663276583) (lf 20417886232) (lf 7663276583) (lf 7663276583)) (node (lf 11427678725) (lf 30112530486) (lf 11427678725) (lf 11427678725)) (node (lf 58981) (lf 22322114598) (lf 58981) (lf 58981))) (node (node (lf 2285640201) (lf 216399) (lf 2285640201) (lf 2285640201)) (node (lf 62225037) (lf 12803044293660) (lf 62225037) (lf 62225037)) (node (lf 10354461197) (lf 17481623730248) (lf 10354461197) (lf 10354461197)) (node (lf 33481412265) (lf 12255703884848) (lf 33481412265) (lf 33481412265))) (node (node (lf 14588969297028) (lf 11222520970264) (lf 14588969297028) (lf 14588969297028)) (node (lf 5516420680164066322) (lf 7471889933956126) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 30253879953) (lf 14523744937002) (lf 30253879953) (lf 30253879953)) (lf 6705727163172169780))) (node (node (node (lf 3936775) (lf 32830017) (lf 3936775) (lf 3936775)) (node (lf 30107057296) (lf 99964) (lf 30107057296) (lf 30107057296)) (node (lf 95803) (lf 15416541872174) (lf 95803) (lf 95803)) (node (lf 6237280849675981850) (lf 6203738553337870) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 7118946179815563) (lf 208171) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23800925861) (lf 22588444696) (lf 23800925861) (lf 23800925861)) (node (lf 20746823) (lf 7473130642643002) (lf 20746823) (lf 20746823)) (node (lf 120515) (lf 31187877992) (lf 120515) (lf 120515))) (node (node (lf 23794622093) (lf 217435) (lf 23794622093) (lf 23794622093)) (node (lf 14914708015) (lf 17066620905500) (lf 14914708015) (lf 14914708015)) (node (lf 29715958413) (lf 17070111649870) (lf 29715958413) (lf 29715958413)) (node (lf 65919723) (lf 16792831977522) (lf 65919723) (lf 65919723))) (node (node (lf 41758355) (lf 30107549724) (lf 41758355) (lf 41758355)) (node (lf 7664330261) (lf 27690310686) (lf 7664330261) (lf 7664330261)) (node (lf 6128138514200037396) (lf 55408696) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 31254071))) (node (node (node (lf 9804452359) (lf 216327) (lf 9804452359) (lf 9804452359)) (node (lf 47534757) (lf 10877021469712) (lf 47534757) (lf 47534757)) (node (lf 49640628) (lf 8738255413472308) (lf 49640628) (lf 49640628)) (node (lf 25475661) (lf 16243066722318) (lf 25475661) (lf 25475661))) (node (node (lf 53813901) (lf 198969) (lf 53813901) (lf 53813901)) (node (lf 87595) (lf 24467500056) (lf 87595) (lf 87595)) (node (lf 5912387943877872708) (lf 52465728) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62247653) (lf 22027989028) (lf 62247653) (lf 62247653))) (node (node (lf 28097987217) (lf 199021) (lf 28097987217) (lf 28097987217)) (node (lf 23802498703) (lf 32538652) (lf 23802498703) (lf 23802498703)) (node (lf 6020685853350202382) (lf 14522662278152) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62248653) (lf 16244152522820) (lf 62248653) (lf 62248653))) (node (node (lf 9857679021582344) (lf 26216560680) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32930883221) (lf 7893828866436136) (lf 32930883221) (lf 32930883221)) (node (lf 48663) (lf 7329637663262728) (lf 48663) (lf 48663)) (lf 31779385)))) (node (node (node (node (lf 99975) (lf 66975475) (lf 99975) (lf 99975)) (node (lf 49100435) (lf 25007290426) (lf 49100435) (lf 49100435)) (node (lf 24608853655) (lf 27692932136) (lf 24608853655) (lf 24608853655)) (node (lf 25473609) (lf 16243065149448) (lf 25473609) (lf 25473609))) (node (node (lf 22722974341) (lf 217369) (lf 22722974341) (lf 22722974341)) (node (lf 24607805063) (lf 26881331216) (lf 24607805063) (lf 24607805063)) (node (lf 17071673) (lf 12806282834998) (lf 17071673) (lf 17071673)) (node (lf 115297) (lf 25271758868) (lf 115297) (lf 115297))) (node (node (lf 23529856651) (lf 213321) (lf 23529856651) (lf 23529856651)) (node (lf 44911245) (lf 7895888303269912) (lf 44911245) (lf 44911245)) (node (lf 8177645701663880) (lf 63552) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770887) (lf 15968195104806) (lf 62770887) (lf 62770887))) (node (node (lf 11422415381) (lf 211325) (lf 11422415381) (lf 11422415381)) (node (lf 20899323730960) (lf 6415534129699870) (lf 20899323730960) (lf 20899323730960)) (node (lf 10891858449) (lf 14522669618212) (lf 10891858449) (lf 10891858449)) (lf 64875251))) (node (node (node (lf 18098693) (lf 17557085609182) (lf 18098693) (lf 18098693)) (node (lf 21650812559) (lf 54101582) (lf 21650812559) (lf 21650812559)) (node (lf 8739121705) (lf 8738254608165934) (lf 8739121705) (lf 8739121705)) (node (lf 8741146621743256) (lf 12942115361804) (lf 8741146621743256) (lf 8741146621743256))) (node (node (lf 11278859) (lf 202021) (lf 11278859) (lf 11278859)) (node (lf 14107824679) (lf 20433614872) (lf 14107824679) (lf 14107824679)) (node (lf 28642218693) (lf 34139077686) (lf 28642218693) (lf 28642218693)) (node (lf 58947) (lf 25277579306) (lf 58947) (lf 58947))) (node (node (lf 10876100105) (lf 214357) (lf 10876100105) (lf 10876100105)) (node (lf 16243075667084) (lf 17063668104220) (lf 16243075667084) (lf 16243075667084)) (node (lf 12502469133) (lf 30118297676) (lf 12502469133) (lf 12502469133)) (node (lf 33481396905) (lf 15966568214576) (lf 33481396905) (lf 33481396905))) (node (node (lf 77335) (lf 21917368344) (lf 77335) (lf 77335)) (node (lf 32662973107) (lf 12803061609502) (lf 32662973107) (lf 32662973107)) (node (lf 15421268398224) (lf 14526160865322) (lf 15421268398224) (lf 15421268398224)) (lf 33484557013))) (node (node (node (lf 37556871) (lf 199555) (lf 37556871) (lf 37556871)) (node (lf 22051) (lf 66684542) (lf 22051) (lf 22051)) (node (lf 11056284949046298) (lf 8739903875619886) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 128733) (lf 12941579013134) (lf 128733) (lf 128733))) (node (node (lf 3896777221) (lf 203057) (lf 3896777221) (lf 3896777221)) (node (lf 31319216807) (lf 6556270813797400) (lf 31319216807) (lf 31319216807)) (node (lf 60661447) (lf 28502960186) (lf 60661447) (lf 60661447)) (node (lf 8530729332999330) (lf 6203878945082404) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 28089589385) (lf 211297) (lf 28089589385) (lf 28089589385)) (node (lf 14910510631) (lf 17066889341980) (lf 14910510631) (lf 14910510631)) (node (lf 8317833031813260) (lf 55638100) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62772939) (lf 31187849272) (lf 62772939) (lf 62772939))) (node (node (lf 48049799) (lf 42792988) (lf 48049799) (lf 48049799)) (node (lf 15717393941) (lf 30106239006) (lf 15717393941) (lf 15717393941)) (node (lf 8600134121530564) (lf 31733938284) (lf 8600134121530564) (lf 8600134121530564)) (lf 66974455))) (node (node (node (lf 9804456457) (lf 206089) (lf 9804456457) (lf 9804456457)) (node (lf 47532677) (lf 11564231970832) (lf 47532677) (lf 47532677)) (node (lf 17062723131) (lf 24191729716) (lf 17062723131) (lf 17062723131)) (node (lf 24422941) (lf 12116141563924) (lf 24422941) (lf 24422941))) (node (node (lf 4165213703) (lf 212283) (lf 4165213703) (lf 4165213703)) (node (lf 10492234943714850) (lf 7894101596861464) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 31325523653) (lf 17069842143296) (lf 31325523653) (lf 31325523653)) (node (lf 64346853) (lf 13494293399588) (lf 64346853) (lf 64346853))) (node (node (lf 6040083) (lf 209261) (lf 6040083) (lf 6040083)) (node (lf 32123999911) (lf 53516316) (lf 32123999911) (lf 32123999911)) (node (lf 27836386959) (lf 28369293320) (lf 27836386959) (lf 27836386959)) (node (lf 17074804303) (lf 16383202090064) (lf 17074804303) (lf 17074804303))) (node (node (lf 29167530633) (lf 47269428) (lf 29167530633) (lf 29167530633)) (node (lf 32930876053) (lf 7894103744345128) (lf 32930876053) (lf 32930876053)) (node (lf 111315) (lf 7329775102217224) (lf 111315) (lf 111315)) (lf 31765049))))) (node (node (node (node (node (lf 9735) (lf 33484826856) (lf 9735) (lf 9735)) (node (lf 14864921996424) (lf 24470388790) (lf 14864921996424) (lf 14864921996424)) (node (lf 93751) (lf 14591099699240) (lf 93751) (lf 93751)) (node (lf 126675) (lf 12942919622664) (lf 126675) (lf 126675))) (node (node (lf 4758337233296296964) (lf 200975) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7394316839) (lf 24465402896) (lf 7394316839) (lf 7394316839)) (node (lf 17062723119) (lf 15417354534964) (lf 17062723119) (lf 17062723119)) (node (lf 59095757) (lf 6274108103346196) (lf 59095757) (lf 59095757))) (node (node (lf 10611334663) (lf 213313) (lf 10611334663) (lf 10611334663)) (node (lf 45962891) (lf 14039194304536) (lf 45962891) (lf 45962891)) (node (lf 31327621829) (lf 54041664) (lf 31327621829) (lf 31327621829)) (node (lf 60132005) (lf 16792828307492) (lf 60132005) (lf 60132005))) (node (node (lf 40708755) (lf 218023) (lf 40708755) (lf 40708755)) (node (lf 8385998717799566) (lf 17070915889180) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8389164252632206) (lf 14522663326732) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288293551))) (node (node (node (lf 99987) (lf 17488499299514) (lf 99987) (lf 99987)) (node (lf 9998687764228108) (lf 30115938368) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33065618582) (lf 15415743922216) (lf 33065618582) (lf 33065618582)) (node (lf 31765017) (lf 8177086256685064) (lf 31765017) (lf 31765017))) (node (node (lf 27022140041) (lf 217373) (lf 27022140041) (lf 27022140041)) (node (lf 8104935117636742) (lf 15412522696720) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 101059) (lf 24460165174) (lf 101059) (lf 101059)) (node (lf 15491736383696) (lf 16243068295188) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 6132957785691270) (lf 212301) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 62218917) (lf 8741137873420312) (lf 62218917) (lf 62218917)) (node (lf 54368971) (lf 28506630216) (lf 54368971) (lf 54368971)) (node (lf 119401) (lf 25277526058) (lf 119401) (lf 119401))) (node (node (lf 28628560531) (lf 210303) (lf 28628560531) (lf 28628560531)) (node (lf 46486161) (lf 24200636446) (lf 46486161) (lf 46486161)) (node (lf 28105874065) (lf 15972892200996) (lf 28105874065) (lf 28105874065)) (lf 16808995443))) (node (node (node (lf 51712645) (lf 33356409) (lf 51712645) (lf 51712645)) (node (lf 15277104901262) (lf 58820192) (lf 15277104901262) (lf 15277104901262)) (node (lf 8739115545) (lf 25010140206) (lf 8739115545) (lf 8739115545)) (node (lf 47643) (lf 14318920835084) (lf 47643) (lf 47643))) (node (node (lf 40704651) (lf 200999) (lf 40704651) (lf 40704651)) (node (lf 7661177353) (lf 21246262296) (lf 7661177353) (lf 7661177353)) (node (lf 28642216581) (lf 14593515618362) (lf 28642216581) (lf 28642216581)) (node (lf 117443) (lf 23932727346) (lf 117443) (lf 117443))) (node (node (lf 10884489737) (lf 214359) (lf 10884489737) (lf 10884489737)) (node (lf 8468586027) (lf 17065010286620) (lf 8468586027) (lf 8468586027)) (node (lf 28105348805) (lf 8953900354302028) (lf 28105348805) (lf 28105348805)) (node (lf 17073762832552) (lf 16243075635248) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 8138259) (lf 26212366360) (lf 8138259) (lf 8138259)) (node (lf 6556824359486610) (lf 41451550) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 108227) (lf 16795916888106) (lf 108227) (lf 108227)) (lf 17075377129652))) (node (node (node (lf 52240007) (lf 205711) (lf 52240007) (lf 52240007)) (node (lf 91811) (lf 10877012555792) (lf 91811) (lf 91811)) (node (lf 12944407090330) (lf 33331671086) (lf 12944407090330) (lf 12944407090330)) (node (lf 108187) (lf 12113703100430) (lf 108187) (lf 108187))) (node (node (lf 9434638161548292) (lf 214325) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 31319216777) (lf 6415945641256984) (lf 31319216777) (lf 31319216777)) (node (lf 9816541705) (lf 33334816826) (lf 9816541705) (lf 9816541705)) (node (lf 27576869) (lf 12116654317604) (lf 27576869) (lf 27576869))) (node (node (lf 23794621065) (lf 221537) (lf 23794621065) (lf 23794621065)) (node (lf 14914706983) (lf 17067426214940) (lf 14914706983) (lf 14914706983)) (node (lf 10892383759) (lf 17072527568992) (lf 10892383759) (lf 10892383759)) (node (lf 121453) (lf 27966611518) (lf 121453) (lf 121453))) (node (node (lf 7656974857) (lf 41436702) (lf 7656974857) (lf 7656974857)) (node (lf 10844765592773652) (lf 17063669198878) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 48729) (lf 7328125834763272) (lf 48729) (lf 48729)) (lf 66973415)))) (node (node (node (node (lf 71301) (lf 33484296408) (lf 71301) (lf 71301)) (node (lf 7616019) (lf 47793718) (lf 7616019) (lf 7616019)) (node (lf 8470687271) (lf 22581116968) (lf 8470687271) (lf 8470687271)) (node (lf 126615) (lf 25268613128) (lf 126615) (lf 126615))) (node (node (lf 22720877191) (lf 216337) (lf 22720877191) (lf 22720877191)) (node (lf 5299825683971458054) (lf 25002275856) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196791) (lf 17478939375668) (lf 17062196791) (lf 17062196791)) (node (lf 48719) (lf 12941580586004) (lf 48719) (lf 48719))) (node (node (lf 23526186635) (lf 198981) (lf 23526186635) (lf 23526186635)) (node (lf 31590276779) (lf 17062862815256) (lf 31590276779) (lf 31590276779)) (node (lf 31329723081) (lf 55617600) (lf 31329723081) (lf 31329723081)) (node (lf 29150759) (lf 8174891259944998) (lf 29150759) (lf 29150759))) (node (node (lf 76309) (lf 211321) (lf 76309) (lf 76309)) (node (lf 8737021481) (lf 30097326108) (lf 8737021481) (lf 8737021481)) (node (lf 10892384841) (lf 14522665423892) (lf 10892384841) (lf 10892384841)) (lf 34288279215))) (node (node (node (lf 5509637) (lf 13378667733375068) (lf 5509637) (lf 5509637)) (node (lf 81439) (lf 99904) (lf 81439) (lf 81439)) (node (lf 16255315509) (lf 17065011376168) (lf 16255315509) (lf 16255315509)) (node (lf 56994457) (lf 8601360309214216) (lf 56994457) (lf 56994457))) (node (node (lf 7048438653193348) (lf 213279) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 7661178405) (lf 17474107537424) (lf 7661178405) (lf 7661178405)) (node (lf 11428729413) (lf 27696602166) (lf 11428729413) (lf 11428729413)) (node (lf 15491735330976) (lf 25276006436) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 7259959083474566) (lf 210255) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 49629837) (lf 34131213336) (lf 49629837) (lf 49629837)) (node (lf 8247326714725514) (lf 52492360) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12674634408824872) (lf 15968196153386) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 28635902613) (lf 42803216) (lf 28635902613) (lf 28635902613)) (node (lf 7395894803) (lf 8738252460682270) (lf 7395894803) (lf 7395894803)) (node (lf 30253882057) (lf 28369308710) (lf 30253882057) (lf 30253882057)) (lf 16807930421))) (node (node (node (lf 43330181) (lf 33354305) (lf 43330181) (lf 43330181)) (node (lf 30241272465) (lf 63523) (lf 30241272465) (lf 30241272465)) (node (lf 5624718865320142888) (lf 13767268139054) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 63051) (lf 10189557737486) (lf 63051) (lf 63051))) (node (node (lf 44899979) (lf 199979) (lf 44899979) (lf 44899979)) (node (lf 14107828777) (lf 11565289984024) (lf 14107828777) (lf 14107828777)) (node (lf 8036632260609156) (lf 24997036090) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118467) (lf 49365054) (lf 118467) (lf 118467))) (node (node (lf 9575653213214728) (lf 210267) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6589009423) (lf 14591904996380) (lf 6589009423) (lf 6589009423)) (node (lf 28105345677) (lf 33340059726) (lf 28105345677) (lf 28105345677)) (node (lf 29152811) (lf 25279623218) (lf 29152811) (lf 29152811))) (node (node (lf 41759383) (lf 25007256604) (lf 41759383) (lf 41759383)) (node (lf 8527424342803602) (lf 26885001246) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15727897157) (lf 15972895346736) (lf 15727897157) (lf 15727897157)) (lf 17075373451444))) (node (node (node (lf 70153) (lf 209815) (lf 70153) (lf 70153)) (node (lf 10280713976038404) (lf 14175560022032) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8809037429298330) (lf 17478134069294) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 8811378329097370) (lf 13494287632398) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 53811851) (lf 213303) (lf 53811851) (lf 53811851)) (node (lf 15965644998792) (lf 8738114216421400) (lf 15965644998792) (lf 15965644998792)) (node (lf 11964549641) (lf 17479744682042) (lf 11964549641) (lf 11964549641)) (node (lf 30722629) (lf 12943195399204) (lf 30722629) (lf 30722629))) (node (node (lf 23798817417) (lf 201065) (lf 23798817417) (lf 23798817417)) (node (lf 23802500775) (lf 30089969692) (lf 23802500775) (lf 23802500775)) (node (lf 6020121941324106766) (lf 66649212) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25028547102796) (lf 32798468158) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 9857679021583380) (lf 21918971934) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 32932981427) (lf 24203257896) (lf 32932981427) (lf 32932981427)) (node (lf 42567) (lf 5851894024521736) (lf 42567) (lf 42567)) (lf 16271600185)))) (node (node (node (node (lf 71303) (lf 33355371) (lf 71303) (lf 71303)) (node (lf 41760403) (lf 26220230710) (lf 41760403) (lf 41760403)) (node (lf 5588619561984091174) (lf 7473128226723880) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 23374409) (lf 13494286059528) (lf 23374409) (lf 23374409))) (node (node (lf 20573393541) (lf 211225) (lf 20573393541) (lf 20573393541)) (node (lf 31050257063) (lf 37781520) (lf 31050257063) (lf 31050257063)) (node (lf 17062194719) (lf 7894105623393334) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 12251945788436) (lf 114383) (lf 114383))) (node (node (lf 23529857679) (lf 206149) (lf 23529857679) (lf 23529857679)) (node (lf 46487181) (lf 27420301336) (lf 46487181) (lf 46487181)) (node (lf 7614145052117128) (lf 17072526508096) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61198023) (lf 25276480550) (lf 61198023) (lf 61198023))) (node (node (lf 11416121877) (lf 221561) (lf 11416121877) (lf 11416121877)) (node (lf 10700453750263824) (lf 33318563868) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 10892382737) (lf 55408800) (lf 10892382737) (lf 10892382737)) (lf 17486886575278))) (node (node (node (lf 9705989) (lf 33349183) (lf 9705989) (lf 9705989)) (node (lf 10069198377856014) (lf 53577292) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 7664849433) (lf 12530315455534) (lf 7664849433) (lf 7664849433)) (node (lf 65385161) (lf 25274947596) (lf 65385161) (lf 65385161))) (node (node (lf 71179) (lf 220447) (lf 71179) (lf 71179)) (node (lf 6587436553) (lf 15413589063704) (lf 6587436553) (lf 6587436553)) (node (lf 5840188786643076100) (lf 15417622970422) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 51779) (lf 25276530726) (lf 51779) (lf 51779))) (node (node (lf 6581132813) (lf 221519) (lf 6581132813) (lf 6581132813)) (node (lf 12942928595084) (lf 21223193628) (lf 12942928595084) (lf 12942928595084)) (node (lf 14651005509) (lf 27702369356) (lf 14651005509) (lf 14651005509)) (node (lf 33481411273) (lf 12943198544944) (lf 33481411273) (lf 33481411273))) (node (node (lf 14592728181394) (lf 13421544225816) (lf 14592728181394) (lf 14592728181394)) (node (lf 5516420955041973266) (lf 7894102402167838) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15421268400328) (lf 28364533802) (lf 15421268400328) (lf 15421268400328)) (lf 33484564181))) (node (node (node (lf 10228231) (lf 32817729) (lf 10228231) (lf 10228231)) (node (lf 30107054224) (lf 66649123) (lf 30107054224) (lf 30107054224)) (node (lf 8471209515) (lf 45645870) (lf 8471209515) (lf 8471209515)) (node (lf 114397) (lf 12941310576654) (lf 114397) (lf 114397))) (node (node (lf 72205) (lf 216367) (lf 72205) (lf 72205)) (node (lf 22726658697) (lf 8737289582694424) (lf 22726658697) (lf 22726658697)) (node (lf 54366919) (lf 27429214266) (lf 54366919) (lf 54366919)) (node (lf 120483) (lf 31724748908) (lf 120483) (lf 120483))) (node (node (lf 28089589389) (lf 218459) (lf 28089589389) (lf 28089589389)) (node (lf 14911036943) (lf 24191723548) (lf 14911036943) (lf 14911036943)) (node (lf 31863442061) (lf 30120394836) (lf 31863442061) (lf 31863442061)) (node (lf 62248651) (lf 49314872) (lf 62248651) (lf 62248651))) (node (node (lf 48049811) (lf 83484) (lf 48049811) (lf 48049811)) (node (lf 15718443571) (lf 28495620126) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214411523092) (lf 31197024312) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33353271))) (node (node (node (lf 3359904261) (lf 198921) (lf 3359904261) (lf 3359904261)) (node (lf 60117669) (lf 11564216242192) (lf 60117669) (lf 60117669)) (node (lf 8740697655) (lf 14592710311988) (lf 8740697655) (lf 8740697655)) (node (lf 25475613) (lf 16380505676814) (lf 25475613) (lf 25475613))) (node (node (lf 53811845) (lf 201017) (lf 53811845) (lf 53811845)) (node (lf 7931188747) (lf 8738251655375896) (lf 7931188747) (lf 7931188747)) (node (lf 5911824443228325896) (lf 17069305270336) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64344805) (lf 15964957601828) (lf 64344805) (lf 64344805))) (node (node (lf 6203464102779016) (lf 200045) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 32124526247) (lf 34124365852) (lf 32124526247) (lf 32124526247)) (node (lf 32132931271) (lf 15348101308424) (lf 32132931271) (lf 32132931271)) (node (lf 62245581) (lf 16381591477316) (lf 62245581) (lf 62245581))) (node (node (lf 21649239701) (lf 45696558) (lf 21649239701) (lf 21649239701)) (node (lf 25414683285) (lf 24471694376) (lf 25414683285) (lf 25414683285)) (node (lf 36375) (lf 8174062599686152) (lf 36375) (lf 36375)) (lf 16271069753)))) (node (node (node (node (lf 75403) (lf 66975467) (lf 75403) (lf 75403)) (node (lf 49100427) (lf 26221279290) (lf 49100427) (lf 49100427)) (node (lf 24608590998) (lf 14178793331752) (lf 24608590998) (lf 24608590998)) (node (lf 31769177) (lf 16380504103944) (lf 31769177) (lf 31769177))) (node (node (lf 27017941637) (lf 220441) (lf 27017941637) (lf 27017941637)) (node (lf 31052357287) (lf 27418204176) (lf 31052357287) (lf 31052357287)) (node (lf 17071665) (lf 8949636793922614) (lf 17071665) (lf 17071665)) (node (lf 25473617) (lf 19880505364) (lf 25473617) (lf 25473617))) (node (node (lf 27824823947) (lf 214345) (lf 27824823947) (lf 27824823947)) (node (lf 62215845) (lf 28494047256) (lf 62215845) (lf 62215845)) (node (lf 8177645701662856) (lf 66649152) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62770855) (lf 16243073013798) (lf 62770855) (lf 62770855))) (node (node (lf 4974933052512019460) (lf 212349) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 20899323727888) (lf 6556271619103774) (lf 20899323727888) (lf 20899323727888)) (node (lf 13040392721) (lf 15348108648484) (lf 13040392721) (lf 13040392721)) (lf 64349875))) (node (node (node (lf 18106885) (lf 34291182814) (lf 18106885) (lf 18106885)) (node (lf 7821947101064334) (lf 55658068) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8739121689) (lf 12530331184174) (lf 8739121689) (lf 8739121689)) (node (lf 48733) (lf 12942920671244) (lf 48733) (lf 48733))) (node (node (lf 19667467) (lf 204069) (lf 19667467) (lf 19667467)) (node (lf 14103629321) (lf 6132958833949720) (lf 14103629321) (lf 14103629321)) (node (lf 30789702341) (lf 17066890424374) (lf 30789702341) (lf 30789702341)) (node (lf 6381115388755739682) (lf 12255731147824) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10884489743) (lf 217429) (lf 10884489743) (lf 10884489743)) (node (lf 16243074091148) (lf 21238922268) (lf 16243074091148) (lf 16243074091148)) (node (lf 14649952781) (lf 15420575760460) (lf 14649952781) (lf 14649952781)) (node (lf 17073763371208) (lf 25279102000) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 6565395) (lf 26212335640) (lf 6565395) (lf 6565395)) (node (lf 25146254995) (lf 8949633572697118) (lf 25146254995) (lf 25146254995)) (node (lf 15421267873936) (lf 14527771484202) (lf 15421267873936) (lf 15421267873936)) (lf 33484556981))) (node (node (node (lf 39654023) (lf 199939) (lf 39654023) (lf 39654023)) (node (lf 26147) (lf 10464704606224) (lf 26147) (lf 26147)) (node (lf 11056284949042202) (lf 28499814446) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 113307) (lf 12942115886094) (lf 113307) (lf 113307))) (node (node (lf 10342375949) (lf 208177) (lf 10342375949) (lf 10342375949)) (node (lf 31317118601) (lf 11977606847512) (lf 31317118601) (lf 31317118601)) (node (lf 54365831) (lf 8740317803096122) (lf 54365831) (lf 54365831)) (node (lf 117349) (lf 11429459545124) (lf 117349) (lf 117349))) (node (node (lf 23798817423) (lf 213345) (lf 23798817423) (lf 23798817423)) (node (lf 8468059663) (lf 24460160028) (lf 8468059663) (lf 8468059663)) (node (lf 8318658068976780) (lf 34146942036) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62772907) (lf 31724722232) (lf 62772907) (lf 62772907))) (node (node (lf 6414433838244998) (lf 51181596) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664323093) (lf 8741138678726686) (lf 7664323093) (lf 7664323093)) (node (lf 7755433910044820) (lf 32798468179) (lf 7755433910044820) (lf 7755433910044820)) (lf 65400551))) (node (node (node (lf 9808650761) (lf 208137) (lf 9808650761) (lf 9808650761)) (node (lf 60123813) (lf 23391656976) (lf 60123813) (lf 60123813)) (node (lf 8740695599) (lf 28501387316) (lf 8740695599) (lf 8740695599)) (node (lf 32815693) (lf 25274951700) (lf 32815693) (lf 32815693))) (node (node (lf 10607664647) (lf 219451) (lf 10607664647) (lf 10607664647)) (node (lf 10492233332311050) (lf 25004373016) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 27030030985) (lf 27412961344) (lf 27030030985) (lf 27030030985)) (node (lf 62245573) (lf 14318927126564) (lf 62245573) (lf 62245573))) (node (node (lf 7088659) (lf 201071) (lf 7088659) (lf 7088659)) (node (lf 32123999887) (lf 27412961308) (lf 32123999887) (lf 32123999887)) (node (lf 32132404879) (lf 25268633096) (lf 32132404879) (lf 32132404879)) (node (lf 17074789935) (lf 16795518953552) (lf 17074789935) (lf 17074789935))) (node (node (lf 11015690987656) (lf 51210292) (lf 11015690987656) (lf 11015690987656)) (node (lf 12943601780884) (lf 25008567336) (lf 12943601780884) (lf 12943601780884)) (node (lf 111303) (lf 8174200038640648) (lf 111303) (lf 111303)) (lf 6777679273082794040))))) (node (node (node (node (node (lf 9739) (lf 33484826840) (lf 9739) (lf 9739)) (node (lf 14864921995400) (lf 15417633194038) (lf 14864921995400) (lf 14864921995400)) (node (lf 8470687283) (lf 15415736565800) (lf 8470687283) (lf 8470687283)) (node (lf 108183) (lf 7330462296989704) (lf 108183) (lf 108183))) (node (node (lf 4758337233298133510) (lf 211217) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 5298136284355380230) (lf 8738250581634064) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062723103) (lf 33333243956) (lf 17062723103) (lf 17062723103)) (node (lf 58043085) (lf 11289873106964) (lf 58043085) (lf 58043085))) (node (node (lf 10615537167) (lf 215361) (lf 10615537167) (lf 10615537167)) (node (lf 61693611) (lf 14588952215576) (lf 61693611) (lf 61693611)) (node (lf 28104297097) (lf 17070110579776) (lf 28104297097) (lf 28104297097)) (node (lf 118375) (lf 12942122177574) (lf 118375) (lf 118375))) (node (node (lf 47000211) (lf 199029) (lf 47000211) (lf 47000211)) (node (lf 16378903745678) (lf 28486707228) (lf 16378903745678) (lf 16378903745678)) (node (lf 8389164252630158) (lf 28369295372) (lf 8389164252630158) (lf 8389164252630158)) (lf 32139746991))) (node (node (node (lf 6836920372497540) (lf 32831085) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 19528687039508) (lf 32803) (lf 19528687039508) (lf 19528687039508)) (node (lf 16929599868054) (lf 33330098216) (lf 16929599868054) (lf 16929599868054)) (node (lf 59093717) (lf 8317823746088968) (lf 59093717) (lf 59093717))) (node (node (lf 27022144137) (lf 218397) (lf 27022144137) (lf 27022144137)) (node (lf 8104935922943110) (lf 33323806736) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 102083) (lf 26891292726) (lf 102083) (lf 102083)) (node (lf 7931769028452512) (lf 16792824113172) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 7258857692533894) (lf 215373) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 49635981) (lf 15413596438552) (lf 49635981) (lf 49635981)) (node (lf 61709003) (lf 30117249096) (lf 61709003) (lf 61709003)) (node (lf 16267907625) (lf 25277529130) (lf 16267907625) (lf 16267907625))) (node (node (lf 28635900563) (lf 211867) (lf 28635900563) (lf 28635900563)) (node (lf 23802237072) (lf 6556821374921758) (lf 23802237072) (lf 23802237072)) (node (lf 30253883081) (lf 14522670142502) (lf 30253883081) (lf 30253883081)) (lf 16808995413))) (node (node (node (lf 39131781) (lf 33356385) (lf 39131781) (lf 39131781)) (node (lf 21650813585) (lf 30115952736) (lf 21650813585) (lf 21650813585)) (node (lf 16257413673) (lf 8738529486074926) (lf 16257413673) (lf 16257413673)) (node (lf 42571) (lf 15968188289036) (lf 42571) (lf 42571))) (node (node (lf 44898955) (lf 202023) (lf 44898955) (lf 44898955)) (node (lf 14107824677) (lf 8736602387921944) (lf 14107824677) (lf 14107824677)) (node (lf 8036632798268098) (lf 15418152484922) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117411) (lf 25279676466) (lf 117411) (lf 117411))) (node (node (lf 9575649051678728) (lf 217431) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 6589011471) (lf 13767268129820) (lf 6589011471) (lf 6589011471)) (node (lf 31863445189) (lf 17482160601164) (lf 31863445189) (lf 31863445189)) (node (lf 29153899) (lf 16380514589744) (lf 29153899) (lf 29153899))) (node (node (lf 8138247) (lf 21918923804) (lf 8138247) (lf 8138247)) (node (lf 8527424343074466) (lf 17063668121630) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 124627) (lf 29976719408) (lf 124627) (lf 124627)) (lf 17075377121460))) (node (node (node (lf 43855495) (lf 206083) (lf 43855495) (lf 43855495)) (node (lf 84517) (lf 11976528377872) (lf 84517) (lf 84517)) (node (lf 17205151229098) (lf 45676590) (lf 17205151229098) (lf 17205151229098)) (node (lf 128715) (lf 12251142054926) (lf 128715) (lf 128715))) (node (node (lf 9434638162336260) (lf 219445) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 12117354301576) (lf 12389923711000) (lf 12117354301576) (lf 12117354301576)) (node (lf 14112034313) (lf 48822330) (lf 14112034313) (lf 14112034313)) (node (lf 30726757) (lf 12942926962724) (lf 30726757) (lf 30726757))) (node (node (lf 28089588361) (lf 197987) (lf 28089588361) (lf 28089588361)) (node (lf 14910508559) (lf 26862452764) (lf 14910508559) (lf 14910508559)) (node (lf 14919441935) (lf 17484844955744) (lf 14919441935) (lf 14919441935)) (node (lf 16805844557) (lf 31187849278) (lf 16805844557) (lf 16805844557))) (node (node (lf 11960332821) (lf 42810398) (lf 11960332821) (lf 11960332821)) (node (lf 10844765592766484) (lf 17475986585630) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 45639) (lf 7328538151626760) (lf 45639) (lf 45639)) (lf 66973367)))) (node (node (node (node (lf 75397) (lf 128635) (lf 75397) (lf 75397)) (node (lf 7616011) (lf 47744566) (lf 7616011) (lf 7616011)) (node (lf 15986880039) (lf 26887622696) (lf 15986880039) (lf 15986880039)) (node (lf 8670640303869078) (lf 14311925772296) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 22722974343) (lf 220433) (lf 22722974343) (lf 22722974343)) (node (lf 5299825684776764422) (lf 12801182561296) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471207455) (lf 12806267106358) (lf 8471207455) (lf 8471207455)) (node (lf 65119) (lf 12942117458964) (lf 65119) (lf 65119))) (node (node (lf 21378702983) (lf 200005) (lf 21378702983) (lf 21378702983)) (node (lf 8245948290253962) (lf 20433633304) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31327621769) (lf 17070915889216) (lf 31327621769) (lf 31327621769)) (node (lf 27037223) (lf 12943195923494) (lf 27037223) (lf 27037223))) (node (node (lf 11415071251) (lf 213369) (lf 11415071251) (lf 11415071251)) (node (lf 6589010449) (lf 65073180) (lf 6589010449) (lf 6589010449)) (node (lf 13040393805) (lf 28364587050) (lf 13040393805) (lf 13040393805)) (lf 17486886587598))) (node (node (node (lf 9703941) (lf 130687) (lf 9703941) (lf 9703941)) (node (lf 10069194215795726) (lf 34134096960) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8739122729) (lf 17477328762920) (lf 8739122729) (lf 8739122729)) (node (lf 59093705) (lf 12938357251084) (lf 59093705) (lf 59093705))) (node (node (lf 7048439726935172) (lf 215327) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5513169417) (lf 10878086297624) (lf 5513169417) (lf 5513169417)) (node (lf 10353936901) (lf 14180672379958) (lf 10353936901) (lf 10353936901)) (node (lf 52837) (lf 22053682212) (lf 52837) (lf 52837))) (node (node (lf 7259959083209862) (lf 213327) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 62225061) (lf 17062863892504) (lf 62225061) (lf 62225061)) (node (lf 105037) (lf 34143796296) (lf 105037) (lf 105037)) (node (lf 12674634408300584) (lf 16243074062378) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 28635900549) (lf 51191824) (lf 28635900549) (lf 28635900549)) (node (lf 5514450355327091730) (lf 8949358694788126) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105347729) (lf 29979921446) (lf 28105347729) (lf 28105347729)) (lf 6705727369736931380))) (node (node (node (lf 51718789) (lf 33342017) (lf 51718789) (lf 51718789)) (node (lf 21650550928) (lf 83580) (lf 21650550928) (lf 21650550928)) (node (lf 5624718383880622104) (lf 14042147094574) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 38427) (lf 12116139991054) (lf 38427) (lf 38427))) (node (node (lf 53288587) (lf 203051) (lf 53288587) (lf 53288587)) (node (lf 14105727497) (lf 7189177199251480) (lf 14105727497) (lf 14105727497)) (node (lf 8036632797480068) (lf 7895068232945722) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118435) (lf 26356039748) (lf 118435) (lf 118435))) (node (node (lf 19499129481) (lf 212315) (lf 19499129481) (lf 19499129481)) (node (lf 14911036967) (lf 45636636) (lf 14911036967) (lf 14911036967)) (node (lf 31864494733) (lf 54065230) (lf 31864494733) (lf 31864494733)) (node (lf 28087851) (lf 16791473516594) (lf 28087851) (lf 28087851))) (node (node (lf 40185479) (lf 42762268) (lf 40185479) (lf 40185479)) (node (lf 92725) (lf 7473126884546590) (lf 92725) (lf 92725)) (node (lf 15725791765) (lf 25279637042) (lf 15725791765) (lf 15725791765)) (lf 126583))) (node (node (node (lf 3359904263) (lf 222127) (lf 3359904263) (lf 3359904263)) (node (lf 5263726380768838660) (lf 37763088) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17205014647962) (lf 12531120761908) (lf 17205014647962) (lf 17205014647962)) (node (lf 113245) (lf 14318921359374) (lf 113245) (lf 113245))) (node (node (lf 38083205) (lf 214327) (lf 38083205) (lf 38083205)) (node (lf 15966585310344) (lf 12527362665496) (lf 15966585310344) (lf 15966585310344)) (node (lf 14112033289) (lf 14595394670656) (lf 14112033289) (lf 14112033289)) (node (lf 30722597) (lf 8597240898675748) (lf 30722597) (lf 30722597))) (node (node (lf 28093784713) (lf 202089) (lf 28093784713) (lf 28093784713)) (node (lf 23802500751) (lf 32796) (lf 23802500751) (lf 23802500751)) (node (lf 6020685853485732878) (lf 28364553770) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12815647313021004) (lf 14320007159876) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 5047131659050690568) (lf 26213939230) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24340417173) (lf 12392086923304) (lf 24340417173) (lf 24340417173)) (node (lf 61011) (lf 6203737748031496) (lf 61011) (lf 61011)) (lf 16271594041)))) (node (node (node (node (lf 75399) (lf 33355323) (lf 75399) (lf 75399)) (node (lf 41760395) (lf 48842298) (lf 41760395) (lf 41760395)) (node (lf 5588619561984091158) (lf 27424495656) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765077) (lf 14318919786504) (lf 31765077) (lf 31765077))) (node (node (lf 22720877189) (lf 213273) (lf 22720877189) (lf 22720877189)) (node (lf 24606232199) (lf 17061789073424) (lf 24606232199) (lf 24606232199)) (node (lf 17062190623) (lf 25012237366) (lf 17062190623) (lf 17062190623)) (node (lf 130783) (lf 12943191204884) (lf 130783) (lf 130783))) (node (node (lf 27824824975) (lf 209221) (lf 27824824975) (lf 27824824975)) (node (lf 62218923) (lf 14039206893592) (lf 62218923) (lf 62218923)) (node (lf 8177095005538440) (lf 30097326144) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197991) (lf 13494293923878) (lf 61197991) (lf 61197991))) (node (node (lf 11422413333) (lf 199555) (lf 11422413333) (lf 11422413333)) (node (lf 20899323730984) (lf 34124396572) (lf 20899323730984) (lf 20899323730984)) (node (lf 13040393745) (lf 49365087) (lf 13040393745) (lf 13040393745)) (lf 17486885526702))) (node (node (node (lf 18094597) (lf 6885977045520137278) (lf 18094597) (lf 18094597)) (node (lf 5155429569463331854) (lf 27431598156) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255315497) (lf 7893829671742510) (lf 16255315497) (lf 16255315497)) (node (lf 56988313) (lf 12941310052364) (lf 56988313) (lf 56988313))) (node (node (lf 3938827) (lf 198949) (lf 3938827) (lf 3938827)) (node (lf 14105727527) (lf 39860248) (lf 14105727527) (lf 14105727527)) (node (lf 5840189336398889988) (lf 33333768246) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 54887) (lf 16377557605414) (lf 54887) (lf 54887))) (node (node (lf 10876100109) (lf 211285) (lf 10876100109) (lf 10876100109)) (node (lf 16243075667108) (lf 14589757504540) (lf 16243075667108) (lf 16243075667108)) (node (lf 10891856397) (lf 28507678796) (lf 10891856397) (lf 10891856397)) (node (lf 33481411241) (lf 25279098928) (lf 33481411241) (lf 33481411241))) (node (node (lf 14592727393412) (lf 12803740038168) (lf 14592727393412) (lf 14592727393412)) (node (lf 25146780339) (lf 25005945886) (lf 25146780339) (lf 25146780339)) (node (lf 14390073069712) (lf 28369310762) (lf 14390073069712) (lf 14390073069712)) (lf 33484564149))) (node (node (node (lf 10231303) (lf 31769153) (lf 10231303) (lf 10231303)) (node (lf 18979) (lf 66668158) (lf 18979) (lf 18979)) (node (lf 11052161375425562) (lf 17065815605294) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 113363) (lf 11289069373454) (lf 113363) (lf 113363))) (node (node (lf 3896777227) (lf 198961) (lf 3896777227) (lf 3896777227)) (node (lf 31317118629) (lf 11565305712664) (lf 31317118629) (lf 31317118629)) (node (lf 60658375) (lf 27697650746) (lf 60658375) (lf 60658375)) (node (lf 124611) (lf 31993184366) (lf 124611) (lf 124611))) (node (node (lf 21647138441) (lf 221531) (lf 21647138441) (lf 21647138441)) (node (lf 8468059687) (lf 24444431388) (lf 8468059687) (lf 8468059687)) (node (lf 8318658068976836) (lf 8741145926484052) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62248619) (lf 26355992632) (lf 62248619) (lf 62248619))) (node (node (lf 41758343) (lf 99868) (lf 41758343) (lf 41758343)) (node (lf 7126927893) (lf 8740314044999710) (lf 7126927893) (lf 7126927893)) (node (lf 6128982939130169364) (lf 28371417156) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 31247927))) (node (node (node (lf 9802355205) (lf 200969) (lf 9802355205) (lf 9802355205)) (node (lf 24337795717) (lf 7189176125509648) (lf 24337795717) (lf 24337795717)) (node (lf 8740697647) (lf 47218740) (lf 8740697647) (lf 8740697647)) (node (lf 24422989) (lf 16236883770382) (lf 24422989) (lf 24422989))) (node (node (lf 14038137640068) (lf 205113) (lf 14038137640068) (lf 14038137640068)) (node (lf 14376787499) (lf 8949357889481752) (lf 14376787499) (lf 14376787499)) (node (lf 5912387943877872648) (lf 26876088384) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61196997) (lf 16789594468388) (lf 61196997) (lf 61196997))) (node (node (lf 7330463521249416) (lf 203117) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32124526223) (lf 52465692) (lf 32124526223) (lf 32124526223)) (node (lf 28105870991) (lf 29966233608) (lf 28105870991) (lf 28105870991)) (node (lf 31871060172) (lf 15970885226576) (lf 31871060172) (lf 31871060172))) (node (node (lf 21649239689) (lf 51207214) (lf 21649239689) (lf 21649239689)) (node (lf 32932981413) (lf 8738253802859560) (lf 32932981413) (lf 32932981413)) (node (lf 60951) (lf 6203875186985992) (lf 60951) (lf 60951)) (lf 16271061561)))) (node (node (node (node (lf 83595) (lf 66975419) (lf 83595) (lf 83595)) (node (lf 12803069781130) (lf 28496930880) (lf 12803069781130) (lf 12803069781130)) (node (lf 33065624742) (lf 28498241576) (lf 33065624742) (lf 33065624742)) (node (lf 25473561) (lf 14311925775368) (lf 25473561) (lf 25473561))) (node (node (lf 27022135941) (lf 211229) (lf 27022135941) (lf 27022135941)) (node (lf 6415535501558918) (lf 27686640656) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17068593) (lf 15417615614006) (lf 17068593) (lf 17068593)) (node (lf 12391577405141072) (lf 16787446984724) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 23529856647) (lf 216393) (lf 23529856647) (lf 23529856647)) (node (lf 62215821) (lf 8740313239693336) (lf 62215821) (lf 62215821)) (node (lf 104011) (lf 33318563904) (lf 104011) (lf 104011)) (node (lf 64868007) (lf 16380511968294) (lf 64868007) (lf 64868007))) (node (node (lf 4974933053048890372) (lf 213919) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 46489257) (lf 11978427882526) (lf 46489257) (lf 46489257)) (node (lf 13040390673) (lf 29973573668) (lf 13040390673) (lf 13040390673)) (lf 65922739))) (node (node (node (lf 37032581) (lf 34291178718) (lf 37032581) (lf 37032581)) (node (lf 15277240431766) (lf 55674452) (lf 15277240431766) (lf 15277240431766)) (node (lf 16257413685) (lf 8949360842271790) (lf 16257413685) (lf 16257413685)) (node (lf 47699) (lf 25269661708) (lf 47699) (lf 47699))) (node (node (lf 11279883) (lf 207141) (lf 11279883) (lf 11279883)) (node (lf 7663276581) (lf 6555171302161432) (lf 7663276581) (lf 7663276581)) (node (lf 30791799493) (lf 17479207811126) (lf 30791799493) (lf 30791799493)) (node (lf 118501) (lf 23664291888) (lf 118501) (lf 118501))) (node (node (lf 6581131785) (lf 218453) (lf 6581131785) (lf 6581131785)) (node (lf 16243075664012) (lf 12392068042780) (lf 16243075664012) (lf 16243075664012)) (node (lf 5984586550283113540) (lf 33339535436) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17073763371176) (lf 13494296545328) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 8139287) (lf 42807320) (lf 8139287) (lf 8139287)) (node (lf 32664021683) (lf 14039999610910) (lf 32664021683) (lf 32664021683)) (node (lf 108115) (lf 15971283161130) (lf 108115) (lf 108115)) (lf 33484548789))) (node (node (node (lf 43848327) (lf 201607) (lf 43848327) (lf 43848327)) (node (lf 84643) (lf 7188076613873680) (lf 84643) (lf 84643)) (node (lf 25416263339) (lf 30110433326) (lf 25416263339) (lf 25416263339)) (node (lf 128735) (lf 11701386236942) (lf 128735) (lf 128735))) (node (node (lf 10342373893) (lf 197939) (lf 10342373893) (lf 10342373893)) (node (lf 23800924809) (lf 23393754136) (lf 23800924809) (lf 23800924809)) (node (lf 8106588688450694) (lf 30113579066) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28627557) (lf 12941584780324) (lf 28627557) (lf 28627557))) (node (node (lf 28093784719) (lf 215393) (lf 28093784719) (lf 28093784719)) (node (lf 14914706987) (lf 24981304348) (lf 14914706987) (lf 14914706987)) (node (lf 8318657665534092) (lf 33344778336) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 65918635) (lf 31993158712) (lf 65918635) (lf 65918635))) (node (node (lf 78361) (lf 34134096924) (lf 78361) (lf 78361)) (node (lf 15718443557) (lf 33327476766) (lf 15718443557) (lf 15718443557)) (node (lf 8600134121530516) (lf 12938087766024) (lf 8600134121530516) (lf 8600134121530516)) (lf 65400503))) (node (node (node (lf 9808654857) (lf 198925) (lf 9808654857) (lf 9808654857)) (node (lf 60115589) (lf 11976548834320) (lf 60115589) (lf 60115589)) (node (lf 8740695583) (lf 8740316997789748) (lf 8740695583) (lf 8740695583)) (node (lf 24418845) (lf 13490531108884) (lf 24418845) (lf 24418845))) (node (node (lf 6316368399) (lf 220475) (lf 6316368399) (lf 6316368399)) (node (lf 10492234942923786) (lf 8738526533284888) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 31327621831) (lf 17482160576576) (lf 31327621831) (lf 31327621831)) (node (lf 62245541) (lf 15968194580516) (lf 62245541) (lf 62245541))) (node (node (lf 13380115) (lf 203119) (lf 13380115) (lf 13380115)) (node (lf 32123997839) (lf 54041628) (lf 32123997839) (lf 32123997839)) (node (lf 32132402831) (lf 29979906056) (lf 32132402831) (lf 32132402831)) (node (lf 12886153764588590) (lf 16248984361064) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 7610840062175368) (lf 26219706420) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16792832795812) (lf 8738528680768552) (lf 16792832795812) (lf 16792832795812)) (node (lf 126681) (lf 12942114313224) (lf 126681) (lf 126681)) (lf 33485089513))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70f84fe6f984ae36e9f0e35785122069c1d36ec4fe6f98d671569c1d27dcc523074837486916e13f9be601a9c3e7f89c4a38b8d6670588361e789f67c38dba7108ede713a01671085523cea02d80cdc0e15f9c1d80bcde62518e82270896e2e58f953b7c94613f9be645b806a7c385524b9921a3a48a7a3b7896a71589c2809cdea3a04dbb1e784fe6f98dba7159c1e1ee9bce0c3a0230278bb20db4dbb13f8dba6f960177158dbb1ef9c1d27dc79e13f9be636e8dde3789c567108f3a3e58bb270787ba6f3483738b84c213f9be612b9b026c184e21348dba3778de21549c567108e7e3a08ffe27d88360338549359d16e13f9be601a84ae22aa00e1388d661d8a0132039c1d803c4fe6f9a0031e89c1d7f8d16e13f9be601a8dca7c3858e70752f70348549406c09e7e244ff70b901a13f9c1e8009c0212d85527f89c0e197865a7139bc23a481764bd501b8009c027f8a011402d00a2ff90194b7d3164b7443b10e84360135313467a01e7f052273a69c5146fcda23c850b342c8011448c6a61cb50bb10d88d12a8d0ba0044a8f2a88a8e33651074cb91bd437d0de44e44ff13f9c2d267c94a26750d30348c1d432ce223a050b73888e7d373d3024c444ff19684fe6f046330bf8f3212e921a48990b643291be4499312808876513fe00e1fa9bce01987d270582fe4419c563cc84ba70784fe18c865e13d84fa70090d27138e9205d8dce17e919646790b643191224b9930e47087668058a5e29e9c42252899e2e5a0233d888720ce60173b69c4d803d10671592f27108dda8038dfe713865a6f0863270090d243fce9212d817629e90fd803d10671592f27108dda25184be1408632196865e014809a70090d26f09c4e6f384b605d8e9229e8b9e17e8972465932e48651078009105801c0c61515ffb4cc91b17f2dc526f2819a3cb5faf14f854200a8d92187522338b9c49441dc2e700a0267138e9243484b61fb865a4bc9bc2710817629e8dd243fdfca17e50d37009fe27039fae1a390d20319bc9434dc027f89c0e12f86827eb86921518e3a71444ff7fe84fe715a02643444ff1e79ffa12f84fe140809a6f380926f080524bc9c42251a0067f88dda70b8632197a0167009c4e441817629e85fa7fa90fd13fe0227fe8dfe8009c027f89c4e3819c5644184fe36e8d7e1e792f2710894680184be01b817629e8eda4b992ee42d90c6465922217e89721a09fae2e58b9e1519bce00b836d7fedffa8099c4d7fee002700a0067f88e9270b865a6f0817680585fa46590b646ba00d4bdc5fa46590b646b9ff9436d0da4bd602b4cb9185801c4b680160271979c2d808dbc21969c2d4bcc4be0288e0a1404edf373894601b8a7a25c8f5a3b751074419c4d434dc4e1e784be38185020148092028809a6f09c426f390d2441ce9280150d37138dd229e89463b692ee4bc90c6434922244189720cd81ca05da005807d0c64634aff25380ca2bf8e3626f48bf22f9c0117dce9217d601b46590b646b872d3aaceee3a98eaa3366017700a013703868a70f600f70785527f89c0e7fedffa70f600b0ed8849801dc02800c63270b5fff05d85f17fec9321cb5ff74cc91997fcc94a0288e0a2655fef25280a238289997fad32e4655fe77f08ac346190b64b58e512adcac232c8ab57f8c64270b5fdf4ac9105440d1027f6d3164885fd73ce87957f4d2ee45dd31645d5fcf375807213848bf22f9c2d43fd0fe48681ca0cd89717f2ceda465932e4b95fc73418c4e3535fc312d80ae1ac851569ad10e691d34e455553f37b8e7954ec7160a5425b2fc915e4c99289095c25600a825954dd53669a953a2c6953d54dd5366908b226915597223886622495957efc86e22595dd7acdeb224d9ec97eed08a4299a3969acb362ca9a697edcf3a37a8f857ecc19a3ab861d48fd30a48f5faf6fd9c0e1a19c013a2cd263178b663534e873a28d7e3a15fab1c895bd7e9cd262e18c4e3075beb15b85566fa5fa33498c623545f9f3498b462928b052c3cd2a2c34a131bd9f9927dca1227d8c1d7e6ceba3c95f977e18f1d7e4d0464108db57e3df421228a3b10b804d28bca3a2fe8a2d7e2c94a2ec8e022675f873ad8eb23365f8331b84057dfcc6e1024e5f4cf9271396ce5e3578e597deccf62e9844a7ddd2767dcd3264515f6f450933e4ae5f6b21f89417d9ca422a05f633178d262d39f5632c8d497d7c35a1015f5b34a89aa2928b422c14b0f26a8b0d7d5c9aa7d4cd262d38b057d3d03e41f5f4b3498b5a3428d493cfd03e3cf87953cbceba1874f2b3cb8d923ca5f47455934e44a48cf31c8409103c42222d43fb1038c020fe48cb2338cd62325f430e9842a1225f3f3c18f0a0945f3b1bf854d7cdcdea39e5f33348841631e5f2f10c847d7cac85223a9f271d5882d7c8c7561f24c7b23f9f192f2cb822f28c7a2ea5f1f7c89f1e651885663c5f2358695ea21495d97c7c87a21898e57c6c3921185f1706281923365f130c387917c3c4ae1365f0b02381ed) (ReplayFast.packedGroup 6 0x32aa0417dfc1467df610b397931d04ac12a045804d841c42620ba10322d91db47691f74cf91f583fcb822568ba1475d34e47560fb3198d5183dcf0a83c52874d392862fc60f33f08fca36d53534d492674c2926583bc32a3d39c3d83ac0f60f860e70ca83d97c9cfa22169f25838c7561034bbf0d68bbd837cfbe40360db0c9844d835c0f60f55f2f34c9f2d834cc362cf8d3d80ecb8680e516b4859169833dd9276c87be75660cb3428b6235360c7457882e477d32647760c34c9913182fcfba3ec8db5814cbf244a934e4a1507b34b847e3359079455e05245560bb40e903636d60b72e390363d060b31b09e8d421cd2e40f908582bc22e2c160ab2e18d0e2ef60a72e18bbd2edc9762ed60a32e18bb5827c422113609b113a097450912d824c4160df9226118608f7d183d9059c37e71341630588016059608b3888de63a060873929015820cf0a3c58db581fc0f627a607b3db8f7a36d60770ca9be72e09be581cc76e232606f1d59ea181acc721006067215882d814d34e4ad604f34ca0430ec847d804cc726f0600f4b1914e113600310b821611e5c3f30c8b8270f5fff4b192114d2d34e4d25ffb09984497f2cfbe0ec9fc71db88417e2c3b27cb5c57109902634883921d5891622d91f64cf915a1185c5326a8a354ced33e4ce5c4f34888f21098461710c9f249cd2724cf923549dd32649d5c3f2ea83da707d2724cf912d705d03e703cfb6700cd2e41e5bf749c933e4565be72ea9bcf49d9326451844d6f2ce2241d5bc30e884016c1cb863dd9f8636d5b034b19165450d33e45052ff0e892fb3f388414bdc4167cc922711391e7455934e44f51c30e69f2d466cd267f151973ed918f3df8fe3315900d3b7c9a627a4e4310b847d136c07a1364dbb34389762ee4d672248c4a0f84aab3908e3e3074a8f3ae8f211d8d03e1a2cfce41e45ff3708fe2394451f1308e424bd44ff17f851e7039c3e1a084fe6f99c1e15f89323b7868917fc5fe8039c151a8ce022ec8f99180cde639f45f337a8e7d147c60270f868217f9c1613f9be612b8d6e1a89bf6208876271486e21bb9c026f288aa02b817e147918a4cc919a17c47633a68e8e700862e71346a31b686ea4899c01180dc3e17f9c161a8a01270f868217f9c1613f9be612b876271486e21ba86ee7009bf66f288aa02b817e180919e4c5918e359850d1d8cd7270f868217f9c1613f9be612b8e1a6fd86da1b99c026f288aa05f86024679316470a0021d846a32aa9c4e2a386a27144a8f70f868217f9c1613f9be612b86e21ba86ee7009bf66f28dba20880ae467a01e14746a32aa9c4e70f868217f9c1613f9be612b8a8e4cc919a36e9c021b786da6f29bf602b88221a8851d36ec4ae22a85f52a3dc3e1a08a8d2aac65270b4a8f4be88bf41a8efd1a8d18e41a93164bf8efd1a2c4fe6f984ae13484d6014807a01c806a3758dde7109bce6f09c4e7158aaa7e245ff70f868a1a09c1e17f9c0e24c88be81084fe36e9be51a2dc1e17f9c0e24c88be81084fe6f9857e1a89c021a28a8d1a8dc1e17f9c0e24c86a222fa04270784fe6f985fe7038dbb15f8a8f3b7a04d230dffa45c46a322f85fe70384ca1a986a27f248bf23088bd231ce2e47948c370b9c3e17f9c0e1a284fe6f988a612b88c62308a8e465a04d2a3c5fe70384fe6f99c1e15f84ae1e787ba1ef9bce7158dba2a384da465d16e4cb91967ff85f66f086667134a8f13f9be66c09b062a3604f70b9c1e13f9be617f9c0e15fa04e81460633fc8e51817c7da402605b31a8c1d815cc721014a8f3788dd67109c4e0278a8e7e2605313f9be612b84d61348dde36e9c55813c4fe6f984ae1f687d67159bce377807213751e7031854d461cde638b85b639f451312b91e647b932e4c0918645e85121438d5e00084dd810dc1e13f9be61ee87be6f39c5680bc4ca81452233808f8920dce9a1b0817e17e45ff70b88368159bf681680c61b9922217f9c2d712c6e638b85b6801522370784ca13f9be6154858e488854517fe02e700864e6f0817613f9be601a86527138e92375a0566fda05a1b99c1e13284ae136916e45c932e4cc919647a85fe2299c3e24486be23b9c5238ea00616d9c4a813a05e7f59c561efa041817dc1e1e787da2268fea715604f70784fe6f9830e6f387ba813605b80b9c026f2a05a1ae9c3d816dc2e20de02e20d9c01815e02e7009c3e1ab9c2e20dc4fe6f984ae194864e71388366f060530c387e67f5604f12b8dca3fc84d622691724cc91e9812c17e1ac85f9811ce1a3bf60433fa889980fd1264c0917980ecd062ef60373efa03331a8e76404602f1899c2d805c94629e897148ad2b248a5fe380a916d20dce9205d88367fa85f9431c9b201350bf1328d92368854e00b87993b7d1727fe872d36ec4fe6f9805201e80727109bce2ec830e0db4d6305b826a070483705d84fe6f9806a12b916e20d85fa3588e927c39c4e70b865280c483746790c647088366fd919a42f918a45b84fe6f9806a)) (q (ReplayFast.packedGroup 6 0x3e6ceca4164f8f3e68d863e362733188d5989bdf0e230873989acc9e2b662670e98315898d28649b607733f832a839895a81d52a343392a1897cfce700625b3178d49895cdee265625370783d5893c522212600b14ba009892cd063138d49891ca422b5623733aa235890c76e20e6227828a0a60d78995863ce7640260db3049015834c09e26560932928b0581ddc1e86d604b1488839805cc6a39d8a3230490117f3cd0a3525fbf3ef90117ebc9aa2895f8f3418d517dec0820228bb97d7c3b67cec0c23075beb261a0a16c1c3aa013566b3da9b054d3cd1a889533f33da18d4cccd22824532f33da07518cc7aa18c532734c9f8d4c8cb827de5317340a0d922fce1222f530b2149f214c1cd1683444db37884d94c0c4c67eb44b312ca0494bacdd280552e32239fbd4b4c56a6fa45f712d85f54b3c4ae7f352c73169f5d4acc49259a44673488465143c4b214352171309f391d9c4ba1d9476b12e87691d7c4ba1d7451712c851517ec4b617e496b251896925bc94625b497325189712ebcb822eb44d712b84d5138c4ae1384adb3468ad92eacb822ea4ba32e08ba111bcd2211b445f348845d11acd2211a506f347906d2b9cd1a2b94ae33468ae12b5cd1a2b54adf3468add137c4ae13744d312b84d147fd21647f51d348591d14a5d2c64a550e34b190e1453d2c645350c34c590c143cd31643c4aa34cc8aa1487d33248751734cc91714abd3324ba40b34c280b1494d30a494511b4c29119439d32643950d74c990d54aad3264c851cb4c991c94a3d33e4a3524b4cf92494a4d34e4a451f34d391f1480d2024c152a748092e148bd20248b50f74ac90f547bd30247b51274c0912535ed32e35e50b34cb90b135ed2ce35e52a34b48d79329d2ae329529f4a98ca54a6d2a232952974aa8ca54a4d29a329528f4a78ca52fcd28e2fc528b4a58bf1439d28a2fc50e34a48bf102cd0e602c50d743880b1004d0d600450c3430801188fce16146c4b2146623b0e48463348846188dcc3e34fcd1634f4bb73148d0e2ed4c7b3488c796f2cd2e6f260cb349a0c986fcc7286f4e4334c8e41231c4c2231483712d8835801c4c28015fb31319fb17f5c4ca7f54a1338e8a117d3cd2e7d34f3f1328f3d3cbc4c63cb450312f8501263c94a263499b25289993d0cb8e3d043172e48315152c4c2152454f130854d355cd263554d533498d51353cd263534d4b3498d49151c4c21514543130854114fc4c214f4bc72e18bc52eecb862ee4bc32e18bc1296c9522964993252899188cc18a7c2499725289952c1cd2a2c14d5b3498d5926fc94e26f461f131861d2c2cd2a2c24b0334a8b012c4cd2a2c4507734b907541fcd2e41f479713287951e6c4ca1e6479313287911e2c4ca1e2478f132878d7c4c4ca7c4622f0e888cd121cd32121447b34c847911fcd3211f448334c8481420cd2e42061fb317a1f982dcfc282d5c4b1309c497d2cc5e7d25f4334c9f41122cd32122622b26b8c1d889c45e3278ad92d4c9aa2d48a35888ca4a2ae621f01f8151886c2de05862173658e7d884c38620c5bcb3f29bc9883cd2a26a8c1d882c7c21f19de1881d1f6456600334ca001880ca0630761ff0ec884187ecd263428b5a35361f73ed901587ccd0282761e33d6a1e1495d2c649561ef37c8e8187ac3a210161e73d1900d842cc4a3d3a1128428ff9844cc4a340a111878cd0286361df0e69f2d876e09a0f461d73428b462ab51c33498492470611b0d6a119874cb6212761cf348837e1185fff33d832a827523b4c992392e9cb820caa09e7dd8ba5459d1667ff8941872e1a6250513b44e89ea4859241454d21645461c733d832a0f4a096827614f217a14d870d14683083d186fcfbe40561bb40b891a83860af34c89aa2d4a0ad1a2cd321a241e3078804d86dcb822e961b306e845186bccf686ac32a70f61a74509209868c9a627b619f0f9910d847ccfe847619b1268e896f9ccf66f9619731c900d864d01638a8c1d863c3366f9618b3ed900d861c336113618345791de20c50cf00492b2433617f0df83d985eca52336617703c83e185cc31a1135f1b348892a7c6476334b876185bcb820c68ba985acd222499f19859d142444527f4b1927d447d216447525b0f4911783091150f9d34e49643d30f98bd60f460fb349849283e4c873288c861136163830920d857cbd62f48831856cb8230b83363d58cf62ea4bb72e18bb5855c1ba2c8829136ecb8636e61533938c4203e89a62ca89ed853c71a852c8fa25061473008c1a40361431db92fd84fc22a12a60e730ca0e584ede3a29c9c7184dc39a34c848e11e840a10082160d1812946ad30a46a48db17988d984cc32a1134bbf2e18bbd84bcd020c9a0da7dce0960f6513333f81ba44c9f7211261132e0832a844612b0d7834e013612734c83b210c8489848c422836611f06e844920fca4a336483b20e8c1a20f611b0e8a1173168401844cf4e2ea5f8b34c9f89843cd023128f4e81d6043349a0f932accba) (ReplayFast.packedGroup 6 0xc803683c634f309a34d914c6f6150634b06e8299856cb463525dd73d59dd5803e4524565f7344b91421115e9f7db8451777d1428d25dd785683364a091d21f35d33047804d74ac57a76d5d0b0e18c3e7dc51cf1f2a00e47352174859d2a77787c27425d2b1ef87ba74c52177a79d2a1f19dd5322c046012a0f1115ce3a48544471118c8a115651741f90823f2a0b90e9cc160e983ae9458b05323cc8e439651b090a51708e804d944c096943c18607b650b06381ed941c4c212f85d5940c09a0288bb993fcd9a3698f2593ecd8e0088db20d88f8a82964f73608f2593cc54e3f28e3a41d64ef45892664578d2208089a6439a4eb3238ad9939cf1a7d364e326990e5937cc4a0f65f133138d069348f3a7c4a4d5933e0a2933a0a5936e09687c64d73e28e022ee64d3829a0a20c3a4cf0278361932ccb632e88d5931c1ba2cd828d295df42295848a4c98cd226e8b05295cc160eb8b06295804d930ccd21224dbb3148db992fc08e0258bb94d4cefa2698a424d4906d2fcd2662fc64bb37985d528ee49212184820eb8a3992de0f2420421b086822201364b304b811a01364af061825192ae0ba83ddc0283d907d929ce56928d2a6460649f3808db5926c43212064974afa235089c9ba0898b05924c42a0e9847d923e3c225a626710aa265840c426409a101922cdca89b5f730c98cea7dca12158dca422b751e358d91e28cf648718188c9920ccce41f647f10d87918a1c3ae8a1647b03d83d18c9cd0a8c958e765e8f5a639532b0ca8c321059329840c756245a10258d631f08a848541ee31e3548bfe30090798c7ccba32da31e70064373178b6635662c734689a68b164332d58f2586accf60e1a1a9905c41687363272d88d55898cc4a03da2a158dc39258d608f269a2616c0c32e90c51e36c091e17c9e43611b56372459f254cac392823a2394c7c9a68c9527f2ea927e1f2531b32d9c0130ecc023544baf30e9635273cb822eb926e4a08e5e4a190de4c783de2738ff92f2c37e823a1cd2ebcb822f28bae4c683de44a90de4a1932a905531b27289de4a1931a3fe632703da32591dc3920e1958d58dcc2e312963591cccee2ea49ff28689fe3074e2738a8e26307646f58f8c3e6ab646b0e183d9919c95a86d643333ca431918c606235527f49f91cd476c3861d5891a3eaa1ba476882d7fddff646c645f1088d02114641f9078a25916c85684b64577fa85f9909c32690964534508451913e09a0f5644b45391f90dcc0f20f4436b0dc801e0da64330e18f5a90c644738b854d910c01a0555ffb0df841630c832a33da2522ea926e4a09a464549ffa117643f4a4913d8a2cc2a8a263fb8fe913d90ec12601364378b88ae190cc85670f642f32c8d4990ac77e36d642721583d985dc89685d642302fa21d907c08a267641b2548cd9905c9c63fe64134a98011903c0fa0a5640b0dd8841901c9562ac64033388d3d8ffcf1a42063fb691a33d8fdcfbe8fce18a4059c024208f7a388a0b98fbcc1a12263eb7009082862901640e90363888dea36d63e7109a3e324784658f7c52617363db3f38f128f163d740f88d18f4c6fe3c9633b080a33a2b763cf39d90158f2c20211763c782e9c018f0d22e46063bf3c48f0636d63bb3069c0110bc42e08e84797c6c4167c663b70f98ad98ecc41611863af26f8c1d8ead0264a463a744f9a460f9a3478d1845d8b7c0da8b7a1bd8e8cd963e2639f380898d8e6c9aa2c06397105844d8e4c6fa7e6638f047839e815638b02589918e1ce02266638308084658dfc9a6891637b122a37708d823e01352170319215455d15634f637305083f98dbcfb641d636b05084098d9cbfa30584058d8ce6e36d635f382899d8d6c14e7e05fb71fe9fb620163570e684098d3e34e2ea635386da34f397a34b4ae8d3d8d1cbea2b663432558a318cfc916109a2398cecc9e1175f8f3139f8d8cdc0be17463333048b118cbc1ba8b562ff268a2fd710c95a33b9c4286d632b02589958c9c37e08083d68c8e0c24d3631f306847d8c6c9a6080a31a4d362538948ba98c6d23a27b63173178d518c4ccf20cb8f5a2ea630f0ec92f927cc9560c68bb90f8cc463d18bc625589f20f889e98c2ccce2af63073148f7625fa0a18c0cfce41d62ff0368a318bed25245262f739d8e6e26562f302d81558bbc1568bac02e0d862e740f9c018b8d266458616f3d1a16d8b7ce4a27b62db2ab809626662d733f9142492844a8b4cc9e2a062cf70783d18b2ca4e36d4f433f187763d062c72fc923e27b62c381483d58afc43212262bb02081558adc03a0d862b33c68b098abc9f249cd2722e8627f0eaa27d4d3d15e498934d0f8cbea3fa83e18aacbea27a4afb7e18afa29662a72688ae18a8c38621c83e18a7c9a62b6629b02289918a5cdf64045b072938cd90edc3b66c162930df8416117628f479845d2d4c14a31a8e762d453534d48ad58a2c95a86d8a7e49492798a1c3a60136283392901189fc7720c5627b380899589dcf46))) (q (q (ReplayFast.packedGroup 6 0x38e8b11412caaa1524da736b8da625490499c2cd8a3668e799c1c5ce23185e16f6cd9a2538da62549bd99c0cd8e3678e7d9bfce7a174635f06180b609240a3028a35d9beca42269a6f74399299445d1160a566f302685019bbc18609266eb0c38795150dff2980453f14f85420338aa98f7cc4e80ea27a97049972839f7a26543b70ed8c1d068c1a2187411b046a3dd9b9c4e619a66e317885ce38b9f359b7e68e3546257282a255234c30e23466db40f88d59b5cdfe14066d33ab8eed26ccbfe3008841049c9b20498a319b3c2022b666cb02d81519b1cd823688f859b0c83a21283aa1e566bf380809626766bb409902267466b73f390819accf3a9a263ab348a3a9184c61223566af38185019aac2322c266a734a89aa27d66a318187058cde336178669f247a1cd9a6cf8e74f63378cd81559a5d41a508804d9a4c45e07c8b119a3cbfe8b9668b3818f899a1cb0a2c489aa2de66833d38f5263e667f14ea0b999ec4be1fe667707f846595fc13e13b85cd5dec8fe23c99395d7e57e5d7977999cc016006824999bcc5e2d39c5199aca42080845e999e2e22b6643b3f489b67e94a273178b4e26a8a2628d808a90e4d6723c837e8739f4635958f763d8f523d398e963dd8f63d59a21998c4e6173665f2538b8a30765073638d9e39ea505996d6ee3939685074c1d2077804d995c6ea41d43171de83960c540d70e780d5994c4ca1308845993de7e7a08a6a7a25ec77b49ec629a9ec95d7c8f25d7664b28d8a2a37b899d991c0b601f8159990cb8233b928d49ccc4233e895a3d3811349c89e5043c10e00081118eac4268ea636b0e8a36998fcfce98ec3a28934c3b120848632e8c3998dcfce3f08791353cc5e2d38d4d98cc3b2121662f2d58d4e2fe8c022c18cd211e646733ba4655d7c8ea23d975d929c5869294ffb21b8ff986cccfe86c64270e1a42585dcc4a85d5c4330a9c41246c902246634f338a34d2fbc7c22fb646f2eba46d8a8cc4a8a8639733aa395982cd2e982642316ca42198ace22180645338ea451856cd0a8566627318a1898c4cc328c444db12b84d94bac06e4ba63533098ce28d465c3313a5c182dc77e82d66237e9a24a2bba61f38d8f2583bcd0283b49f72e189f5986da46348902671384262f892912beccda0678af9985cfce7f1661320187fa3ce8f85800c48e0e6840a8008129983ca42950660b2e2894e31c8fb630766077ae9c7e29e9ead875c94a254a1d5980cc4e341a0a1704c952369894e3668b567048b0597fcfb66d25d172528dae3628c5a2eea0a20d68f89412d04a3365c1308c8f222c05bfb4859d3e1e89d156f6cf222c452d36f69c124b49dc21609bf994ae52a19b65fb34b8b8a253a5e73f3a5e58e0c9228e05c136f69c12774855e78665f73389e9e90065f3108932d97bcc562ee65eb31c8b8a2538fbe979c3a230765e30e6a0697dbe2367dba121977c3b221265db0cd8cf64bd65d78729ffd974cc7286265cf23884e61ff65cb94e8eee3a99075971d1424ce8c8641665c33418bb922cc8e218184fa19a48af22c8ca222b6363399a3614cbcc324cb65bf3888eb236d63eb3188fb68fa658709ca5851c3c63e1c365bb63498be42598c996ddabe6b4908e6b565b33b18db5908c2ca90865af02f815196ae4a2394656b38b8541873c4268735b5316e9b516bae56a34b8d266baa5a76b6909e6b065a338e8549965ca1e0565b8f38b85496d5c422843591f248991d43fcdd243f5b5338b80be1525b3f3a485f96cecefa6a75b3338e85416bbc0c614f5aeb34b8d266baa56a42a9ac56bad09295a5ae33a38ed920ac82a6b89aee6e3855a1629ae96b8c82a1549b3a6cf85661659b329659ae16bbc552155857e1609b569659aed6bac55220a9b529659ae9967c0be151659b02f853d1cddff61cd659702fa59338b8545963c26a1ce658b099a5870298101960d0a2617657f243890223d974d246c92a2469761097c6f2097657b02aa56195dce3a151451b02a85196b3d09a42b90a66b35bab34a8d32061829e6ea64a73728e1292984d595cce12395656f02b86ce958656b34b8d26959da3a68d908e68965633868515957cd2a34b8f29956cee636d65570668f2d74acf7e74a6403309a4016eac0b60935b9b38ea005097cd2a34c819a031825d20ac82a6ea9b8e1619b3d6d2cc724054bef1ee9e0920ac82a6e6858e6ce482b15f859a6d2482720a8bee209415f31a8c7205765530179f0d953c0d20318b05952dfd23b663d33a88e3a2bca3d1951c06a7c34d5f3578d6e3b650fb48b90f9476c85647660cb319849a83265432698b262b6653f091a125943c07e0a7a50d94ecea23bb65372858dee022899974acc720d6a0aa74a8bc194ccbaa7dda11d8a5cde68a541970c28196013652f031a4f13fecfa23938ff994ac61e063867d74acfbe0e89bef40484066f7c08a37b8a162655bdb6f7858615b859e6f65bdf6f785921589bed6f7dd2a6f76527005802e0d96523158856e773651f) (ReplayFast.packedGroup 6 0x6896927a49984537ecdfa28c430b0c2843da49d84e4289851a45e91665b692312f84c2173691f066861da46d972a45d0a265965836139846425a5813a2c4963a2691317885d202f854d35ce02a441851a35c876543ecdc6277810e43e89699b5d0a24229ac5762e6d619d5d737659d7222a9d89100c40a10080b60208195a43c086a42cdf21405d6f3be9d6da41cb922e1836d777ccfa06e9dde91766f31fda6f1a40c0a6015826604168ff36f8e162788e55a3ec27e6f568f784aa039a3cd28293cd15211163ef02d815600682512becafa8fb43af93ca52e0eb8489a3bcc462fa83c627b4bbf3168bbda3adea678287a27b068e73efa24da38ccf2a2e64d73168d0e935a0a9a37cf9697b8f8977ac5869515dcb7729dea15b9db9743dd0e1ed9ded8ebcaaa8eb55cb5729f1d867cfaa20c5faf0c993312d0cb427eb4adf2908b220818ade855e19e85568db0c28361a35cb86a3566a7883a6a6a35cb8e3e568d339d814e99b682b2cfa829a33c7623f3861e3af907598bc22e98b849632c8cba2c18c1611e4c933288c92096846da32c39a1248485a31c05636f8a7aa30c9de25a6137098a8466896003108933d10ae13610aa001a2fc0be16c8545a2ec32a4cc68b710988f211966930dd8c169a4540b502a8b30e88fbe99468af94d8abda2acfce8ff68332148941991ce6a398a0b9903c3e6691a8318cec7269035beb0809a460f990823bca3395decf763159be95d7d77a5d7662f125a62d3fecc423fe646730aa4653b0c29e99141a33b081a1273cc46273653333da53193ec04693e65c7340a5c593bcb2a93b53532c69351916c38691662af30aa2ad81dcc3281d68a73f3a3c5894cc3289463338cc908103bc0ee27a68a31f8a89f3ce8f95836cbfa836689b3d699b962dc20207f98b5a25c8fe2419875a24cb168d3688f03ea1a1a22e536022899a3809011a21c32e8d368833259285a1fe362176687b38e8f25a1dc6769b58669a1ce362178686f181874219d686b1e08841410d042411a3627e48fba404683f3c6a83d35ecd7a3d7686768e908e68d4b272c999e5a18cb4a0bb685f650886a604411b1d18119a16cc5682a68570f99a46080a26b11a84662faa269637c722542485b63795ce21695dd9d5c1fe9d568531c89889906cb8a9066847a1199e5a13c3a2210684b047a1e9a11cb3e54a667b132a679a10c1227e0683f08c8b4aa0eca4a2c24b2f2cb9959a0dc0da101483f34a883d262c98a2ee6833080a33b8ce8bea2b863e3109a3e1a0bca4a2d0a399a0ac0f60a56827036a1e98d1ca42080a3458f8c1fe8f842eb1d1821a0ba66579958849a08c32a2ea681f00880460d8681b299a6412f1e0a62f18c527fc6817830a17d2c9cb266824dfb37e899d619c8fe6196813480919189ecbba89ea0a5a03c0fe35943170d183159f0c7429f0680b85ca0a5a01c6ee8c0577b2439779a00c76e9e967ff33f93319fec4160c98bc99fdc4f619a657b15aa5799fcc93276067ef6919c4d9fac4ca13188c99f9cf1a8e667e33f390862138a1223767df48fa1a19f6c0c615267d737e8df682861830e4892685a850a86067d302383659f3e09685f67cb1398606238866d824cb4a8244e4f3939811881e20622e67c702d804d869e1a611467c318186699efc1ba25693215c3c05e13756fb5c396f225696f90c5c4360c567bb22388665fc67b7633872255467b3050874a10285e2173839e91167af04d83520fe638b2a6a38935ecd7a4c3666b99a84659eac7220a56787238a785619c90661952974a591f985ed41a508a17a9a56383109a3819e9c8e292167a31c696858dfcb1a8df679f1488fce2125fab7ea94c18beca428be8a819e6c8922f2617b10ea1799e5c9869804ec7293861a3b1679324188fe61e52232ee922282963a70808a428e984518d0c9a28d0678f18186714b4d2d25a1678b2bf8c1d9e0cc2e3d5a7819e1c6069326783105933d572c86621f889257257df223887e5f7677f23f992d647c92a647677b256a2299ddd11e4a06773650886e604676f650885a63b676b290a74988acc2e33b8ba13f4cfd288a67671c998459d8cfce42149f734b83a23f389f627e9f819d7ca422698b1a0838ad98d6c3a28d66737317a7359d6cb227d967571c882919d4c2022908cfa348842623c90261198bda4568be24a3674f7b78a7a72262ff255a2fd9d2cb222b6674730290759c4de6e18a9e4980ecc4e80e66839c4a682644674331789aa2d38a29431c94e43158df2218872637673f148a24181fcb3681f673b313a4be8f7641f2d389aa317a41e99b666b69a8291998c73e9984bdb3488a420808b2299a845e2f6928e45667372d38d49466cb5646667333798e799cbca429906663148a6619cad8be1c69845984c80637da61161bc90623f986d9c9c5221d187019c8c5e619a529f499929d891ca420f992922f6a2459c7c0929ab63a335fa3a19c6dde27a687ae74d67173628dae3e267139a08f566ad670f15389b6)) (q (ReplayFast.packedGroup 6 0x650a9865d5a77e30d9966319841602c80ee61c9fce6548cfe06e84528e9913e6569a463c6846607ca42e2c241f707c8f1aa5e40ef5ac841669a81baa8340b309896b2650a98664b97569df8c36659841602c868207fa3e21c89a6a456916206d81ba45091f6499911a654a7aa2d68b46653995a09589a60389cd6732a6ce19486421898c9a3209cee72b9cbe22d85ea82740b35ac9942a61992e5d5a77e30d9966105905e507941603b81b606e81ae6548b5a2d1994e65689a6080a856a2d913e456916247d92662b8a6ce3a58c9a32088ba22da09e17e82fe46791a64309202038838e81180b103bd942a61992e5d5a77e30d996665c96b2105941e5058d02409a45e44f914669191f2a15a61a48e846671388ba65681823a781f62f58bea0e285fa2d18b4e467995265390c225780ed69ae67669aa7558e9c41606e8b228e96a0f3528d0a65469af7d29951a61d03e65099724299c0e65b691b8f891e69174c375d5aa0e30d691703684e69b84c37a4598725ac841634b941a508a91a41d8cb64078cce40f903640e997264b90a2247996e97fa5d28d8a6463d1994e30da986a6b8e828ec83763318c7238969875ac8cea4569a46450933a4ad84524168d3e06a8eca29c8b162ae9951a46cd36a61a91a65b6987506942297fa9ae8f1ce228f1691734d941a5089972a458c72a616a3742a9971a8cd972a8bd0aa6506a2b3da8f768206a0f3edaa0e65b6a27050840599dc90699d6a2308aa499a87d0aa6596a1b31a9015a85cdee4016a134239971298ca624166a0f4289971a82ccf69dfa8b9a81cc1228a6a0364ba9ff7059975a7ed142a7de1f265c69f32a6a511a7bcaf23ca42f70e682f59bcce069bc68c33ed931a7e866db13284c220e6157371a8c17f0c4329b64d6f80a9fea7f08d6e12c4ac37969e361ac9ce1145cac21454adb290a1562b669eb3798eed323cd0e25d8aad305c24641d8cce3358b1230584892b9d162499915e34889a60838c8e2b9689f3ef8c7286f900e37aa89da79c3960d1a069a78da324289a35a77cb722ed8b75062c18a07b69db23f88f264c689ba2699d54c4ce924c469d713284c623769d30e68479a73cfa20e489163108202109846f93b846d637d8ca1c8954d619d8de61c57b352990a6525574f5d2976e1d59755067c19e094573b5ce97ca3d697ad5cecf523d597b15cdd8665ce974e23b97355cec8ea23e97399dfc8f29df65e734ba5e57cec39e7ce586723c98655c3d8f668f9a1e3d698f1280ca0203089bd377cdde5c369cb13084c61c266839a09ad26438f5a6ac661f3079f8698768270c6a825a71cc4691a69c33ef918d8a0c9a63468c462e0832a33da2520f58f4644a91364a1923e3e7a2828684c7f0e1a4260c9912a44b92864508c9631f844d4a2d1524a269bf319849a8da605b3a08e7e3efa0590f7c86a03c83dda6ec58a15c9dbd882dd368829ec11eddec21ed9d35a6de9b61ea87be77669b777887b27a6413b1708e81048c12204e8613013843a18462af2cd895a8ab69b32698b2a0809f25a6bdb4a37aa5d1a6ac3a2101884a04581468eb69a7105a1e2861a7ef2f5a7ee44f618733da185877c48e87769a331c8fb60e68d32124a04232b8cb632e8c1e8db8afe11e699f1248d75a66cc728f3451b017851a7f89f0da65cdd695169932698c4a8b1928a3fc90de83a698f3ef884188be01288b80820db6723108a45e22e81aa9c8698b3e8a181a61d0828629c024058f1637aa0b9a60d0261035353139a3621744c9334889a60838c924d4697f6c18db5a5ecb46a0e5fc719d87ea19c42f71248c660bda8c947fcfbe7f1440303485450f6cc6287d42f7100847d082c38621c83d906cc8f22908cfe1058d224a48ca64a3913e45a91fe4978452827a8b671388ba8df806606c82f60828836468d0ce46869773188fb6401623b214916688e63df3419f7a8f769733dea96f3799009a5ac3b284fc47e84f84899fcdd9a9fc9d914c4d31212c69673ed908196dc6f238ba00596ccb8a2e38cc2331a5b17a9dcfa76c87c27645e0b37b89994b3ca6a275896935dcc6635645eb1eb82fe12e92ce45b91061d7876617a8d7642c58d76b3a5b5630c3a231b8fd1147c51e15280ce30744e37f484e162cd8b263598c242998a5635d0aa42898ad62cd8d663190ae62c54ef29e94ed1f1c7c67449e0a1ed9dd91f1c7c674b87b275347c71f187ae7a9509742590a255669630bf8339a57cf321d9695b37284dd35cc81235c695746491a6145800617e69530eca302a53ccd6122694b243933191ac86291a6947125a43511ac39211a625b2d9a259a50c49a81060eb311a0e9431cc6e431804e0488a294a7c422409929da4fc0b692b693b09183b23f3a3022128f1280162cf8b3a465a4dc32e8b3a3118d1c3e669184168d162fb33fa03a980831a255a2fa111662f2d5a62da4cce028ca692f31a8c622de692b00b803a09464ff1bf845638e825693f8f2a3c9868a360a0b96b3dace68e9096) (ReplayFast.packedGroup 6 0x112995206e8cfe0de80125d5841602c95e66599e9e88d444b54280125d5837a0e2996202c95e60df8f465ac8bb66538c4611283d60c6a03a410996648ea495112d50a00497560de838a6588f462ed96b210580b2579837e44aa0c269192be8f2845e88d995a07c81fe6599f9e2d1987280e89ba8ae84fd0e2d6b210580b2579837e33d832a30c83d644a912e8309a464508e5e4afa3ca0a3a11e86da23665681aa65489566598a4a3428b462ac437b5ac80125d5841602c95e60df8f46542837a0e299620ca8c320f5912a44b9a46450845e09b828d0e2d50a3d18b1606ba24a659437b5ac841602c95e60df80f60a08276653845e45691420a3996206b8bb6659995217aa0390a3ccf60ca8449004d94200499623d199723d3996e0a3aa1d0ddcfb680c428f989a041004c37607c8f465ac80b2579950a0e2996630f992e09181ae88d92be4b2994248ea0c24479866004829206e995106bcb3e2cea619004cb963d196b202c95e650794162978bb6410994e0c680f60a383d20f581b606b8bea0de8382a3b801227a8dc248b897164bc0b2579996630f8f465ac950a50794166568b2ea77a2364ad92be4b283e648ea0c2447992e0c6a17a6548bb6343994e03da542269a1a2a0a828e0f483d60f88a462b8859a3708e1239481b60de8382904617b02c95e65aca2364b2911e4ae924a4ad83e606e8a42257a74a983828e25589a265380da3148a2964bc0b257996b22cba2364afa0c248e92ba49292b60f9995a30f8f464109952257a60e255994e3148bc1410cf4602c95e62ed8d0ea16994e65b80f60f8438b3d1a60280e831a2558d06313837607c96b2542838a111914a3b7911a656824665098660a48b16352438b3d1a03a0c6a60225583765ac80b2579950a506942206e99522ed994e03d838a4518ede830995a0f4823a090a8f6638887a650438b3d196b280e831a0e2a9f664b438b3d196b280e831a65c8d021138c9e650950a34c8d063d1a60280e843265c80b257996b206e99522ed994e9e5809e0c68c4e2e183765069422429996e0e2887a22298e25fa834e139a5ce410877e336a17a29380b6031a87d0e2d50a02c95e603d81f20f4912a44d83e6446838a091995a2caa29d0e2d50a61ca07e9ea43773d1838a0dd9052863996d44ed13a0f4618f65092434299971414d50a414992e980a03a02789563418c4e4908ede656a15a3529cbf8959009490d6b29f9a039414e03a0c6a6022558d065ac80b2579950a506942210c9cbe11181ba6548bb6414994e6568c4603d8b2a26989ea48d9242437a6ce8af5cbf10c994298089563418b8634c950a506942245292523b7995a414995272fa07f2c5a24972fd6b206e8cfe2a08a3e336903e72f5ddf02c95e626889aa6538c4681f50533418b869e5a97a20f9f9e38d9f913b7d14a494914648e80b257996b225799522ed994e31180f62ca8edd257ccfe06ea7590ddc38a3d196b202c95e654299622e08cf60ca99420dd8cb234299726548f4e06e996e111913e451914a49d9252919994e7d5995a3468b222908a864149292108992e34299525ac80b2579832a06e84464519276919994e90f888a86397e90ddc38a65899423d1950a257837665b5c43392a7dd0ddcc6202c95e630c96b20ca8d3250694223528b160dd888a403900a5fa8c0a3ec8e4a39d8e6e8d8994e03d9c426548b46293995a86892364509ffe64b84324108cd90ddcc623528b165ac80b2579832a77799769df994e03da1c68b3992e6548b4665683768a0677f3188d4a5ac80b2579832a7d28b4e654995a06e8a42805992e111a43f02c95e65ac9146830a0e60ddc3768af60173478cf62e084227ff902e90f5ddf02c95e65ac8fb68b9900664ba1c603d80f26538e765fa495f6588f4e65c438b54299660e28c36658895e64b96b202c95e60caa3522558cea30f8d3e4afa0c23d1a2be0dda0e60f580da03d80f265397ea8058fe665b495f5ac80b2579832a33a8c3e34f895e4ae438b659950a30d96b202c95e633a8c3e34f92be830923a4ae91423d1838a64ba77e77799522ed994e03d83e265ba85a9f9c31aa7d43e30f8831a0f483d63faa8ed777d6b202c95e630f9dde65c677f02c95e630f96b2343997277799510e2d9668af8c1a0e266cf0dd8c025ac80b2579a0a282989560c683d68cb80f6986d9522ed994d0e2e2e60e26047691a3b102cd94202c9cbf72f9975810d09265d4c3730d8b3e653442b31c842935dc49a35d5ccb45a8b823295cbf424997169ac136101505f07f8b09326cf7e2ef4c372ce8b2e7d699512c2c92e119495fa7e96b117ac31a847438ba84997502cd94202caa3665941b337a8e263a040b302c80ef0e684928108cba11f40b35ac941e505975630d9966650a98664b80b2542a0ca126995265c9026429996e89c9f8e90d8b56658994e6568b8206c40b35d5a98664b8c366598c665ac80b22c58d4a32c8d0a65c995206e8b222cda91a656994e9f9987102cd6b2)))) (q (q (q (ReplayFast.packedGroup 6 0x995a8bd8c8c35a112631b03d8c420dfa31a3fca321904c3b2a39446f080846d8fbe4ee4398c968f263cf21e832e85f60d7311a0d58f1ccf60caa9498f0d28649ba7798c8c2022ca89a60dfa32283a63af33ea3a58e6d15a450a1b18e5c87200463472d58d758ccccf684c600f33f81ba105a00e31e632b310839293b511708191158bbe15a09562cf434a3ad044cc2a2568b1a269811186ac86286a62af0ca80f6919a7768d2626b06ea919894c4164cb6237892a60237b8a0a3a051e7105a3964798461870cfbe307602733ca02586ee0960f55f2b4759f29742c85674261b7020a2ed863c9227eb617b7f484d9455ccea105915685a61632188386855dffe825a0e584bc062855612b3df8361841c03601283ba997606f3159015810d2be83a60333ed8c6a9919015789de261619e11809cc2a2ea5ffba6e9bf17f9cfb68f1a9657e7de1673186b27915f8b2bf8489264c09e2645f530e1a0e97a7cd027eb5ddf12184823068cd67005c5b105a1e165de1ba10891fa453a18565cccee8ab596f03ca1d9659c41684b596333da8b9656ccfe8e959530c99d41653c8ea81b592f3ea839223f902e1d5a105638c4160dfa12d61ce09691a4bcb1058bc9619cd1a2ca80f6a64511703d911683a4ce73398d3d2b7c7223be8add5facc462698c7d5d5d8aa62f96b342a98cd579ca9a895550b3fc8e59508cdee8ca541f38585767f9541b1baa575016c3ca016810935cc2fe35c4517385851518ccb9e01b86324ba541705088cd4cad0a66a34c8f1258c8d4c8e3764c952cb1259f894afe16225052631cf8669490cc5e2d3a42e8e65237497915a89a522f31a8fbe8f35167378896e8f084d92d0cb42919510b8138cd61a24f378138cd68c04c8f08aa63130dc4aa129839a8af4b3f23f88624ca4b2f33d832a23c93312b8cfbe31ca1be809900d2b5c8f221991668cf446f0e48faa24a846d2a8c9a62ca8ae10e2d25e4988e5e477a15e2ea421323f891666441af0caa1b502ccaa24428211004d97206b99722cb994265c838a6588ad632d8d0a6548b3e81096b202c95e60ca80128dba43689c8ef26538b56919995a2d0d26e0f9a37d2cfd6b202c95e60e299620ca9972340801212599425d5aa0aa52a9fd2b5d9722b58b2f65b90a66504ad7004a25a653838a658997202c95e65ac8c623548d4a1258b626509756654837ea38893681d438b65c801202c95e65ac838a341a25a8929f8e6538b621258c46650975642490a60df841665d996e3ed8ad6638887a84b4ad73418c4e3dfa602a85a22525dc31a11241afa8b9965004d41a508950a2b58b16004a24a6598c362cf8b3a2cb81ae653995229289aaa0b89763148dba3438c8e2d08a2a2ac8df63a88e227de80b60618db69a5a12a3cd83069a9401300496b202c95e66588cf60ca8c322ea9282454922e6599972428908e87caa0265b522f65c80b25798c3200496b233d832a2ea92764d092824548ad62c5950a321844641681aa06e8eca6548d0a7d28aba6538a4a2ca9959410ccf6a084ad7650838a5ac80b2579950a410995206ea18e65b8c6248b98e20c9887a111913e451914a45083e6830925248283d203680f603c994e5fa8e7699b995a290895e2558a32268a74a2b582723bc894241aa96665d522f863996e54296b2410995206e838a00480b2579922e48d996230ca8f291c52370e2a18e65b8c624108d068928f7e829a0a20d79cbd48bcc6202c95e65ac831a0ca99623418f7e829513b0c9911f8708445410d942410924265b50430e29f4a653922e6588c4e856995a269950a02c95e603d8d0a65096b2410905263883260f4912e4509972424a1f2a8050533118f7e112a0a20c6895644e504348b99620e28d0a5de8c4e856995a2e1911e54280b25799f4a65380f641099423498012506942221e98e24638f7e1128fb23ed8fba414835e0d3997636d84728dd9f8661ca3ee3be9c5948bd50a02c95e60e29f4a65380f6311994200496b233d832aa08a25249e92822fa923e43789ee0f48e4a224996e318901665c8fb6810511f54280b2579838a7d2994e03d8c46342994200496b27e38d526588c6233d832aa08996e4a0889243783d1410c38a004950a02c95e65ac97561279ffa7e399613b7e4828cc4dc30ca8c3294c45eb06e8d06313a1b2451a0c20f5831a8f7a73a6ef44ff42c921a25c444b3dfa8590e2ea32659437b00a81ed004d6b202c95e654280125d5837e105837a0e2844a6598cea88d92b64ae9a46450845e0998451112d50a02c95e60e280f665380da0de80125d58f46a6b96b210580b257981ba11299620ca8c324c8828e255913e9d0a346656444b5ac81ba33f841602c95e60dfa60280e89560c6a32e847915a4528ede117925265681f22a08a3e7d5438b0de96b2004975610580b2579837e3d1950a0e29962112995233f81ba13fa60280e89560c6a32e847915a48d912e4528ede11783d6494995a07c8c462a09dde6538a3e7d444ff54296b2) (ReplayFast.packedGroup 6 0x37a91ee29d8f91808c7e65d19b6215f9b1a01c87be6dfa95a45e91ee6d89e776df99033fc893e22858eb5d19b6215f87be5f657473d99ae61f99b1a01c87bea6b9b4e5069b865d19b7e372858ea568e1246092a6818574750684c23328cc62e18c0e38ba5366d49c4a194a42e6dda5b237a9b721229b8a2e798ea5d1890e6404fef2e1809678295e62708fdb6de828a0434f671ef8bf61f98c0e03684066c683ca57547e71ef8b862e48fee6c2806a0db836a020809e0ef9ae66dd858a37884de45f90f69629b121f99b7637887be6c2806a16284de45f922aa6b9b4e1339b82a319b7e71286711f9c7be2e1836a0ef8c0e2fd8b920db80821029ae6162809e6dd8de23fb9b0a01a84de45f90f67f7a58a6c48b861949b6209f8102043800627581c66de895aa6d47bf1e787ba1ef87a26c69b8a6d98f666df858e3fb9b0a2e4a0221f99b763f69ae53fbc08ea414fdba619b823d99b7e277a7393d9cdeaa3547e72e18b9202087e60db4a773f5889d299c9722998a763d98f624098fda3fba6f5073cb862e48082a04417b6de8b8607081ce05b817a29e9e766c4a9b70af9541a6bc5063028c0e2129b7220680119f1c07e2e28b92061a7c5a04c3f20d9656f2e18b929f44f03386a56ea048f01a64dff29bca0a16a2cc2a2e859ff6a299fda61cdf6a35697b35f8d823c860ff30aa0fd5eed7ba42a97c9a43dad69f8d0926b45c5331b814e714620b214801134ac41699a4af734a8c062bd8cd96a2d32a6a24bef8828bee74487be753570b5ca8f5a5c2590f64398ee42999119ecccce8c0679b1369dc27b9673b29e8079506c5b25065d5f0c38365755d5461c898bd754dd5e754893275563d710ca3d5485c1860aa8af2031921593fd03e83d50fb01890f9772c4c293f407b01e9dc9962c056962420b3128209044ccee044531f311931d64bc85264b516701e916506bcc3206b63df313a3dd4b3cdd24b366570aaa9f18d7c29e8d7504330c90416f6dbda10f5c13704843d5decd0e5de61d7875843d8dae36a9ec648f312a7998f6d03e9f86247346a2458a2e3da9ad606f3f3a65527dc35a27d5e7733ba289789cd069ce591f243991d786cfba38b9b49774cd7e3658fba399a06e3e5512324e9121772cde292384d9506c0be5065b9b1bf9b99770cdd67c35dbb1a3817e6cf498b343898976dddb679d9dca15985767745db776d9e2615f858e7865db776e9db61669dc179dc5561589e75a3dc4c600680420668a399bfcdd6954657f13ba57e9bf65571bea555a3cc0121429851885cd8688568ef7cb8c1a42167cb1cfa7c9305cf1a30568eb3c682463b768e7139a445743c20e241846510fc43e74394598f0cc2e2e08d1a269a3c14c7cb2a4c76717306a2e5926cfa20e192851fde0a21fd8bb9520c94a009804a0d8a7162f04c3730da499497c4328b98c1a84f44438df925e4928cfe2908d1a2568b4299084422a05433105846510fd45a525843e50c948270594b5a2fcd0a1259fa1a2ee0c291a68370c6a8352c2c20e2c268a30caa469a1fcb16491ca42491685b33aa131a08c4e6175631f123839a8c763ab123839a7df5d0f42994a55ecc3b29e7443f10f97b2516547708aa9d151bc68a0eca94d485c6fe09447b33df8bb51ebc7ae48587aa1ec9d0d4d5c94a36b8d8a1fea8dd3e6e9b6a3a4da705081463a0443f10f945931ecb1a4914bdb84a94412c7c37e2f6443f5298b1e4e093fe349a5ea00493fea0893d651d8c7a229804a010843e0e490263498426229894a2548b8a51b93ae51aa3ca3408d0a4568da6450933a917a62606a8f463e68abd31ed0261098d1a2909356990915a31e535733ea75251f894a9708d060c6a9424bd9355491ccfa2e0895a30aa3aa491926e29f90562e868232c793824ad94b6520d092529546f4d7a0ca51a541712394154adc39a9824b1f2c792b64ffd48a42a94a54adc3be318a7de84a92b651f93aea0880114adcc629f78ce70e180112c7d3d62c790aa3399489479c7222504ce70efa12a51f8b2e4eb4b1f0ef93de2c7a12a4ee8b2e5204b1f0599a464ad88f20df94765238c3e2c7946e4ee8b2e33a91e65209fae0c6844a4ff4b1f2c78ce5a0ae43e4cb5c2303f9c21a08c862855643f3d1a62584ac94a009804a970a12a980641b1c888622505bfb3df9bf977bcd3210ca419745cd067455bfb316a43d1ebd2166fe87a61eb9ded9f9c5c6a4367df3efa77f34c83b2997677b30aa1e132fccc632f8c1d9ddce8e3758ed67f4a5519d2cf4e89466cf55597c60809aa17dbccea7db66a723c99d19a5cc4a22198e1986e502a42660f6b5a5774299ad922fc8be48091a5950ce06a2865330a187395a6e53262f56932d18d555a3d68e5a4895a5a661170d6a11594cd8ce42398d1911c5ce91185e1505c39a5055f5f7d79f7a05449832608db579dc55a79d64971d4840d35ed04206b8dda35e64830eca13e335a25d91cc95625760670e187568194fc73f18786210643f0d68bc190bcfce)) (q (ReplayFast.packedGroup 6 0xbedb0a6db80066cd8cc232b92f21979b762af9b8229e959d072cb862e4809a1fa836d070db4e02a805605c9b6209f85960f2810243a81c20729b661e98d71072cb8e2e48c0a303884a1e441c305c9b621659b6e0019b361e787d235c9b6505ec0066cd865a6db41730019b361909b6d043c69e95e408b37b8a29001db6a0019b6d002cea23c94007001864e00187e61efa9ae6d38c0a3038bf66c2806a0029ae6162808a6dfa95a45e917e47b90f60439b1a10183ca9629b121b99b7205c87da6e290123fa88a222788fa57041736dc8cc63028c0e6d98842203a52e57b95b224295dd043db7e6b98c0a2fd87f21f59b8a4048fea0439b121b99b663328cc63028c0e6dc8842237880e64c987623b9945043cb862e4a90296289de0ef9b760278365022c00a6b9858a6c2806a00187e61efa9ae6d38b863028c0e16d9c4a6c480a605b808a96283be0f29b1a1f5a5262109b8d022c4ae43a90ee45c84de3778d6a6e290b21f687f26d982fe6c6400b00187e6a6b9b4e1308cca3318cc22e28b862e48c0a3038bf602f800a1639b7e38b9c4a94d9b520699b7690b804e6dc848a21080821f6876e6c69b8a2e7808a4039185022db766c28cc22e18cae6e08abe29e99a669c89225e7400b001a9ae6d385b25069b0a1308cc22e18cae6c781ce6c6800a0439b7e38ba536194a5b26dd8abe6e08dea29e808a60a410fa6b9b4e001941a6e185b201a87be2e18dcaa568e1245e918244990da4a986526e08e8e0438e523b6980a22481ba0d0400b001a9ae6d39b1e0b6941a6e185b26c28b86550800a6df810e1949b81043c06a1efa95a46092a64368e123728b863a38e563948eda2708fea297895a6e2a39e6dd400b6c28cc22e18cae94d86526dd9b822af94ed001db1e6d8800600281ce6c680720b1a9ae6d3807e02f857e1ef8b8613491824a9810e05c9b7e16ea5360569b761998a1e01e9b8229a9b7905cc57e542410f0739b1a01c87be15f84d245e91eea6b9b4e02f807e0b189c2056815616e83be79d400b0019b621338b866b9800a6df85e204389c227789e26dda38a6de410f01787be15f84d245f90f6a6b9b4e929800e6e19b9a6c4400b6b9805e15f87bea6b9b4e1308b8a2e484d245f922a43d800a0039b120318186013808e6c6810e0f28fd9043cb8a2e484c20318186013808e6c68e2e1999b82375a6564859b7696c896e37a808b2e79b89003c0a609c8105002dae601787be15f84d245f90f61f9a9ae6d38b86270800a6c687f295b808e6e283be7829b762759b7a1999b820039b86485a5866c4400f415a775002dae601787be15f84d245f90f6a6b9b4e38b84c23038bf60c683ca1018fee6dd89d66de800a09c9b124859b861999b8296c8dea9dd90566e2400b2759b7a0b58b8a2e18b920409542029895a6c494be12794ba07aa3767ea40076d8857e1f987bea6b9b4e2e19b0a01a84d245b917e45c91067f790f646c808a0709ae609f810e270800a6dd8dee782898e0278a5e6c681c60f28006040400ba6b9b4e38b806a1ef84d245f90f648a9fde45e8dce449916e44187e6378800e0f28102001800a071895a0ce400f27589c26b78b7e6c6817a1fc87d66e29b663cc800e3d892ea3f5a7326e0400f27289da2e6895a07180060038172040a95e11383c62059289043c27ea40810e0419b120f2800a6c687f21f59b8a6d9a95e202886223186821ca41c338b9b0a1338b8616ea5366dd86723798e822708a1e01e8a6e6de408b6c2806a1ef9b6215f84d245e91ee6df99026df9b6215f87e61338b862e48c063028bf60ef808a6b985e20f29b1a1fc83666e290120278fea6dd8a322779821022c3be6c2a9ae6d384c23328cc22e28b862e480be0739b1a0f081c20729b76022804e06982ae8bc954228382866de41cb0739b1a3729b0a01a87be15f84d246092a645f922a45e8dce44987e6a6b9b4e6b78b7e2e191664ba897227089c62749b822979b7a0b7954209a81ba6c4833e8f482fe0be9b866d988e238487da5be96c23949b8a3d28a65070c1ce6c683c20f383be372806a1ef857e134917246c91824a9917e7f7916e44187e6a6b9b4e6b78b7e0ca831e3589b120ab81c20229b762e79b8a1f69b6629d9b86384a4a639489c625688722248fde072875e1d9872e438817240c86a647e88b929dcc0a303884211541c301a87be15f84d245f9fde3589b12a6b9b4e02f84c22e28b92013a2f205a89c207081ca92982866e19b7a283a3d26dd8a7a6e047e71efa9ae6d38b863028bf61f99b1a3d99ae629d97466d8857e59f9b7e5f59b8a4048fea63f832a5a957d71f99b1a01c8a766c797466d8857e1ef84cea6b9b4e3d99ae659f9b7ea56917e48a8dca63a83be02f84c22e28b862e497d601f82c6013a33627081da808a6be25b9b75808c32a5a857d7a61867159fcb8616e97d60ca967d29dcf666b987e66c680721efa9ae6d38b8e2e197466d8857e80885ba94d9b525f59b762028de22e784de6e2917a) (ReplayFast.packedGroup 6 0x21488fa1968c22599976634083363d6974e49f465b3008c5a3158c4e19697724289769196e13e62c43f323f903e23c80b242a992a23f903e23c940250190a68faa9d905ee25a12740b30fc817a02c903e239865a7669eaa128887a4e293868fa465b0fc817a02c903e239879623c943a50d96028fa887a1289d910fcc0b2196817a40f87660fc879623c88fe4bf99351d9cc723ed903640f8cce3318d2e132878e9baa5ea0e8a3ea804840612982de0aba2b2a6a43f340f88e6766903e5c8817a02c876631c8fb619688e64058c723ed903632d83f212f8df2228a61a3e5a195228d03640e903e98fa36250e994e50a43f331c83be3ed8fd640d903a32d8d2e263a63e228841628c83f20faa65e8d884c250985ce1c5a23928ccf9a9c6935621494268d8498f3e68dea31c8cc634b93e64f8a0ba1ca8e265fc83ea214a7191d9d03e23987651efd2f2381a8dd1e5c17a5f040b305e87965f088f202c479740f87be6759722239817a1968a3240d8cb67668796263878e6539979263e63e2639ea91e5d65e128849e21e83261e58bc91efd03e23987bd28cd7ca1efc87e7aa4797311a25a698471b0c9a48d196d8ce40f817a1ef88e61e5893e21e887e214871a40d903a79e865a41c9d9a28c997a597a6c24bf85a69ba9df21ee9d4128cd07240d903a40f89c616d8e6e399a6c23c9942650aa3bd271d0166d28c6212848a34f693de5f295928d89b491efc90623b9775196de7a7b5865a78a85a677c87ba1e89d429ba9ea11e5c7962419ea91e5d03e5dd88ee7aa471b05e972240f88e61c697765cf973223b87651c6c41663387961c698511e5c79623ca23a1ef887621e898e4f993e25fc872a56b47bf23c9ea91e5d03e6249802241876721d9ea9103c6b21b09e3d05ed03e239903640e8cd61d987be3f383b2122840e34d88a2a47817a12a822e0a882ba10f866a2719d8a007879628ac84e283db9a9ad49c73f3903640e903e27149cb37fa4b9271e652212884214ca6ea36d89b619d417b40f903a1ef8cd60ec848a228a91e3f3a652239903632d89c6212884214c8f3e9ba801e012a35a36d89b6272a05605e85b219b49cb2728c5a935a279272cf8e13a8bed271cfce40d903e3318d2e212884203185463cfa6ea35f8aaa007850231ca3a22fb48a340f87be0ec8cd640d848a3f388a29b049b737f8df62fb480f0ec896d103ccd640f88e65c887661ef840e20383b21228fce2288849263c8765f79859203c3b240d903e6318492571887a0c9880e4be440f10387be0ec8fce1d9972240f88e640d88ee6718492580887a0c98842203e6ea74d440f1ef8cd60ec848a3f3a6521d9972240f88e640d903a32d898e203840e2718f3e9ba804a75083260cd964e59084963139fa62eea0a6a4a89b692749c78c387bd103c3b23f38492123954a1c88842523903e6718fce994901e1d4840e47d920a7da872a6b2498f1ef8cd60ec848a3f387665c8903e239901e190898e124a63e671954a61288761c9894279e92061b991f2925884d263ccd61ef83b2122972240f88e640d896e9ba9d420c9965525bcfce21388a31bfa6b5203c76640f88e6631849257187e721e9ea91f0e4262f4a0651efd03e40d878e23980b21d6d94e00440b340f99cd014c8527aa9cd27a69d3623e875a0d88052023808271f9c1a05b826602980b11d9d03e2398cd6813876664d8852764476740f9036335a04e1e388e67638756004475f47c92051cad03640e8cc634b83a231ca1be80ca3623898ae1197c3b2122465b1b386b6735a91e7934653702857a7a1464f1649dbd190c3b208a848918ccb46292a2da88844e331ca0dd137e2ce21244af126a3710f3c7567a643c737584e23b643c323e8902634433f68e9a364229a310cec6aa1cc431f426a7e10bed0925c941cf4158ed5072db4615f9ba5070ccc22e18cae0289fee2828ab905ec5aa9674173331a745001cb860019b366db817a05ca7e694d865a19787ee1fa87d26dd9b0a6e09b8a6da9b1a6d98dda18c41730019b362e38b863028bf605c81c26e28e064058f91070c1c26dd817a6c781ce6c68b9e3d181726df8b863028bf66da9012072417305e9b6e05c9b626c781ce6c681c26dd9b7e0019b362e18c0a2fd87ee6e29b6a4048b9e1668fea1399841072c7c23fa98fd070c0066cd9b6e1968b860019b367fb817a28380a26db8cc232b865e2ae417b6da9b6e0019b3605e865a6c2417b05e9ae60019b366db81ca6c683ca2fd8c0e10181726d88b86301827e07080a27fb8a362d794c1070c1726d89ae609f81c205e9b7e0019b366db81ca6c683ca2fd8c0e10185963019b7628c90fa2778a7a5749b821f0a9866e241c305e9b7e6b980066cd9b6e0729b1a0f28bf6303840605c9b621658c0a1fb9b8a4048fea13995a905edae60019b366db81ca6c683ca2fd8c0e10181726d8859612f8cc22e38b8a2e18cae37c817a6c281c216b8e2e5688db60be87ee6e28b9e6dd80a27fb8a0a3b98ab9))) (q (q (ReplayFast.packedGroup 6 0x813865a23987b626dc87a76447b7429958d12ec8f242995fd0eaccd60148312813865a02c903e2398cb60da84ba0ea8f8e7e89cfa42a83360cb956912ec7b612e958623c95f112ec32673e43ab3d69d4e0cd832e55888f2557431319680523f3903e239903640e8cd60c483aa0ec848a99484ba904a91e9b0884214c8f3e9ba804a8faa0ba12a89b60ae82a219d44bb0ea80b212e896f42a90a66af44bb196805202c903e239903632d84ba190880f3139221190cf8e9a09d4e429971e0cd9ab112ee6b60ec8cd61228fce40d903a40fa6ea0da896e98843ab014831219684a212784ba3f380b240f88e640d83aa313836a3e389ca29943ab196849e1288cb689680529ad831212e8fce02c903e2398cc634b8d4a0b982d60b78b56190a3a238d8c1e0eaa4ce283464310fa5069ad903640e903e3c9a0ba14886422038e0a9808a0f272893a7a449cb3d4973a23ca899203c9ca19f46439a29f3617544bb3f3903640e903e32d8c62989a6c29ad8d4a774852290c431319680523f380b240f88e640d8cb612e8b963d6836a28383121d984a2127880e0cb833655b431340f903602c80523f3865a12e8b963d68a0e32d8f3e00b831219084a21278c6232fa6b6352a25a2ba898f38d89bd190c0b212e8f5a3cf8312007803a40f90360148fce1968b9628388e63359f42263a96a1908c6232fa6b61bba5562bf9f4a07ba875283c36a2398f8e299498f3cf8312007803a196805240f88e640e861e26382ba0a8a875263d03e2398a3612a44bb1968a0e3cf805212e84ca40f90369ba804a0c48a2a7d08fce2634a2b3f3903640e903e12887b680ea5c27e98e0236d8e369ad4a0f12e805240f87665b188f259c47b75b088f259b476733583b228a848912ec65a02c903e23990361ed845a24188f2128849e12e903640e903e32d8a0e0c9936e4dc95f256d8c4e1d9a039283d03e32d90a62038b8a57f480f3188d4a0b98a751edd03640f8a0e20387b612ee6ea12e47b7196903e23987b62e2c87a74d44bb19684a20148fce40f903632d836aa078c4e12ea12a8fa44bb0da88e621083aa0d8a4ce0208f4612e887621f887a56a480f014903e239903633583b21228b8a1258a36203a6ea9ad86ee29d4a373f3903640f8cb628a8f3e9baa92a28d8c6232fa6b62ba8d492e2ccd601483b2122865a40f88e640d84aa0ae8a2a9ba8a7724e9d2528acfce28a4a0f196831a0c98a0e1ed4a373f3903640fa6c2210a0063cf8d7e8e8801e1408bed283ccd601483b21228fce40f9036263ca0e9b047b740d903a40f8cb64d9957e12895864da88ee313a03a55e87674888f76a8aa4b5196c0523f380b240f88e640d8cb619687b61d9898e28d86a23e39d4e29d8b8a42997ad2e2c49242a90a66ab4a7742a833629d8b7f429967529dc4924299715299dd4e9b08bee7b0887621f89327a485a661083365a24a3740f90360148fce1ed83a299488e640e8cc634b8c7297aa6c24bf84062aa8db628d8f76a274a3728d9011263d03e40d8fce1ed83a23d1898e31c90121018a379f98bed263cf5a3d4903e40d8fce1ed8cb61a8973a12490aa6ab476740f90360148fce19687b602c8cb611688f21d986a22638f52a26476740f90363f387b60e8a6523318d2e31ca5ea8faa6c24bf84061298aaa1d98142967498f23c903e40d80523f387b602c88e632d86a23e39d4e263833628cd0a65b2498f40f90a666e47b70e887979ba8841196c05202c903e239865a1ed879624190a6623a63e5ff8876764479701487b6196879602c47b740d903e804a6ea4bf4797335a04e40f898d196ccd6014a04e40f88e640d8cb623c865a9baa0121a88f8e5ce9db11a8cc5a488465b4bf805112edc1a7b086a23e2a68a37a9eae7789eb6277859245943f38d892f1014d03e23990361e3875a01442f70128026252836297b40530fc903640f8cb61e584ba0149fa2a59a6263dd82f612497364f193c282042f71e584ba014a62600488fa40fa12a50ba96640faa2a622405312e8796196801221483f240f90361e380b22398cc632d8d2e4888052828894a0bda4fa93387b63e683063828aaa82e42f732da0a2252885240f87b67b084c23d482f65dc405332d90361e5865a48884ba00483f240f878e02c88e633586a28e88f8a9a28dea014898f4299771014c052228c39a124847d014cb9621487b67ab9de2014802e007a4927d0854a153849615486e68cd89c245940530d880520058082152854e1b985e112ec8a202c40532149e9a12e831a2ec80522519ead228d03e28c47b77a6882278847970fc879640f976d1e5c012214903e40d878e2398cd632d88a211f839a0da87967e88f8e1ed9e991e5c0b240f879626348a302c903e2288a3342a99bd263d0aa66c48a3214903e23984920da87965b095f20c99d351e5c0b240f9b0257e465b004885240f90361e388e619688227a6465b3008cd6196848a40f801221488e62ff90821159e21196ccd640f80b20fc8012) (ReplayFast.packedGroup 6 0x7c34bdb8f398612ebcc56307413b37c81392e7cdf21708e7d2e6c9d601e4b8b62a98ce42998c92b4d6b262a4a8710f8f2692a8f1d299c2721a39dba7fd873128acf8282949872d5a6a922ae46e2eb8c2630c96491efe6029e5897e2db478f40d903a820a4b51d9cc4e933408b0228e85193c85600443eb44f8bd681143ab005a2e902cc326220996d012c422489a3e1009c3ea012802602c940a0ea994102cca860fa804a40f88e62e280b20e6903e40d880a1e38756335a9667a8848a1159e1e2069e9902cc0b22e28a860099c565e245339bc87bd0eacd2e0ea43130c49bf10bdc592756404b2a1802658583ea3ed8a2a02c8b8a108802632d9316012914649da31229d9a19012c02628a8b8a02c903e2398a660128326193903640e8cb610883ea0bd8db63ed88aa64f898612887660ec85322124987108931644f9a4640d903a36d8326340903e3358cce4079b266cb9cfa81392929ba97860df845e9a798a6820853a76b884e2b4a69268148ab02c8a2a2e284224c5914649da312009903e239804a0c9864e40d903a32d83ea0bd8db63ed8cce34b9f6e2c59a1a315901680c898638a8b022c942f751282f630fa1e2510464f13284c6a079d1e74b88aa750404b0fa903e2398a2a02c8b8a108802640d903a2e683264c5914649da3120128b9e2f6864e36d84bea079d2e74d87a27444b9f1e583e9012c4ca3cf804a8fa4b9b0099615299c3ea40f88e628a80b22e2802640d880a1e38a861d58b9a2e78a660da960e0cd9d2d299ccb63188fb640d8a664dd937aa599ea2820891256e4b9f1088326215931645191ca2e7a6252ecca424a5a0e12e6cb8a2a1903e40d880a1e388e628a80262e68a365844b9f3d19f212e6dd0a5854a8700998ed1a8c3360c9960d150c01a8ad44bb9a285410fac0260fa80b212e865ba789a2912ed0a268943eb28a80b22e2802632d83ea319a0faa508d4a64384ba2d68b46108903640f8cc632d8d2e5e299e6715a77a0049a1a3f383a21a844bb3408cc667c978a54a9c568e981ba0049a0aa46a5e662a8f1a2bb8edd0fad90e40f8a2a02c8b8a108802632d83ea35284ba2d58b4e5858b9a68c44bb32d84ba7d2a25a00999f26828a8654a44bb32d903e00980b228a8b8a10883ea3528b16354901e12e8b6212796160c99316451a0c249da3122e6952e67a9a0e687a0d619683869ad99452e6c326340888687699e603d952912ecb6e12596161088d024c5913e451a0c267c84ba683a6965e044bb34683261088a424a48be212e9a310facc22313a1e2583836a0c983e92a1cd1a40f88e628a80b22e2842234090364078b2206ea1b2290913e452a2464a492523bc8a86415a6b66ee878e9a29b426e787a26e846a38b386a29ba88452e2c02640f99912dfc32603d911d29dcc56299c9c63dd90051d9d03e239903a33584a212a83b21d9a96a1228f3e0a8a91e0ae801ea1d4a3721583cd28ccf1a4904a2b00996dd283c32e5b549cb221832e3d59d3d1d6cc021d6a145271cdee37aa0a1261ccd632d8c563f890163889669196d0723bc90363338cc632d8d2e488865a9f589862af81aa92f84460d8913e0c19f420f98c1e07ca2a51edc42233fa24644fa121196ccb693e948241c90363e2a0ba9338e360c18cbd193cd9e8fa4643891913d12ec88693743eb3e388e65c39d4d02cc02668d405333a9305009c026644802601480b200993f64fea3e902cc026643405342a9905009d03e23980b2014864e19083ea00984ca3cf804a7aaa3ea21e90aa591402740f88e619386420fa8fb612e802687f8659009c02612e903e239864e19083ea3ed87b60daa81e31583f11edcfb640d903a32d87b61f1a71a3e5887621e8c56405937e40d903a8d895a51edc4be36d87b677487bd1edd00a8518e2e211402740f88e602c864e19083ea40d8cb6362804a009894a0d8a8de98990aa52247973ed8c62989875b37a9015196cfb612889c637aa62512ed03e23980528829ea90fcdfe640543eb3ed903640f8cc634b8c7212e878e0fc83ea8659b4a9828e2637aa0ba1d6942d0fcd03e40d84ba1e38fb640e8cb69749b4a37aa8de252865a12f83f1196e20a9c64643014903e2399036190a6ea7a89eaa1ea87a27b6a68a77c464340f80b219080b242a865a014903e239903632d879675087b62729eda2038f8d1edd7160c996491e5d03e23980b2014865a28387b60ec8fce40d8795283df1e7aa49cb40e8cb63d18f5a4159ed2272a24a9808c4e9f58a969338c8a97249cb0da970a654963d190c8e640d8cb619049b71ca99c91edd7be5c79e9e59446431a886411cae1f2912a981196d0a602c464f014903e2399d9912ecd2ea2c83ab97a87290c4c64e78d405302c903e2398cd632d8052196831281383aa7e884ba42a97b512eccb67e8903e23c89b642a95f50eac0b233580520c4a04e0ea903e2df88f228c43ab19683aa0c480b240f87b623c90a612e887a6388c3e7e399c11edc0b240f8cd60148312)) (q (ReplayFast.packedGroup 6 0x91aa156830988a546920e23ea85225050ef0ca8c320e1886291aa1568309892483a149356cc622d0cfb60eca7de994a3e924cdc160ca8c323188fb65618c164209c0210f8f163c28cb63338d4a0048386218a46a86ba15644b8f4650b9142a5d8a861118dee9918de606a8abe2db442f24c821e43b8d5a1d8842e2cb9962241988910bc21e2d0842e55e4d5b10b9c16356540f65897c12d0c42e7058b4143bc42e0ca84aa3ed9c163568fee700908232d8cce40e8f163c6a6da10f8a8680ca07aa5c875a2dd90ee40288421ba8dee9fc8aae1f595367404d5b0048b3e0e18862855976d2d0d7b62cb99bd10bc4aa3eda2e644280120e18862855956266f421f10b821e7058c62125a62ea5184f23569fa22c58cb68db8ef22d095fa58c9626595962a40984412d0dfa232da36e3bc832a56399ae6688b4266a421f10b821e55f9646087cfb68b9821e42a954a565940e00455970e188628559561552c32a30c8fb68b99c026738cd67ffa96a504d146a2e8011087c32a30c8fb68b9948666f948a7ff8422451932e8308f4691a80120eca6b61a28cd640da96a122884a402821e38e854639ba5bd503c3b29ad868a335903a122884a08ba879261c22e824442f261842e31884f250397a231884f258a8b2e2cf9c16648540f31884f256187625e88c6213c962a2cb9962241988110bc42e2f680122cf893110bc42e2f6d57a5ed442f1d8842e24cd57e591442f2cb956210b44f32d89fcd10bcb2e0df84160ca8cf6128893213c9ac266fa8e21138906890914662f8522830842e61144f32cb8b3e0df84160ca8c323ed8cf664a996a5039412a38a252113986e3d191464218f0a82da0c2820a0e60f5888a03697e61d184f2a1c4933105832a30c8cf62e5836a113913e4519a46830996224c81e22f649330df84160ca8cf611391468308742839893273d4f0721ea1ca8484987552958a552957e5918c621059c1626195fa4df96564e0a9a640995d656496322d58d4a32d8f068db5593743911f4479159261d54a7058416348957e5918cf62e095be56195fa59580124099f32456911e4a3963228f8f1a2614f073c48f0681ea62555fd0aa595554b552957a5ed957e5db958f108a829561cfb64208f1a10fa6da8fa557f552957a5ed832a33d87620048386218a43e70f557b42a97c1552cb3e552956b1d88011552cb2e552956342a99cd557cf1a2618cce8db554b1058cf630c832a2cb844e4cb91463d1a0c249da17e919888a98997f60dd999d10bc88a839424310b8242013550b19ca27620054ef08194c33468c4a8988b2a269912a0f9a4ea92654bf21ea7f9523e34a859a1b1520c89289888ea4af42eb0818aa1046c4e612684ae050811a9eb834607482e950ec422114417b05ea31550dc2469309f5550ac496a88408b0228e7d509da1a6ac90a66ad4d4744283b23f38b5a351868a9ad8cd67e28cbd502e50a19b5407139a3690dec0160de54032db8d49324c92e32453fb8a5a5c94fde3fa917437322083714f9e6862dc51572cc91554f8c77292c53df3eda3f14f6cf7a7f953c7311a4594f0c86e860429b111a1660a6538b34ca8b297a84294e1c48e4424f3f0538f3d4ded7aa8f898b94ddcc72a2ca5fa31ca3f63fb5373a2788412c4cb1210f4ee740ca7ca9e98eea3b9a42907ac1ea9fd536f1d898d54dac32621e9d39078c37e241a3b1075c1d6078536723886067f053576ad90aa68653079c59f2d4bed03e4a252eb409a7214a5cb2a8c6528b10c8d328b98afa7d34cab1248caa83e525ba1aa22d495e76a8d09f6546fc7f646f51fb19f866a9f5a6d1265c7f63e089969b847f77fc87f546fe502a64a6ae2f143ff31984920e683fd301c0f621e925a0a64af7342883d067c0ca3018cda2bd819d453e5c22a6a249283c87a9c646a31a88a0e5594cb379286b273446ab79886aa72e41a732c8cba0694b0325389522c0843d42ec77a42e4cef33ba0fd44ccf46800511f346a72d43ec69a7834a3b8dd8a3943bcfbe851884943acc723d1a0dd438c426881a33d42cc95a2cca35141cd68656997fa6149b5660f50333c58fca4214f373edaa1925acfce0ec884a3cd9b9a12147ab3caa97a907409b1ea809a833a02e25a409b02687ab7649d8e1e887aa1e99db2756a6f273e501336591bd25add9275687ba73e409b0269ea67f5801e25a409b026a6ea36185013d9d8463d998513fbcfb63fac0267004d9335f8d9292d4fdf0e7a8413f6e39a7c64f9339790413d9d08e6154f6333f92f53d2c32a44ca0e53cfe0560fe839a1294edf40f88dd395c1ba45392568b4a1b138ae2ce2114e038698941377e9da5d688ea5dc4dcf1c9954d362c36a75787fd223d68222396b535ccbf6565888a21795e92becc0a2be4d6b3029f8682f4cc3980a0d280e4c8b124a5e1308df769194c0f1be80b62bc82b6066496b1f8a6ad01bcdd201b8969066c19a0944bf72fd959a56595a92fdcbf65f888726054bf721895965fb4bef3728592) (ReplayFast.packedGroup 6 0x7d0925e091a63235c99ca1e69d71091c74212a4133022874612a847e022874612a86ee777408b091813202284aa00f848225a84aa2e588aa35c99ca1219d7d091c13200f824637c90b639f8fca420424702284aa00f81329c0824600593069208d726e399ca7549d7e7659d6615588ea5fb413302284aa00f813212f85ae13b82461b5930612a8b9622a99ca1219d8275f9d621fa87d273d9d7a0ca881257a46d73f3a5dd091c246924843e28e44877ea832a5049ffd091cc160918c1a121413302284aa04ca8ee00fa6b6672803e197d652858801111fd082306847e0d9ccd641f413302284aa4428131077ccae883413300f808a12a848204ca55607784569248e229cc89c2379a53a29785522e59d5295f85ce01e836694d9cfe0ca9651077c03e077448312a9305077cb9622a848104cc08a12a9ddd022c03e077808a37c90b639fa6b63f28d724218a55022c03e0778e86022822e82b8cd219781de00f808a08b8d861b5408b077803e04c822a182a6b600f81de04c822a182808a1b5cd72295408b421a8ee2ff8c123f282ae0af8089182ce2293d90b504cc03e0778132a548d7217ca95229545f31b5908504cc03e077a2163a18b9622a8cf638890b617c8d823c99f42497a4821e688020c683669f481320bb8b16182a09e672460b45092ba34f9abd077c03e524860a077822ea548d8629590ff0048862594460b10f860a37981de94550bf2389fc12bedcc682c9e45182c60a2be822a0778d137d3a91e40e907d2bec1de0874a5700f83a700496520e183a5182c4e6077860a420907e3068cd611f82a219c460b077a6b600f8b9622a8d86120c67206a8481087d08241f8c1aa5341df00f9492087822e388803e077a7323799f5a94e41df388821e08b84e63c681de3618f2e010801a00a822ea3d932629583b20b7854e17343a7565a15667041df087803e2e5867207781e634483a5120c482451a0c2004a8a2594448333d86090e9c22e2be8cce335a0ae120848a9c282d60e94afb08b8d2e7008c1a3048afa1218cd20b58b05361e2e61b5cc1a8af421f388821e13084c636a8f2608a8701087ce220878de63a88a85087c4e6087424f10c88dd087c03e388821e3c98d8239e814a40e868a2e5824e9b185ce91190be9498801182c44650e832a57f424f10c83ae173421f10f8e223c2822a2a19f423618df237a925e08786f6182a4b2173421f2e5a7261e688029f49fc500fc21e1b58fee4d68c7298987963db935e105803ea5990fe856824e86c913e691a6764fb93ea8ef50ff3ed8c72405803ea598e221e5843e3c98daa7f94d9f33d8b9611384520c681aaa2ba055093d46a519a3bd00fd35e105a6263db8f461e5935a2b98c7233d8682705958600488fe7cc83924569142397933a86c84524f3a36e407803e856924266a9a8269090e243f905900fc796105958600488fe0e49f32456914286c93ce3ed901609893d600c8d9e00f94660939f4aa72873e3a053d710f8796105958600488fe0e49c167cc915a450a1b24f3a36e32d8d4a2c5903a4078cf61149a46481915e48e91f63488fb64058e4a8d8a0324f5894250b885e60d97fa607a982205cc2a205a4ed4f5c72609f98366078c2a86853cf3bc93de3c69472519a9b27d294614d7cfb631c90161e58ae64f393d67f9535b31c8fb62f48796405935a4d79fe54cfc41686183ea4cf542f2e0a1b2250885e60c9802609a15a22d8c2a60e881693853df3c6843e82053832c59fcd2f4c49aa304ae731c8fb634b839aa68a99e83e8cae307881f27fa0d91b5c21e1b5881e2f48ae61298b964e08012804a22e0c392fd4e0d3822f64bd30878bd22075387820930b82ea36d2b9cae63fb52b721493092b9d2b631c8fb642a900e2b990154ddc8ea4dd537f42a9551207c81e08751c71a28011207c81e3fb4c27a5994865228fb63c58f0a309513300986891f2c3363d687c9309e07a86546d708786d6471937e4e18c262f6938200490aa55884e244c99114e1c762004957a4e0d0aa97699114dfcc72505a1de123a31e34b88e64e19b2a14f9d6a2b490aaa3c537723e98894c2c85e5f651c70878bd331c8fb642a900e40594a62b9d49e4f646d70878ae664183361b599be33d9ac2a698f5a5ed94164e1984600488762f44ae7087881f521948a31c93dd1b5e1de5ed86d6641875b97695691b5d1c662fa1de5ed8906521948a31c8fb633da1420049f324bd83924589a460c691aa481a14e6118142a89a38e4c28942421900ea66875a3bc8f6e693a3be30a9a960838ae620786d54c2c716a3951c78c797b670599be4719906a699ac1471e31e5ed9c1666f88f21058682521948a31c8fb633d9ac2409937640390160048f463de8f6e7cc90e2820915a41d9142397933a99184524169a4e43fd0fe6a24bd31d5930a49f91c62f58bd27ca49331388f4610bc41633d844e9fb9be5087c21e10b89324e0937e8fa493324c849ea3049330ca8c32705893235680120e18862))))) (q (q (q (ReplayFast.packedGroup 6 0x5058c7210aa3aa8d58d8e12f84c636a82b23b08eee19c412b2e5840a04a81a61268969069c8aa102812a4b2803e06989828f19655260c40a04a92ca22a97c1069ccf659897ce0ca8c32085991a069824263641a7105a73e61781a611342171058c3208548ab102812a4b2803e22a83a2832849a8049f7e0c6909233d97c66a19a5e105896f6f3a46525ac3a23ef91fe49648ab424840a04a92ca00f8cf659697c60ca8c32658841611389369f3479385f888a61541a7451888aa05412b1028c62349803e2e0812a13c8012069849a8d1a94290d8cae6b69a9e6968c2a26984ae5f0942a5058f2a14f98cea3c9d6d12bcfaa3479f1a096c39209641a712ba9465959a820699a591d6da8e59881a669944af12b8902503965512bd6622cf97cd0e2cc32a28412b102803e33d9092004812a63483165f19f324bd8b3e691831a596920612ba14e615431700483c26348c6213c9a8652b9c1233da62e125a9466a8a2726978a422c581a6596a8ca505842a07c985664592b68a7850a0cd8f5a0e241a70e1886281d412b52b9c1233d942a5f184169769f324bd8b3e645915a0c6965a0c591421268d76a5084520fe81aa0ad812a18181a5102c03e02243a73ef83a24dc408b96990aa4249ac500fc40a1e4808a009a25e976803e102875aa7698e64cf408b00f840a1d683a60228b963e388e65ef84929a09db11d6c79202283a6470875a00f97bd1e4c40a00f990d102c08a1e483a632a8fce85083a200f8cf6045840a200846763799ca5ef84666b49a7e89a98c9119c8f21088c667f3a15a2c598b6119915a4589142446a09ea0d8295200c3a23f381163198d2e98f860a210884a700a6b614e8cb63318cbe1ba8f1a352a2ce2809f821f59e7a24d9e6d102c08a1e483a23f383a625a81173198d2e1269f7ea50a3461028cae32d8116307898e41d47df25b9ad11e4c0120e987921f7880222a896a00fa00e5ef496b00f954d22ac3a622a803e69f48ab00f8dde0228c667d2a15a55399ca5ef9a566a684227cc839230aa9b293b8ef23e79081200c0ee02247df0e9808a00fa0ca126a346a508d7690d8cba2c587d25ef99ca6b49a7e6a6924669547d31268c660e6847a0ada3551e4c3a6004808a470803e5ef803e022879233d8c6640f84167cc8392456914211487d269f81ba55347d37d2a15a5539a566a68c2a7008f9e93b479b55397be7d384160e488fe3bc8f1a6a6995aa6c9a7e7d29a551e4c08a470803e33da0ca126a34635da4362c597be6b49a7e6a69a5634884167cc8a42256915a990924a4138a7d1e2cc6612694051ddcc2a9ef47473baa5590e9c3a600f9ad1197c85e79c45f30d49a690e9c03e25b408b00f965202283a6009a25d085e3ce825a185022c08a0e9803e1d882165ef408b00f9ad20e981320ec832a3f3803e022868a9ad8cd612285f219788421d48775197c32a74e99ca23b98c917cc6fe1b5408b17c83a602281320ec832a3f3803e2e5a5261b5865e1a2a6b632d8cd640e8e3a1228f26151a7362bc8552210a2ba1d487721f587de757a7d27ac809e1d1877724d89b51d1dc1a71f9de27ab8a6e2e6465f0e986d617c83b23f38c161a2a6b6772a94d182cdce61345f30e9808a13bc49644243a700f8b960e9836a57284ee57683365978b963d6a69913bc03e0e98b960da95ca0ca8b963e3a68274f43a700f96520e9801200f8b3e5ef43a700f83a6004a16267244878b99f4e3f29f9911fcd0a2d1a2210e9c32a30c808a00f93061259366004954e632886291a87220d9c8fa4af4243241996104cc3b2985408b04c808a00f936e5948bda085cb2e6724133022803e00496522cf97b9022c21604ca6b6022847e12a874e1bba631022c4ee085803e04ca6b60ec8fce994808a34b8b969e786d6210a00a5068e3a1dd87720e9847e12aa04e3908cca7cf82520d98af228b894a260824111fc1320e982160ae9109085c03e04ca6b63f38b9611f84ee085848651b42170ec821621084aa1f4a7f113bd13204c42170eca65213b8842802877217c821608b843e01345f30eca6521229326334843e9dfa0ae31d447f11f81329ad83a6121db9a1b5447f04c847e120c4aa442447f04c83b23f3808a0e9821608b843e3faa65221093e217843a751b81310d9cc769e2413300f847e0d98131091ccf68399c1e06b41331d8803e04c925e091413340f907e04c84aa238a7f104cd0be361a2e608b8fca8e4408b022802600f81321a295ca0e941331d8803e0228132091cb960da98b2004965264388fa4da4133022802641f808a009803e04c86e21bb9f4212082460eca06d091d5ca672878a0919d71120df42009824e30da1261e487468854133022802600f868a2e5836a57296520ca9d2224e9d39022c03e02281329ad847ea3b85f20ae84a904cc132022803e0d9847e0ec84823a1874e182822e930a0ad120c5b61b5447f19799c90d9d30612a82ba361413304c9082306836684f413300f8132885808a1b886ee) (ReplayFast.packedGroup 5 0x7f9ada6a78f2a0958efa73c44036a081ba2cda755085c90e33d82160048faa0e49f1a456915e45091de23886061009852217882e1d488c9100c416139873e19a81aa11443c33efa6390e0cd0a18c4317139a5ce85b87f90c0c03e04a840a03790920c099163d691c25f18416976933e861801224191463ef83a263491ca210a63a1d4985621d87c90c0c2463188cf647082165f184160049f3280388fe45691626a19142446845206a88e20c098d207fa2ee735430323886067f3a15a7d28b169b39a5e8ce98561cfa6e5091d09255542433428d9d085c3a247f41eb3078aaa10040eb23884e61819261037c40a318812a00f8b9607a80de6b69656554832a03a836a644887a08597c284983b207c824261480f21c983d244b9136450911a111829606e8b167f39a81090cfbe893936a24298cd03ac32a33d9fcaa5297c1037d09233d965a55594b252a832a30c82426458f5a8c4887a878928249da93632891d2037934203c80ea1f3917e7709059090cc320ca8cf67f2876e5f18416090844e6349146812a0c21e441eb229812a00f8b8207a9ada59594a25268012347832a30c89023ea838a0e1886286a912a44ba0c209191d64d292864508e5e4838dda20ba19e1418e1e0c08c86a0c906e1c5a7b63bca6a10c0cf3230c8d1e33d8b8235e8f5e40a930e41b91063a5876a0c0929907ac40a04a803e004909259695566c0838a2189916830920e07a83c247998d107ad65a0ca838a44b914211181ba6a18d0a23881aa2188386091895686a8f462cf97c63188b9618181a607a8cce6158ab203c8b162d18b5a6a8a28269741eb139873e20181ea36240df43791521138446107841a06d90ce0e080de0f5430f23d9891069c432918412b00f8b9604a842a102849a0c581a6804830e0c697c224c99cd069c49a70481a65d7896a7659852217801125ac49a31c9d9a050849a239874a501a92204641a78328cf62e0a62e0699ada34799ce6449a826a7801210888f640b8bb10c3c49a349830d069c49a8329c12069a8c90c3e62e0c34317424803e04a842a1028316126a0ca8d18d7690d99d25f19a86697a87e6a843174248b96349849a98b830e0e6a9420c58cba08a84790c3c39a31c8fbe4e2a01288ba3aa2e4830e38a48ab43a801110ac42a4249656102842a4248c6222a8b2e80584f25f09a8298b8a426a748ab04a842a42499cd10ac40a318812a00f8cf613c99d25969a862cb8c325f18ba6a51895a69741a7)) (q (ReplayFast.packedGroup 4 0x31895560cc80ee5f18d2220580120e8a1be1388e4a3d1842e0c684060368242456a8b607ca6ce7d8a15a69799726a1424333d8b82450933a4a3a1b24168a3e6a18eca090481723c9f320e4a00e4569a466a191f6481a15a7d2a9822509aa22059a5d134cc2a93b433352b94b61a0a6ba3188d262e587161c9893a24f985619797c6a69991613981823ef83a286f84e2a13922e998a88a39987da697811e7ab9ba62568c1e6a1a15a26f4183348842233d8b820049f324bd90e2779915a0cc84d24a3916e0608e9e915465f124865e239a7f1201c03e037840a31887cb1b49092108965a1e4dffe4cb91463d1a0c20e2876b83780111b4d092674465f318839a1248c8a83ea356a79808232ea37611e4513144889d18ccb160a54403124839aa3288a207c8cba1048d562c58303233a06a036831a0a5a16611342171d18ab62ae897a8b240df102812a00f80de0c09ada085991247097c2243a5da22a933d085d5526b691c25f0841624382169ed98ce41781fe45891aa2388402614874e18c865e00446333188d263ef83a21db884614181ea1b48cc633288d9100d55247097c21059ada08598ce4179162446890e318842aa34a15a1009a5910ad5525f098ce) (ReplayFast.packedGroup 3 0x22d9a821d49f4a211853a2b844d3644965600483a21a09852172852221085c61f69dce79b851278544033ea9f320e4a00e6a0a15a7d29a9e1349a59060cc626738332595868252794a62e587161c9893e614865e0608fbe0e88522210a1be138922ea27a5423ce8e6e80b87da69685f21dc9352266a38e7ab895a183804e6a081da19a41835f098526739ada40b88f6004997664484e606043331088791090c0de102812a00f833242486d21088c621f2a6ba33d9556634872210097c6348a3e2205915a00483a286f84e23d182410ccc03e037840a04a880642486d2108a6ba))) (q (ReplayFast.packedGroup 2 0xa678cba2c5847a07c8301100d9ce108932e43b83333d18769060c12a090955203799ce00f9ada40b88f61028c620cc965606080ee5f084020048fbe0e8a1be1388e4a3d1933e10b831a10180da1348552144915aa2da38207c9a9e7d8a15a69699726a045130e88fbe108914247da1b2) (ReplayFast.packedGroup 1 0xdf00f8cf604a840a31880de09099ce6b6955210888f6060a7b6633840259583025f0a3e210a915a856914286c9a810c0c39a124a0fa))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,55399466),(2,16455824940206),(3,4758337853920645636),(4,93238),(9,66975412),(15,17539595010589),(18,1659403774809352209),(20,24202294082065),(22,4758338403678032390),(27,11407237199202829),(30,5232362016805),(34,66699329),(38,6627467978686517),(40,28507736741),(44,1659192255990739473),(53,6977933679333511),(55,17127278150173),(58,12874881520268),(59,59063961),(67,20218437193225),(68,4088545417140809),(69,8988950113102993),(70,2078759882023145910929),(72,1182449019917664231171209),(73,8177644760814215),(76,17548613347999),(78,16042560676517),(87,8775843361131652),(88,13766483845257),(89,19662509981209),(92,66968787),(94,15491462937752),(98,14039614823044),(101,3500503850672786564),(102,7259960828305030),(103,2309849959943228694671),(104,27295046827),(105,17205151227551),(107,11969020128410137),(108,2263931329684378308758),(112,8319551822711436),(114,14525085540905),(115,25029621634148),(116,6836920374336134),(117,3699788614818142854),(119,8670571583607446),(120,10067203499768345),(122,2272956331814239162006),(125,8987504601816591),(130,19257708261908),(132,24981040671),(133,1144938034923066742097036),(134,3500961728144154244),(135,34287992462),(137,14321487258247),(145,17474107245072),(147,17205014647967),(149,14179607584911),(150,2649236786990754065951),(151,29975465615),(163,9998206727893516),(166,1442842726172465160),(186,11759150042471953),(189,6625953449267721),(190,34124104220),(194,12803069782666),(195,3356808947540721198),(196,4185966545633038886),(197,1607341973191755465535573),(199,65076801),(204,33476897334),(206,10703683564085263),(207,66711616),(217,9891282853584943),(218,28501422229),(220,9855271826630673),(221,17556950848169),(222,27418237575),(224,4259435575464794824),(226,9857474078980633),(233,17139651930265),(234,24199113351),(235,4602480243282624154),(237,595841864647958124672128132),(240,17135757513369),(241,3842391036414468),(243,6626901953113653),(244,19248976242696),(246,34290913505),(247,2584131375349496293393),(248,406722372231977262526014697992),(249,211791),(250,19597012516381),(252,4602449464217666722),(254,21515020424),(255,15483263068296),(259,8386822111254031),(270,6838640511356036),(271,105667),(272,1127235968512134779421),(273,38125447180),(274,17139791915668),(277,32125832847),(279,19657937923086),(280,19662099985430),(281,80623442678116544143962783678216721),(282,19662106279438),(283,1172956300338697876497),(286,11016497343630),(287,16248049867404),(288,8987432649044112),(289,17551164529835),(290,21381065870),(299,2290930479854796317),(300,20492642438671),(302,2291763680727680510117),(309,20079522631717),(310,39209685029),(311,2272956331818542526102),(312,33484271257),(315,17553713610385),(316,30255717009),(319,242182544929079690695019524),(320,15692244011652),(323,10347922430381574),(324,135482338355096015240157136092412433),(325,2165429058339360262),(326,1840990801406741001),(327,2273100658525699920039),(332,8636830850306213),(335,4006810749039628455),(336,24199113355),(337,15828877659782),(338,15829951401606),(339,15829952974470),(378,73151932386297279964546811433591304),(380,7612285319457925),(381,20493049027627),(382,20492643227146),(383,24754742676520),(384,17074301029544),(386,8737288508965425),(388,2309344430058809920644),(391,16105367754378),(396,9584518025714696),(400,2630862663735647705626),(403,24442595865),(404,4185967229046641191),(406,33344778304),(418,34291150495),(424,14588946967061),(426,4294053208592244266),(437,34273578143),(451,8390190741396621),(454,1117201137439914341401),(458,4402315050629652),(461,20555726347280),(465,8530935485400226),(470,615099526543774736294637085),(471,164667),(472,66942647),(473,4403444866954113170),(474,33484288054),(477,1533938090377750545),(482,7928945343541905),(483,8989294123900578),(485,34290911969),(486,316275401484688131513624325661),(490,2347050116869593862830),(491,16791486146613),(492,17139791925941),(493,577144725770896227449369),(495,4403585948047482000),(496,2864291548500549974553),(497,8597929985124405),(500,7930867471692433),(503,33344778305),(505,12928002058777),(509,3970782161138707109),(512,1206494909087765993156673),(515,4476100939863124116),(519,2301059004599969877654),(521,10911423485731878),(522,15348111329321),(525,40026002959),(526,48063654),(527,8811239547181722),(534,6415945658826809),(547,4473985939682913308),(555,21586252686378),(556,8070096090128012),(559,10527769371115054),(560,156453),(561,16036111404687),(562,25282045098),(564,8809037422996115),(582,12803062398519),(599,11686650724760081),(603,1660320635705111572),(604,11406619798702596),(605,17139791915541),(609,14252498304657),(610,14872049166469),(612,14595962014357),(613,157492502687285505134142558658729),(615,15696548432516),(620,56979122),(623,15833181032070),(625,16042431721685),(626,8595173534886425),(627,293118359199224309131521044),(636,15147331783189),(637,4601179730276608665),(639,4439755275993715350),(640,15833585258121),(643,3392981027889900057),(644,32132126375),(649,1097668018799954570585226),(650,8072368540183188),(652,17553719923375),(653,6626901952850457),(662,16108059989642),(664,3507137474295722448453),(665,3838469593898505),(669,17144227412181),(673,8425176216738978),(675,17486885510315),(680,11759150042456590),(682,8142874722520726),(685,16245767637132),(688,4185966820780986415),(692,45662766),(693,4261783722024991),(694,739295614444095414798),(695,2290613476235426321),(696,8776741021372569),(697,17556945845913),(701,8811583144565402),(702,4294053624691580975),(703,32130567823),(704,62496963),(705,14321487285390),(706,10071468406488602),(707,16383207117454),(708,16382399448718),(711,1126911498020117295633),(713,14183081222720),(720,8989156288065183),(724,17138985554577),(735,1317025062060302860),(738,65100846),(743,17073763345061),(744,11970670340647492),(746,11970670340647444),(747,4494255868762229910),(749,32805067465),(750,15147331848340),(751,16797136153241),(752,16796599290004),(753,8600133716494996),(754,1587452352362983956),(756,17556945842833),(758,30106223134),(763,20080189772292),(764,6038981728046451734),(765,8738253811249704),(769,378463797592238748344844),(771,16452051345033),(773,17556538482335),(776,19596479599124),(777,4602447946070176352),(781,15418303258766),(782,30241013390),(798,1154455513346898949663),(799,1090054354851257924121),(801,38150093332),(802,17141390455444),(803,15486490066577),(804,600830489276729245056534),(806,17140733536921),(809,7786519121491432474),(812,6626363337367079),(815,17281662946454),(816,8600685085300936),(825,47723031),(827,23380213668425),(836,17555456087695),(842,738988346640030768140),(849,8987504870256287),(850,30256771280),(851,15491464532640),(852,30256771232),(854,17556945858207),(855,48883879500),(856,9432782736202244),(857,4261783715721736),(858,1178151740606210692957338),(859,26737658318351),(861,30253593233),(865,34274623118),(868,17555471041698),(873,8213794818171529),(878,28642218644),(880,2092666194026312209),(887,4474127651742712383),(894,1121344577335866957566084),(896,849723348579565974540),(905,8213862748890262),(915,11561139999296),(917,7731419430710688273),(918,24755145314344),(919,213845),(929,33347178664),(930,15491462938257),(938,4277449768890374298),(944,13766481484425),(945,4511989757319149231),(951,17548612031642),(953,2355659659735478391458),(960,2003333144297623055),(961,849723348786400475673),(970,34154060974),(971,16448965138058),(973,34290913481),(975,4493480363546716304),(976,17212682104501),(978,785375704139084082193),(984,2713670806944276),(985,34150109224),(995,33350330548),(996,28671613352473),(998,16792832002101),(1009,32664022678),(1012,4169151857939541654),(1014,2290541591094637585),(1015,27017947271),(1016,33484826837),(1019,66974388),(1022,13237654550507049),(1026,65399016),(1028,34155126446),(1030,32936921749),(1036,34286171823),(1040,23380213643801),(1042,2051487103507484191878),(1044,158095369800769533211316404105736),(1047,10071464107324433),(1051,13449173917031486),(1052,7471891293991464),(1053,34291182830),(1054,34284585119),(1056,66972910),(1057,34290130107),(1061,17474106212880),(1068,6677217972756),(1069,17074569463976),(1070,17205151230611),(1072,7154040715702963204),(1073,984109663875323186975876),(1074,16455287541928),(1076,4439367835572841607),(1077,7586527292834713607),(1078,208749),(1079,221977),(1080,4296761935680543),(1081,7588219999861902358),(1084,203529),(1085,207625),(1086,3392699677059863567),(1087,8738251655381561),(1088,166669),(1093,378519282045204023225361),(1094,217873),(1095,10106309994912282),(1096,20905635635752),(1097,204565),(1100,34273585311),(1102,1973970868115464),(1104,213789),(1107,15490524457101),(1108,221981),(1109,896255068864314621469),(1113,5782117830693),(1114,221983),(1116,201509),(1117,203557),(1121,17074301002407),(1123,33484810933),(1125,34290903733),(1126,15490524987537),(1128,5388629661773728772),(1135,3970782161138700453),(1136,30248091289),(1137,34291138102),(1138,215861),(1139,1071570454911714079764),(1141,211767),(1142,4472477100292633),(1143,215863),(1144,8322989976095),(1147,204601),(1148,211771),(1149,213819),(1150,2033040466501406115980),(1151,17136296487574),(1152,208751),(1157,16452050296461),(1159,201541),(1160,4476100595728869524),(1161,19734845469716),(1162,207685),(1163,33472999081),(1165,14642206966562318),(1166,215881),(1167,217929),(1168,32002907849),(1172,217933),(1173,108599914646847932809764806429252620),(1175,8987433190112920),(1177,217935),(1180,1155104911853104697926),(1181,215893),(1183,1071571583011455788052),(1186,8989224333309599),(1188,7444245549811274778),(1189,4262747667444241),(1191,3092084745824228636189),(1192,276136600307031751799606276),(1193,208745),(1194,215929),(1195,201581),(1196,7927568107846684),(1201,14661582138504),(1202,15487029034641),(1203,11407237869474308),(1204,4185544470882750492),(1207,203625),(1208,12527377609257),(1210,1485445906190191411361309),(1212,26488164517),(1213,3241436388276756),(1214,17553048041119),(1215,34273584281),(1216,6556823552086183),(1217,34274623647),(1218,4602448914733434018),(1220,3842111726177807),(1221,10000958728975385),(1222,66972893),(1223,2784586084132881),(1224,1792492405703832046724),(1225,3500504125684649092),(1226,8950866227009601),(1227,7982875423769),(1228,3241227008094740),(1230,213885),(1234,211839),(1235,7568867561991580686),(1236,1178105532474941809970338),(1237,55624276),(1241,17548612820639),(1245,12805193629239),(1246,5159589039012083217),(1247,19352814096),(1248,30255716945),(1249,2356453985081006579362),(1264,2183897761444019738),(1265,2254372059540108313),(1270,4602449396163504802),(1271,8988677133917858),(1273,4295322534408691854),(1277,4402108350347788),(1278,8989159112159436),(1279,58820161),(1280,4060995097602396304),(1282,2180397364772291549828),(1285,17133874262673),(1286,32124522121),(1287,2165429059816541711),(1288,16039071025805),(1289,65120340),(1290,15487026937489),(1292,19662099986958),(1293,7930735675391638),(1307,34273574542),(1309,6168281612890769),(1312,1117345358596649529873),(1315,1443864379843420680),(1327,1587558320749427225),(1328,2182526808952676878),(1339,2182526808958448145),(1346,470855688282760657679139796060),(1357,14183645126737),(1358,9582323297426440),(1359,17073763356869),(1367,8989156285701777),(1368,24989958714),(1370,66942518),(1375,20426555928),(1377,17556945858223),(1379,4602448001874278937),(1380,1126785397235119832602),(1401,16039741299332),(1421,11759150178277902),(1443,3826243863183645724),(1444,15491464534688),(1446,34150112302),(1475,17070931634752),(1493,58809390),(1502,33480354509),(1516,17548074373791),(1530,1090054038398067554841),(1561,1118156606040701152273),(1564,10033602097852948),(1580,33344805934),(1581,4474830784305046031),(1584,8142873914863257),(1589,66711776),(1591,8737700825825841),(1597,14592720038464),(1603,65103924),(1607,12806283623967),(1611,4472889954560543),(1622,5439181568529),(1624,5849485163033),(1625,1154508745646818996758),(1628,2093335253306581512),(1663,17488086629452),(1681,211743),(1715,66699385),(1720,25028816324684),(1722,223),(1723,12530342776463),(1728,8601357543961),(1729,4511883240118262426),(1740,16448428265639),(1742,14173290421807),(1743,20493045880330),(1746,33484820633),(1748,31320526473),(1749,4406372991777305),(1763,16036109831814),(1766,32122162831),(1770,29968112265),(1776,14868010840724),(1778,34291176167),(1782,34142510222),(1783,31326309001),(1785,4087445892379668),(1786,7448935515048132113),(1787,1178142606882713872182420),(1789,174879),(1790,17139789556377),(1792,66974966),(1795,66974969),(1797,66974395),(1800,4184132685442077209),(1808,7664323383298658824),(1810,31319215759),(1811,19662509981206),(1812,8177095811617433),(1813,8597867883039),(1814,4404105247473181),(1839,8777704307526276),(1842,5174431337617331226),(1858,3416945937627673),(1859,10068167992557082),(1861,17072685155993),(1866,17139786148505),(1868,1792384318899919327876),(1877,7893275889402417),(1879,14592593963652),(1901,15966584522793),(1902,20493046666767),(1904,20080727443972),(1906,16451647643791),(1908,17144093698217),(1909,4263157708376093),(1914,10281065629633037),(1915,17209448298143),(1926,33480855193),(1929,7931148401453197),(1959,4402314240342553),(1969,8317831820122686),(1986,14038809516682),(1987,20079519484420),(1988,4475501975794968216),(1989,8811378329066123),(1990,19670830431773),(1991,8738255421894713),(1993,520199608483262426000398),(1996,19662508932637),(1997,17075374771400),(1998,4439367835569164935),(2000,41756302),(2001,147225),(2002,59087561),(2003,66968763),(2004,9856648237298193),(2005,15489718391438),(2006,27836912270),(2007,305071053644831502460243746953),(2008,30253355662),(2012,37722793996),(2013,174877),(2014,15147331818117),(2016,13833189533832),(2019,59091616),(2020,8847113526539938),(2021,2347050046295766572186),(2022,16454879108267),(2023,3392911073898684463),(2024,33479309472),(2025,16935246204054),(2027,3241229961411097),(2028,16311526184591),(2029,4475783382857762964),(2030,66648697),(2031,17143959761079),(2032,17548748608671),(2034,17136296487583),(2035,30255718605),(2036,187173),(2038,203589),(2039,207629),(2040,151333),(2041,8989157364958370),(2042,199467),(2043,28506688165),(2044,27432946341),(2046,3392558813812118054),(2047,19527755381273),(2049,15828877659791),(2050,33065620103),(2051,2713670806944273),(2054,20555726347304),(2055,203559),(2057,11971292036370964),(2058,199463),(2059,32932193941),(2060,8989296944317602),(2061,17143951617705),(2062,32808217236),(2063,150293),(2064,674479279879324183569),(2068,5066204208534424598),(2069,17131724417160),(2070,1102436881185352412123286),(2071,17142337858227),(2076,12944408406698),(2078,4494221511301360290),(2079,59091537),(2081,33484812393),(2082,16455825723560),(2083,3147298876980914328086),(2085,146201),(2086,19322528609300),(2087,19528694905364),(2089,16797136956052),(2090,16796599294612),(2094,8989294401258658),(2095,8777913827689634),(2096,215833),(2097,5174288396266005526),(2098,30252806801),(2101,9856644067895313),(2102,65392839),(2103,33484288183),(2104,5660817893913029149),(2105,9857472864203286),(2106,9856648229432337),(2107,2256062971387326998),(2108,8989020060222626),(2109,8989225404423842),(2110,30256742041),(2112,4406369501080095),(2113,4439367833563511960),(2114,1155105405740649560601),(2115,4406372983911449),(2116,11971292707437081),(2117,14661583975062),(2118,14661857919129),(2119,9997656972077073),(2121,25146769038),(2122,17141404632728),(2123,22279223282185),(2124,9998695281210393),(2125,15420027600913),(2126,4258024136435341862),(2128,17548613347993),(2129,65398935),(2132,11548799724179985),(2134,30255718093),(2135,10913279717174822),(2136,2995146326817305),(2138,19661164658202),(2140,19536353966618),(2141,9859944751049745),(2142,49007579173),(2143,9857679023157780),(2144,2127673134846066202),(2145,19527753808410),(2146,34290919640),(2147,2291069634507192857),(2148,4494256488447059094),(2149,33484826777),(2150,15491462935185),(2152,5912387943879447048),(2156,19526673773585),(2157,7049264363806857),(2158,10033596720490504),(2159,33481125529),(2160,4493411031109430934),(2161,2994733600485896),(2162,19593791303728),(2163,19662107328025),(2164,7930873647545496),(2165,31734471363),(2166,1659296984070367240),(2167,25140474513),(2168,4404105247472154),(2169,33484812405),(2170,14868009003144),(2171,16042560671909),(2172,19533124090388),(2173,34290913496),(2174,30252831392),(2176,2273154701721233337481),(2179,8670227180917398),(2180,5588619561984085017),(2182,7367300252774537),(2183,5921439235773062),(2185,2254617815286635663541),(2186,11971017158466116),(2188,14039616135309),(2189,8601029356923560),(2190,1173121120883195418),(2191,10351428197436934),(2192,25146780326),(2194,59091664),(2196,7982875949593),(2197,16039743163012),(2198,30256763537),(2199,66974903),(2200,9859949053882897),(2201,23932512403),(2203,1803695023394660356),(2204,33479303328),(2206,3970782161138690180),(2207,12599998097555),(2209,6836922120737924),(2210,8987710757367458),(2211,19589218446350),(2212,19657938711054),(2214,14595962014345),(2215,11757088458445326),(2216,19257708261896),(2218,5911824443227778568),(2219,785430489233037210129),(2223,25140472974),(2224,558107830107083554433032),(2225,558200063828146558086152),(2227,2272956331818542517910),(2229,7514824228755220492),(2231,1551236128045983034544710),(2232,171807),(2233,66972859),(2236,7047339143139972),(2237,8776947720344196),(2238,2254563516436635204108),(2239,8177644727994889),(2240,34291178679),(2241,17141943347913),(2242,8847524772546700),(2243,34273584287),(2244,23381421615641),(2248,17139791915673),(2249,30252810385),(2250,2649291673991525449233),(2251,7514824228755220497),(2252,19527747515417),(2253,2143431396337335214212),(2254,4902736169602916878),(2255,38401764895),(2257,30253331089),(2259,7984500744212),(2261,14864923570824),(2262,13837221048980),(2263,11978432912009),(2264,4494115958587740834),(2265,26749511816),(2267,34291184366),(2268,11635106588817),(2270,1792492405704369972356),(2271,22967089928777),(2272,10071468409634321),(2273,16864778488452),(2275,17133872687239),(2276,16454879106703),(2277,24459375129),(2280,33350340276),(2283,4403485692672529),(2285,14536653853461518),(2286,66974871),(2287,4602202692574348450),(2288,1118157802722487996950),(2290,10068163423644689),(2293,17548748612767),(2294,4600932475718939798),(2295,7931148401453193),(2296,19661701529105),(2297,19661701529102),(2298,17556945863842),(2299,1018473647945519507741355025),(2303,34290114223),(2304,47270111824),(2305,7754883078363205),(2306,33065624599),(2307,14538715573272081),(2308,17135757513375),(2309,19662099986969),(2310,5766898775221875217),(2312,12185801661065),(2313,9857678894709273),(2316,4313690222568496273),(2317,30251761809),(2318,8143080477519510),(2319,34290909813),(2320,7047339142091398),(2321,3284824958128164998),(2323,850136516596331980808),(2324,16448427479207),(2326,2254899825121440793),(2327,19533124090380),(2329,23376050819604),(2330,9857680237408788),(2332,11694759893809681),(2333,8736602387934743),(2334,9856648229431313),(2335,8527493062551195),(2337,25282045103),(2338,1893767015942070276),(2339,2182033468608229908),(2344,185125),(2347,7259957204163206),(2351,15147331820165),(2353,4902630611648519176),(2354,29711496874),(2356,4403268670215775896),(2358,19326965660180),(2361,34279880367),(2364,58123888652),(2367,8987709010697890),(2368,15147331832453),(2371,27417975433),(2372,14045251968653),(2373,17555470255266),(2374,3735817413582200452),(2375,17556679805063),(2376,6626778619859495),(2378,4259644135578885284),(2380,10701623995420685),(2381,31328406153),(2382,32140282060),(2383,14250078461599),(2384,32939009701),(2385,20079519484429),(2386,20149464254540),(2387,14321487269511),(2388,20079519484425),(2389,32126883471),(2391,62766766),(2392,10351839440555526),(2393,66699328),(2394,16036111405223),(2396,12674015933009960),(2397,34124395073),(2400,17488091893800),(2403,10700453748678157),(2404,16035036089990),(2405,4204719950711295108),(2406,12530342776457),(2407,15828877659785),(2408,16448426692230),(2410,10317281478887464),(2411,5922471102452356),(2413,16034633436815),(2414,17488091896878),(2416,30254925972),(2417,14680488693217812),(2418,17556546373836),(2421,785159744528819698201),(2425,8986886527348377),(2426,17140997254809),(2427,17140733544596),(2428,7982883289625),(2429,3418735993173004),(2431,34290913433),(2432,32808217284),(2433,8317006100077112),(2435,34156379201),(2436,4475924120346118292),(2437,17548613347990),(2439,595922200399177536163624086),(2440,2273263210943626161295),(2441,34290919649),(2442,17074570515112),(2443,30253334161),(2445,17556665624210),(2446,16929599083161),(2447,17548074373785),(2448,7516303142908367898),(2449,4602520039787431074),(2450,1996074744839839223940),(2451,4258729891928775216),(2452,33065617046),(2453,28103220877),(2454,13766475698716),(2457,10103422970268686),(2458,738988346639628114956),(2459,15973171958408),(2460,11978433175173),(2461,10067203499766801),(2462,25280464532),(2463,2356489518816870354594),(2464,33341663349),(2467,66958011),(2468,5160506106352254490),(2469,4406368689469977),(2470,4475042306634838036),(2471,19661701529113),(2473,8949629261741599),(2475,16860475116164),(2476,17075360851621),(2477,66968759),(2482,5921439236297348),(2485,34150087289),(2486,93859),(2487,17553723324064),(2488,4476204769075349640),(2491,6132957785692806),(2492,32927468181),(2493,295536007888346133676176406),(2494,151314436038833220786751550486),(2495,20080727443977),(2497,3284824958128168584),(2499,3736100264967216262),(2500,12938201030698),(2502,6626916070092853),(2503,16860475116173),(2506,7893279110627889),(2509,30256766665),(2512,15489718126728),(2514,4406372984437273),(2515,3753903964982386765),(2516,2254584679219609105),(2518,5984022706571452940),(2519,11757019470257695),(2520,34288006839),(2521,7892857121956369),(2522,11757019469455886),(2523,12531135709241),(2524,12529525096505),(2525,4370504641169929),(2526,4403897478429210),(2527,16934033518239),(2528,8326479101469),(2529,29711231663),(2531,8316386023393420),(2532,6415529569189407),(2533,16798347274957),(2534,5268521370842581508),(2536,11553609113116),(2537,25146254511),(2538,4902735617424890888),(2540,34288015031),(2541,11976548844081),(2542,6415117267010105),(2544,6627536026018444),(2545,14521590422153),(2546,16242942762665),(2549,16317309628629),(2550,15829951401615),(2552,33319350337),(2553,31320001161),(2554,49378979),(2556,25279152193),(2559,2713461426762260),(2560,25146780335),(2561,8989219360169615),(2562,2623840927136948959770),(2563,2182315153505402393),(2566,3848347209169083053069),(2568,8175236216605832),(2569,14868008937993),(2571,31998188233),(2572,11263474170358320),(2574,16383207119502),(2575,17551303466641),(2577,13763248169536),(2578,7612422758410375),(2579,33065624729),(2581,14536653850295825),(2582,9999038878594073),(2583,12529510150681),(2584,3736205401867753608),(2585,66634304),(2587,8316456219255436),(2592,7444104811782878742),(2593,4088064381053465),(2595,3027142627266276905489),(2596,14377965365780),(2597,4473986359383850527),(2601,8987851014893218),(2602,34279878319),(2604,33468270233),(2607,17141402517137),(2608,34290909856),(2610,30240748174),(2611,8988394725660298),(2614,12390349482628),(2618,34279874207),(2622,6625675335442957),(2623,6489025786398395913),(2626,16035841395332),(2627,34156376129),(2628,4187445390393037476),(2629,4476204769748275721),(2630,2253878925622256140),(2631,16105367754383),(2633,33344802856),(2634,14179604701327),(2635,17140329846928),(2636,16863704746637),(2638,4602481962477764239),(2639,7259957204163209),(2640,30256738961),(2641,30251761297),(2645,7317582353863036967),(2648,4974933056136686084),(2649,66974446),(2651,33484298981),(2653,17556950864097),(2654,34154072750),(2655,310071218169265385156247110810),(2656,11056491107476509),(2658,2181716330374512154),(2659,33468277910),(2661,20080727443981),(2662,17144220045977),(2663,30253596313),(2664,8989156283858585),(2670,6626091412509193),(2671,15486488490641),(2672,33476144821),(2673,9856649445257748),(2675,2182526809497419281),(2677,33603536538),(2680,65061440),(2682,31871062732),(2683,17486880005263),(2689,8705411282995336),(2698,2356454091250584870562)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31565,get4 s31565 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31565 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x673a9c2644832621e840a2508cfe4839a827d2a0c291e9a59100c8ce67698da59888eea7088e61f99919091e7b655496566b6830e67384023dfa602255a03a0c6801289288622c582462509a828cb92090f4c4fe889412b233a12a3418c6234c95520f48fbe904812a6b6841a59588e667388f670980f2614441b2e19f5d0f4c8ce5549ada67396560f4840300491da64443d33dfa03a980835e004a24a2189cbe091e24a2c58f7e3418c622eda15a6969a9e03d89a641440b30c081fa00f88a202c88ce06f82460f490922338d02100a9c2634965a645872223e440323399d10f4d09219799d2596841a3dfa03a0c6a1f2450920a004a41a6344247233824502cc30207e803e22883d2233a12a06f8402904812a107909234099d2108991602c9855100c8ce100841f4249659100c8ce06f909210099d2106d91600483261d588ea1ca44033408f7e80e831a674842287c913e4519142475a0c24828012218838623aa46a876894283aa15e03680f21c59a5e141985639da82104acfbe0eca6523df812a0d7a0390f4c8ce228824507ec03e07e9ab50c1d0926ae41fb424803e51f803e0c09aba51ea3e906fc41a341a0fa10681be07e83061f0a12a3418b863188d320f48fbe0eca652100a98e9348f767e48aaa21243d33418c6255496560f4a7369eda24a85699126a09a5a2c5832606e8c050f4d656554a7b60f49f4a2098faa24099120c9824225e9b3a63343d39ed80128929a5a6339a9e21883862c591150c1cd3210c87c20f4a53e9048fbe0eca65284981f25549fa6268823684a8d062e18c62227896e107a3063f49f92336860629688de0c18da21e085328dea4be19c87168928b166a08ada6a7489f34c83d294f8fbe0ec8b863189f4a13743d31f095525958d06227801224088620e199126a0832606e844644f914645083e6830920a90983d283a89422f38272696a76a9cd9a9d227cc620048d1e3ea9f4a856991269697ea6a74827655987a2b7995d1f0cf7e980a03a0d7a12a10c8d328929cbe5278d062e1977a28b918d1ece92a7d044ff2719009107cd063189401106dab607ed09206fdc1606f84927e39ab906fdc1659687b21f09c166b6a12a340a24a2c58d0610c9c1634c81fa6a181ba06f99160c9887a111914645291ca83092520f480f203d9a5e9cd9aa28be895e3d191661f341bf06e8b167059fca3df801280ea6028be83860c689566a8a2d62d3912e06f41fb52b94b252aa24a2c58d062e18c62297977a7d28a2e8569a5e6a880f631189a646399160c9887a0f4a1da44a912e44d8c9e107841a0f9914248fa29e11189ea27b81fa06d8dc613f41bf8359a5d039cc468928b160c98d06916a46a31f841e106912e44d8f9e3eb8fa6450923e29d844633081be3d1a5c63b48ece29e92a203989e90c1cd068c1a12a2e184327058c6234ca03a1d9a4d20c188de50d899a4119f9282f8e2626b8aaa39147c370595551ecdc166ae475f73486ce7af440310c8d3210044833df8a550c0c9b6227808a22883023ed87b21208012558919642a88aa55f430322883021d78fb60e6897600991c51ecc39a25d8fed1d7c48200443033ed8c562e188a234c87b20e68c1e25d88e61f083021d799c6631990a23a8756214a832481920a47591f2450882683888ae1428c861ad86b2612831a3cf9ebe2bf9cd11d7cfb625d99be40988ea641a8321d7a0e125dcc563df835a29f9bf91f0cc263fb47b32cb88a22cf9d5625d99c6593842223a88620e18942481920a48391d6450a0c286c87c283a9a7a64287b2694497734099be591937610890262188e0225081ba481920a69d91f2450a0e282789766414b3f3ed8c1610f9c025218cb629d878d2cbc8a25514a7f8c89bed227c03e22744033ef8401295e3220d69bfa8159bde4024a3b2e1977a3439f92a5f4a2f3eea0be7e49b0526ddc16022499b35a9f9638d8c1d228c96a242803e6ad9092228490b1259f8d0c3c90a0c3498f32e8412a0249833158b863ef8c1e48ba19226f497b481920a4d29142321906d228c96a1259f8e228496f2e1a7d63aa48a300f88a225a9aba125a62e7058d5aa519f8ea689a6e004963a2188fb67e88cb641d8ef23379f8e6c89ab66929a9266da37e3468a424a7496b25a80891f0c8ea1f0496b00f88ce227493369d90aa6a048fb23b8f05236cb0610f48a300fa8be02288a2233d1963fb48ab7429911228e8be227d3566aa482f13084c61c0412b0ec8fbe04a47cb33d896d037c9561f2403f00f80de9f8403f037803e6b5481799c899d201cb368ab421b23882191f2ca3e2ab44f710584225dc422324f9ea9086c22208681d213da7c1060c32a060431723883151e4cc2aa23475b06e84d1197c65e64e88ee61f46d30999c7d197c8fa23a9895134cc22111442f7bb9dfa1589e3110ac75a65f440b872a09d100e126067c19e307430375594169ca4243240a831060c41633d844e451a0c230c933224da17d04ac842212877214d9321) (ReplayFast.packedGroup 6 0x3498d062e1843240f8cda2938a52a759dee313823e8a1804e8af80ca7e9a51e0f1cf829e5434f10c8d0640f9deea7591c210c8d063138b86349903e0ed8cda08f8a528a1a37a0d383c5102c1e200443c71dea2650eddf120d7c6063b741e300f809a50980e6078809a17b840908fc35e2624237849823e08da53e10f84320ec8fce40fa76240ca3daa0183b61be87821e187460f18361102c40a0398c4e2e18d260269f8e13c9f4a856849ea43860f0e88fce13743b72e18dba26289be0ed41d707582ed102c0e6078840a02685efa4385373138d063528c8e0ec8fce14d868a9dfa65200981163e087bd14dcfce305440b02680e6078840a7e3849e1198fce70088020094467026a90d106d20a484914239589f2111440b0398d063138d4aa508b5610f809a594949203981e25ef8d06313a90e3f387627008116672802628a88f20c68419078c09a00f942603981e20268409078c09a6b481e20398c4e0268d02a439f8e13c8762127954e0e88465078c09a63280e602681e2102c3b2a438fce1a2a6b6335903a9888489078c09a69f809a07898de1028513026954d078c0e63418c4e02697be352a25aa508b162d59a565949a9a26981e20838a42999448313c849d106da7e9ff97bd102c09a5ef8906100c09a039a07e6329a7e5ef81fe06e8d290bacefa0ba43c792fa50219c43232908409090cd02409a1f2917a98222e831a06a875213985e6542412b25389522c441171e3a0f5039c09a1f740b323fa239026c96a3188d2602c81162e180e63ef848209083a2026812a0c890926338fbe0e88416a6f955299d915a450a1b26a0a00a100412b349841a0e884823ef8b8631898d26b68d0204a832307a884904ac416a6f955699d81fe456916289291424468b16113a8269ea409b25a811603982420f18f6a3d19d2a02c848210586322439092644812a23999ce40b860e614809a21d849a55487262508512482412b74a99123ef83a27e98d2697aa8b2318a63a2128842614853a14d812a1d488760c885ee6a0831a33f91cd18cc41a3d19d2a12084163ef8c626b6991634083a27e9a63a2128842615853604a875221d85ee0c691cd17bcd0697085ee101412b3418b86349a19a04aa2cd183c3a23ef8c62a13a02e87aa84a8d684028f745ef7de89fa05643233188d260c843c703984e2090c0b225a8116039848234182423df83c61838fee64585ee0c996590f1c90e424965664483c652f460f56182423df8482341965a6b699160df887a6598c4605e9a5d17bd65a6b698d234089064cc44835f085ee106848117bd7c217b8f7e120974a5628fbe3419fa2009a24a1d8849e41d8b162d5976e2d88ef25e990261ed97a117be626120d0925f1441b349a5eaa2ca3e9100cc62349a15a260432328e830e10e42433ef8c6280ea6020279f8e89290061278b6289540e725a811634180b20398c9a10080127cc9a464818322529841a12099120909ad9120c5ee1c9949e3418c9a17ba24a2c59f3245892661058c6234999126b6985264b8fda6739a828569f4a6a79a5a080a29e32092f60c6a03a8e3898a3da848117bcd06a509551106c01223f84163418c9a3ed80269899076a509912527aa2a9eda2390c8c01223f84163418c9a3188d2610690920c6a5c280e894a3da832252b9916715a23a674a942555a00e1c99a86615898a8e38483774843a28e441f341a941100c4020c8cd063268fed04ac49a46640e725a811602c80e604a8d060049f32457a0c23fb8322595991290983c7311817a696432323f90925969e9e64543076969f32457a0c2a718f6258b40e725a81163418c6202c812a5f08012562974a4f293d27e8a24a05e849e5e684f22d597a25e98d1a26980e504ac11625a80b23dfa03a0d7a6023189f8e892849e13c9cbd045c96a31880b200f841e3ef83220e897aa0c195861d8811666d95426ad812a34098ba4de81fea46804a45881ba0c6911a69b84067f380da18c43235ea84163ef8c6258e8306561860e1d899b612081667eb93324569a461ca914247d933a481a6264059ab63d1845206a832240998ba22e905a17985ee3b284fe1c5894222283ca60f874a13985ca550849e6f4a1b20f144ff19d87ee19c448323c8906621441f25a80b200f841e0c197aa3ed8bd25509b4a1e58012318a00e69ba15a10f947a7f9441f25a8c6202c803e1078306120865e18384fe1cad63a0c998f90c1c3066ad465f004a6263de8482318860e1059f324569a46450920611481aa58e886225087163188d263eda1063ed8c62405a8c27009fe6127903a12f84c613ca9ea19c460f3378cfe3548d4a8749a6d13fd2f64cc95e1120c8f223f9c16649441f02c803e5ea441b34092f5102cb1a8a741bf3df81bd100d7c642497c10c3c3562624303232a47e2354247183870907ee3029b693dd06fe146120412b1c898b902cc30200f80b21249f8e6ad8ae60c140b300f88a20c081be07e80b2233812a091a7b65548402595830e)) (q (ReplayFast.packedGroup 6 0x790a66738ad6004436700790a61058cf630b833602687629e4836664398ce004a6763e88866039915a1d483150d9c416007a7ba61498cea6280110c5ce5e0c540b313d801e0e790a60d997c200790a603b838a67380b25958892858a1c600480f25ec90710e2c3360269366643436700790a65f0801e42982629ed80ee0d9801e429965663399ce23b8892975436700790a61d88012470801e219965663383660e2439f95d801d0cdc0b20cd839e133433702680b20cd851a1e78f8e144849247088e676c451b1e7a681144c01e42997c113fc36a9a644f702c84cf02694250cdc01e21f80b2026942630b8cf60cd8f56775927e1d484ce1e7836a3e387ad04cdd0e0838132458448f86da3dd120cc4e341a4be07b854278944676379a31110c55e146443b4118ec5106cdbe6b8440b022a565101c57aa3f44031239475093d03e09343e30178bed01bca7a01b43cf1f8a6b106bccf606b43bb01892cd0edcdca77a439f9e0801d0c3cc5a0c3435f02595e50d3d0ae007409b3f580990c8ca5e17a430731083e1048e7ea04842bf2c6844102cc0b27e3424300780125f09a5a6a78fa28ca9f3108fda9e6569a8108de88244a419f2b386ce3c041334998321032d14611140b300780b2067801e7ee80b30328492126801e3f59d163418c4e06d949e55497c202c8bbe3e0813200488fe7cc9a46481823693f99ce8039a827d2a15a696a9ce6a74237007801221981e39ed894104ce24a2c5835a97089563418bbe3e084925f0849a554949e3f59d163138b8697983a21d889f689789a2673a366696a0ba23c80da310a43a27a9a9ea15923102cc0ca12481b65f084161269552527801e3f59d163418c4e009991221fa25e0048fa202c88fe7cc839203991e280387169ed872645787526739a8261491de0d7a4fe0c3883210ea7962718e06141811e17540cb0078132007823e03281e20988d06313801e3f5889231281b6529949e673842208d9a8233f81ba0af801209088ea0ee8e020c6a7b628a81150afc0ca06d99ce10881e208d9a8206e8cfe0078892098849e0af8e0223b853663342bf098849e14da7b508dc0ca06d99ce52794a607882620078fd608d801209083c67d28116696a7b6520424300499ce64488e67c48a3508dc1e2098849e351a249078c01e08f801e08d801e312889203281e23418c4e12781b65f099ce1058d6605988f21c680da4578bca644923a0c6a24a05ea5c22c58b560b987f669689566a789a6279a80e39285e2614423f4299655078c01e078823712590a655441e33138481032c0ca007813304c819f4269ad904cdfba00740cb341801e3f581e2127819e4be813210c903e3418b86032883e0d387b1067c1e21278d060078fd64be849e40f84323498d062e18cda20f8a4e06783b61ec87668e88f267d3419f40f8432a758d063138d262e1a1263f382360ec819d078c49655a81e200f81b65958d06313801e892a25a52997c26a0949e6968b162d5841623f9f326a7a48e4588a420c692668a78a2a083a4fe63341e300f81b659581b6341801e3f5990e89683260c197c106dd0a6007403f31384f1007c01e00f809a50940e70e4a0c67cc401f08f809a07880e67e3801e1248dde13d849a0efa24a2c58d06313803e672801255397be7cca00e4569a4669f914247d933a481a15a0af990e2ef835a970914e2a58242250885e0e7825662d9cd699a9cee72687ee1f681b672b9ccea58a03ea65439f02681e20049f326919206250885e0af990e039a00e69f9f4a0e7902661390e2179873e13f439f02681e20049f32458911a6a9985a08082961cfa915090c09a672871618282426b442bf7159ad1007c0e60078262026823e8928b163418c4e078a90e672801210888ea0e7949243f840269fa1b20af9146637a0c252581160f38f8225fa601100d492a438c4e7d2a15a0f1843e04582626378942483a0c20f3d6527d49a550eed872827401f026823e0399f8e8928d063138b860788d26672801255384962d88b660b9a4765ef9c4e45691420e787f669f8cfe827831a970a03a89e8996005801e3a183ba4129db6613439f2399f127c783ce64342bf06e8cfe106894108fc4660af840a098903e03981e2026823e470809a0399d1609881e263780125ef8416a259f3202c9162643911a100835a970a24a2c58d063138b86349a15a0c38a8a62d8cda0a580da10188e20e7a67a10e423f40f9f8e341849e4a2823e00442bf102826207880e602682be470879a00444bb0f1990d102c40a0399f8e1268511102c09a03981e212ea24a7e38d0617b92fa127817a5ef8b561029f3245892666329a7e6a6a75e69545ef7e3a24a2d8950e08f849d12edf8e0af849a55342bf7d38f1a10fa2e63f09f8e8928d0631385ee4be849e05e82e60af82d620ba4fe9f588b212ea78d17bdf8e8928b620d3849d0ebc7d61f6a03908fc4323418b8640f98de20f83ae1ec80ca7c79f128f5824e1899e72784882279940cb) (ReplayFast.packedGroup 6 0x5b7422301f9409043cb3a68941072748765040d6de24e8221016c07e0b381ed003c00e0168101023dcc6a0e8729016c05a003867e0239ef60a281e6537408f19f800e0168a5e07994de0a29dfa0239ef1016c05a00381037a38a5e7739e8a023ce8e022cdd6952a6fd01edf027819eea2778079016c00e19f8a9a297805a7c19e067baa6fe45c91b20409e3e02287d273a408b003867e079866e1bc8721016c05a7809df63a38dd23b690da46e912277c405b017a79a460917243691b24489ed23759ae1003c00e03685e25a1400f19f808e00380aa19f866e179808a7a09dce7a29e8e9bfa77645f905648a90f67a483ba79f942240689c2749805a9c4408b02a808a7c19ef6781828a017a6fe45f922a43d83ba0419eea2709421022c10e1a7918a80a917246b87320a29dfa9bf9ef1003c67e023866e0039dce7a29e160179e8e7a0818e9bfa77645e917e41591ee48a90f67a483ba37a9e7e0259422267901a270a24a749808a73180a609d8105022c6f2231880aa339e6e022a6d61ee8899003c67e02383420ce9f060039e050cec67e02386a60ce800e5089ef27398b0e1ca472f0a28272737400f19f805e0ce8dd69bf942245f89c243d800e7349cde24f828a89b434319f808e0d09f067bd9e06375828a01787bd1a5c2a275a434319f9686036866e06385ce1bc88c6a3397261a983421a59eb91a9dde21a5c93e5b743439dd819b42496dd023c08e02a835e0669dce7a3805e9e6916e80aa5621b29e79066c19a7c19e02043805e7f8a799066c19a77d9e063748e8e386810e1a7918a464a02a4ab920246b8ed63bf90921cb419b017a79a45b917280a91b204381037b5893a1a5872d023c19a0d7866e06381020d7818e017a79a45e917e460912643d90da0ce9e7e7319e8a7a39e6e37880a63a387c23b681ee0239d261ee83ca016895a0d0433b1ed87d21f9419b19b819a7739e0676f86f2778893e62a86a677c419b0d7805e9e6917246c819a785825f0ce9e3d066c35e017a79a46090da0aa866e0638e2e09786f203188c6066824aa338aee0ec872279f9b9237881ce37a840a2d38e7aa4ba1c11c8d4de5a787225b747e77369cc673a9cd613688c244841cf7a29e8e7a48e8e073433b4489e29040ddce77d9e067789caa09c80620ce80a646d90f204083ca7449d5a02382d607b47c309882d672887c276047d309c87c11edc05e7b99eae79f9cda375893e1ed47c3136917246c8de2017833a1efe26e24f9ebd1edc27289b47b31b8865ea7b8e328b947af16ea5b51e6ca1e1d6478f38e8eba1bda52a15387623c8477302f85ba1dc478320695051deca0a7fc477301f82ce965476729a80790cec2720ce475b38885c687b472b2b396fd1c6c95a5c1467353796ee03d956d197caf28e44633551a766689462701fa6c9183cebea47460b52e960603e9599083c60a536820e533460b07f82025a545ef3eda92e4fe45eb17b85ea9a99a3917bd78a5f188f65db45eb243892266445371fb87ea2f1451b0078cfe34099f9096c0f6311923a8308259037cb8206b80de329451366299963d3999913dc01e53981ba5df44cf0d8a8da234442b01fa3350ffc82a07a439f7868ae10e2d95a6804367679895a67c434f489a2910d1e8fa71a43370cd94ea03f95210cdc0f603c98050c5c4727d5430b6828efa62a425b8aaa0d5090c32a1d642370e18faa909823691641b742b81b5089cf463d38bbe50941d72928b4a08981d508fc30a336422b7969ece1ab9e35078c3461dca265012dc0a0999cc5007c34e012801e06dd0a66b041838a689920ff41330ca87c9012c01e4268d2600784f62e08c2e06d804a31981823489ada04c849aa508cae8d1a4366a79a5a18389a60048fa20969f31060c1b604c97c201280e7a508d7632e87d1012c1b613d818206d97c204c804a026c49608a8c39012c1b6039804a02684ee5f0409b02681b613d8012673a162595404b02681b601284f600794c654794fe2249ffe23b914248281e1039c09a06d804a13d801e55697ce59899da125832a7ff914649da9468c99a669199329026c336026823e0398132a50a786643413301281b655440e706d823e0908416039a0ca12698ce6a0a34690d9a9e04c9a59039c01e01281b608f82426b6841613d8cf630b833654094fe85089065448fa22199f32039a18245687520c594f5090c1b608f91c25f0423f06d84f608f8183060965508fc1b6012823e5f080b2554423f06d804a55697ce4b281b601284f655697ce125a9468c9842902cc4964c1404b13d801e02c845a4298182012839e0d9823e1c996566148c6698f80128039a828569f4a090423f00790a634999ce5958ad631980123f383a2700a6b62128cc63c6a2ce7d2823d0d9c01e0cd809a8b9876264380123e7886623f80e61d4a7a5012c0b213d801e42982620e7a7b6060801e429841633d83660e299ce63396568f881fe0128c6645691620c69142446a1ea86c80da6a093829ea438b))) (q (q (ReplayFast.packedGroup 6 0x1ef8fd63189fce8568a9a2849e7e785a522385a5aa13648c37d28eba38882a2318a15a8fa8f1d0a8df367a490565ca8fe679b409719f866e063800e3ae87ea0269e8a04182fa0259e865c890567a488c223c81ee23d8a12785a5225a185d60a882c689c48f74eb8f122d5a34681e832f892832e5c148c302688ce025c2fa19f87ea1ef8c623ed8096a309c020b58cb635240971ef800e38882fa0269e8a7738dd619f866e0638eba07b801601f80961e39c0a79f9e16157a55245f922a0ee9e822308b6e3c98e6a23248c30038f1a23048f3005807e1e385d64b448c370588c10cbd6a255b836a0cb9d2523bc7568ef48df24c99f1234d9be5589991142c7de5d5850a004471b1c6922e0f348cf7a1971e3fc9e6d20fc5ae7e7404b0129c791c9de8615d9e6d0fdc27673142a319f82ce17541530fd83ee307410712f84c619b409b02697221ef87260be409b0be81061ef800e38882a23c68f0a054843e70593aa5c896de5b196fe42a90263469712318809a56184f259c80125bd9c56109a33e29096a2456a07a990a2365c141531ef82fa0a8800e1548e6e232866e171867604181525b742a30a8969e9e896dd0a8c7be39d82fa041800e4ea93ae5c8969e5b7893e42a971231884f25bd883e16b9ff29fc82a2981483f39b8e2282e8fb619b867e2308eba1d8a3622e3883d066c19a5c9410704182fa1ef88ce5c887275b78fb642a87265c448cf1c8800e0be8f1a10f87be39b88ca19b84be7f948cb3c6843e1319fe5231d6de42a97110bed6de0be9721230c66e3aea52922cca7a71c48033da8fe10a8c6360a8868d08fcb863168bba7c5823d1edc7b620090ae429971920fe7f20b1883d161c586155856e77f458776f858678d48af2f6978922ace2238c90150e0df4a3caa97a2d1a24a0e048a302184be228900a81ea6ad228c08612fa90a1d68a2281ea189227de3229a9e2d18cc6322b487de1c7886d224da5a42a9a4d21fd9f20f2961521dde561a19e3121bd5464df952920fcd2e173a4468ee90d120cc762955482362a90a6633472f77490090f2c3ca981472b12fa07a9c7471b040a1be0f3468f1a39cba1a19cb51a3c68e43e428b0a2827e722442b1cb9c2e09e9bc50f3c5d238ea911040c42a178400f5c896de1fa83ce00381027a29e8e4159e921ef8c627f38e068759f4a34284be1ca90923ff972679b90764c28cce0098e0e3998e2e4639e167fb88222af43cf0409e8a00383ce5c887ea4158c627a496de38193ae5bd84be1ca90925c9a36e4c2a03232d8e665bb9ff246f871a79f47eb5c487ea5b7482f5859092595482b021a5ad1f7d81261190aa61447574ff94590f3c1027a2800e5c79722415908a7a497260f3a6b67d39e6a00496c61d596a21399e6e21b96851bcc6f206dc1b61f7482729e8a7279f877a7a048232978e8e2a6863679f9e4637486b63b692e64369feaa55883615c9cc63b09c09200d71642a97291fad0aa5c847e7686961668d9b0263b47d3555955242395450cfd52a5559092554431f0cf831e98347c367c9a1a67990b2689410704196850f2c7c20f287711f0dd4a7188a7a75147bf5b7971e42997211edd6e25b690a25b947af0288a0a89247736ef9c3629e9c2909cc2726ef826a6f147675b996e242296e909cc27209f9c5d1cce6460cec15a0588c727ce415324f833a0a881511cad09242a90a65c997120f6971d1c9cc6240546f3a789a251aac59e15a9e351a9c56670646931659e2117fd546425954d088d55255190a255341cf0739c321659eb5073c59e1669c19054dc1a7349eba2999e49016c6aa1a4868e73a400f003805a77381ce0549e161569e6d073c1ce016808e19f415307380be088867e01f805a6e49b96003855219b818e13181520568c6e7d2a82e10f804e0e58aaa96786f27609f421294223073805a19f808e19f822207345837a1858e79b41cf0169dce0039c0a1629e6d016c00e19f805a0798105067c566778410753787265b7405b003866e19f818e04181ce780819e76fa52277f9bde77d805a0d09df9067c106073800e0679dfe1669de1067c66e1eb819d073c00e19b867e063858615581ce78d9e3a6f79e2e0169e320d0ca6a5bd41cf19f800e943857e1619eb6067c0be19f807e003855219b818e1319bde1dc9b5238b8b02967804e1819f429ad96f65c996c659c89227b141970659be21679dfd065c5861609c31041c00e0419be21659de1041c00e160857e706408f0b19d81003c1027a29e8e7738dd63a3800e702867e0d08b027a081062978eda4bb91761369dc21359e7e01c879e2a48aa6749808e19f807e6e49b9619b84c602d819679e8cda41a80265c941077a29e8e3a39dce19fa50e731819e78581067a19bde16e9e7e29a982d041de8a7a38dd6384810679f81ce4b685fe95c9e92270a931073de8a37591724ab9dc207380724069d250d0c67e0038102702807e7a29e8e3a39dce19b818e0b381ee3758a5e2a68eda85e9e7d0cee7f2) (ReplayFast.packedGroup 6 0xce93de991a36d062c076062872615b85667ad418b068818a01d81da15986f2041800e0079eba07ba7e61028fb6465a53698199f22ad80921e6907507bcdf200781ee007840a18c945a04541db01d81a206281da1bc9c7a7a2a7e6003801e102919694d9e7e29e83961e6a36e02499f10e5de8a71e9e7e29e8ab667c41db01d9e8a068818a9f98086041800e00786f202381d90b8cffe40082e1076db926ba840a3ed91960cea53631a8a1e2819e7e7a08c1e29a80ba67c945a88781da0e590c5043c10e77342e38808339068c07606882e10fcc65215b856a70c43cb0b19d690b8de161a49bf107bc26218d829e792868e734873676e41c744081c5068c076068856a1a941a3702857279b419f01d818a7859dbe15f9e21062c076043819e773410f156855679b40771bc81a201d8e0a10284be2528fb60fc80a33158c6a7fb407701d86f210281ee703809332da30901dc1a21bc840a3ed8092028810e0b082e60b887de07b88de06286221d080765d540a31de80a27fc8c52405418b0628df24328a1a862a6f20f2410f1d3a3fe2dc409307b81a204386f223780924bc80a21d0a9c2142a13a78c410f23787ea21b81ba007810e72243fb1a895cd0f2c3fa0f2887e0aec01e55b41a31b8874e06882e224c41a3157840a1bc8fb61b8874e1f781ee19e8ab606882da1d38dee38890ca7e68a160ae9f59068d08641d81a232d8ab9157c6e21d387de07b8922157842e15888dd157c55e23746e310281ee19e86e21c4431300799f10b6c3120b687710aec2ba23c48270ac88c1157c0926f7882684e89461579e0229c9c6d251dc3629c9bbd250dc726fc828278c41ef18a81ee0b282d219188f21f7493f604801e5a1493b689801e5c441ef1d381ee1bb87331028713a5986f107bc64624c807e1f781ee22c840a34b874e1bc8fb61c49c023c68cc610f873124cc8c21f749230b982e223c48fb38ea45223e8545243c74e10289071baa965240d01631a816123fd41a9ada59923ec02a1d88f2d23dce6e7f948272099c2d23cdd6a6f5855e75648cf6d2a2f217648c32309ffa78848c3230855ea6e9de1230dbe21569c1922cd49e52190aa514483f3d9a966a494837292a54d0a8dbfe1ab9c2507bc1ee0a89eb61569dfd209ddfa1579e311b2df0678e86ca7b446bb3fc941d103c40e70e458f1ae858d1eeccb27884563204a13a1ee856229c9e01204defe29c9c8d025c0961ee826e738856272a47bb71b856272347af7179cb6738834272a47a71d69d691e8cdbe3729e011dcdd5a75a856276946bb1ae9cb61ab9cb91aec6c61ae9e0d17dc5f677687a674445f71e887ba74b458f7359e2a1ac9e4d15eddc676f86b272a42a30a881ed15dc57677f9be21689de115dc576162858e70c45777ad859270642a315d8562778409b0269c71062c2a215e88b278e40930249ef20629c9115ec2a21dc857a7bf8a7a723453f17d853d1d6dc6a0d09d591b3c72a1b3856278186ca77c472b7c086ca7b346cf1b386ca781834272546cf77c834272046b738484b114fc09a05a853e0d0ce163728e52928a5450c4c3420c445f705a856214fdf021b39ce1143e6b636485490d0c342158857a6f844db1b09ce512de70e1538cce38f907512ccdca164a5aa0f8440f6ff88366f143831b09dad0d7dbfe70e86c26f1434377f9c321579e350cbcb862eb42a37b89c2a15e9e2d064c2a20649e3e1ab9e610a8de4e7b586b678a423f05c8d2e9ad90822ff853d07bde3676f858e78841931b286be783418b29b9ee505ade061b39ca9026dc961b39c5d025dc7209b9cb5024e74e29c8a6a721407701d9e3e78386c272d407701d840e1ad9ce901dde621b39cb9003c7ea05a8c62003818a5c8400f1fa807605aa1d6025810637c9fe602680960038df21fa80767d290ca79b875a7028e22342816a3188d5285684f27f39b927a29b960e08f1e7e586823688eba3ad8eb21049e4619d80920d79e7e13980620648f967a4900e4158fbe5bc94e25c096ba5aa972e27680f6214846e4ac9575064cdd23428a5e2e5914e25ca8da486a0fa08f9fea22985f505ac7ea01d9f4a0269e8a00388ce38882a101dc7ea01d972205a8c62062d6de424a1f65c9416b02688ce01dc09a7a287ea02581060038df21ef816a01d819206290c9064c7ae2d9834279f418b1399d820b5849a0cb416b025809a7a29c7a20996f501dcdf23889b926e5809218d81ee791802a010816a061819212d8e92731818a82e9f1634180a279f8946136850e39da6261caa5429bc8f0a79a9d2615180760bf9e1602b91a212c44db0289e7e37c8f1a7d5968e20f90c9062c09207b818618d9e463a48192010818a3889b926e584da7e58d060289e7e20483430d09e81204cd42760450f2db95367a044db7319e463188df23889f561d690ca702855216b80a679b9e167e784b25a7919e3c3a01e36da0be143880240388129509e69025c7ea0269e8a041800e19b867e7738dd6025a1d62309e86)) (q (ReplayFast.packedGroup 6 0x4785d218d81ee0a79d6a02b84a9047c11e049c6f20189e3a000800e007807604d807e04982ce079825104dc06201d800200386f208a869604d425367ca2f6227413706a8136076422b01d8002003806278e85ce007855218d81ed067d1b646c92de4ab8e5a39489c20678d5d07bde167839cb6068a01a76e419f2978a7a7fc9e2d012c2720124063000800e0078076018867e1bc819e17180aa24e8f4607b840a3ed90166d280a231596162ad9a1a0caa89107bc5c602a8f4624e801e67c840a3cd8fb667990166d284e62cc8c5658598eea219a19067c6f2000800e0418076177808f007945a39b9fe610240630188002003801e01d893a067814a0a782ce0b1808e6799ca2768869a2c98b320e599f2a0f8409067c076000805300386f224e801e076812602a8f461028f363ed99e64059b4a0148c5658592ba3e49a19049c1da06a8136003406306781e61bc807600085de39d85ce067826218d80622da82aa06883961c28f1a1024063003801e67c893a51681061548e6639b8e7650899e69938b3270b9ef27b78dd20d98062686840a68d930a1cea26e41591b677e9efa7f68636a8a81261a18395067c6f206a8002003807607685de04dc93a33a801e39d99e601492ba450845210899927058409049de520ee9e55047c0021778075035c3f67a0400301d874a000409b3fc80d612a4003026800278d9d6a12a9e223fc80d706480af6d28fb610240ab40286f1000c0761d28001001c7b29554003000809a01d8552001862202a9efe7249e0207b834102ac00202a86de1888396001809a01d855202b80d605f84aa053813604786f295588ce7058fba2a3411f3449ace1b340d701d809a000862217640af1b786220e581da24e85527239dfe7698dd6a6584aa460872a436a5561ec9eee20482823b89c3242a814e84d40ab0018002026807602a8622035839618880ae1318552049817e12a84a60fb811e04d932630d80423cb41931ef81870079a3105fc75a3fc9d91049c53e3fc875d035c5da01d40af73886c67b340ab1cf8075001c62a000c1da0018076000867a16f873e139839606482a201ca9ee3fb86f101cc0721ab9c760a09e5501cdeca0a09c81001c076000867a16f81da0019c92739826670d40070768076000867a16f809a154817e1cf83962b087ba3858dbe3fc8e524b692ae0019c5e72e8e92110400709986b271d400301d8002797873e15b400301d809a000807206181f206a8716076873e0e5893a0018b16995829244692c290081922bc8b76094812631a8c5250940071cf839619187a2154800602a855e7719e569bfa4a210140071cf839607681861c5855201fa50ea4fa35e297893a38585563fc8e524b692ae3b68ee23a490aa0019e561bc88b21d5840a84d8c6a3eda28688340ab0a8839501cc73e08a8395000c09a01d800273986467979efe1ac80ae1e880d60e54003191809a01d855200080aa01c8e1636f80d60e5857a07b84b1035c5521a081ee14540737969ce20359dfd000c1aa1c585520678e1636f81da0ce873e0e5857a1ee8ff239492d64b6a02a45c9f0e135800201ca23e21488565b79a26585814ea1182990cedbfe4c49bc5067cac21cf975505fdc326ff9bc60679c19026c0761d2809a01d85ca05f833a1b7862a0f2856225081d90f2c33a01d817e18a85090cec076026817e1709dbe1729bf278e855219e9e0e3a4833a0f2808a297a512227433b01d873e0ce417f01d85ca0269bf272d817e18a857e71c417f1729bf272d85c276f805e78e85527839dc205f916e7fa858e6cf409b01d85ca170809a70d9eba15c867a724873e1d2859a1948e222a3a55615887627bc82827b489361e0465301d809a1cf86ca0e5459b739857f09981d915cc09a01d873e18a9e5e15bc3961ab9ed115ac2d276a45633888af27e643cb1d28561035cd6e45ba6fd026c0761d2873e17285c20f2867a026850a3888a8e035a555142c5c21cf850a19e4567076855276b9c6a7568e8ea658dd67f48441142cd1210244433b68ed606e88c5035dc161bc409b076867a131839601d8552110850a0268e227e68aea05a84aa129839a0358c363cb801a010932505adc6a0999ca1026c16a026826673a8e8e02281ba1fa450b1429c8a0999cdd142c28209d9c5d110c3966f186c670943cb01d874a1cf862a0ce83ca1428442158caf22dd8e761bc444318a873e0e5874a170871615485561579dc67938dd69bf89362069182689952a11090da3578b3a795455f1ab8e9277c808a297a5127b145579c486ae7aa450b0e585ca0a843cb01d873e18a858e0e5d69e00798a90cec1925d541ef3f586f1076d4de0079529068c68e7e7419f36f86b9062cff212c407701d87dd051e26e77e407701d818a785814678d859a7884147068819e02186f29f98df201d818a7859e3a6d79b5a041800e007840a5169a36465905694d9a1a7909e2e9bc8f6e746832a58581da05183ca36983660249bc9076c40a3ed8632) (ReplayFast.packedGroup 6 0x1cc07225041cf3a88dfe3bb41cb3cd8b75065cea205d413b3a884be37f8a85021c13a17490166d2808631aa2f105dc08a3bb407301c82a1056c1760568195071c662174416b05a9c79070cc563da900506dc01e511419f2538952236417705d9c5d065dcc609b9e81063c4c6945417771e827a722416f00aa44105ac0167859dce0d09e85057c7a6769415b0a1826a737413b04e815a7a0828a70b415b0a08286702413b71e828a6ef408f021808d047c3f278583f21aa9bf1043c1e619a40d32a785ed02ac37a9bb408b37da96d014c10e78540171619e169489e85003c01e1fa40030148016003801e0009a26102808a1bc8fb603485ae3cd80aa8369b4a4058f465858c56686832a894a34e1f0978a2618b25034c40a1bc801600080d219d813aa5940d3005800e00786f268d81aa1028fb634b9a2633a8d16000a96638e9b9a04798aa6cc85461d8946e03480ce664978a0cb8422409a45e686913e2e0a5f669192922c5a3e628f8aca9539a09022c40a34b8016003801e6898052000867e19b818e05686f23eda9661bd878e284808a3cb98aa14b80d203381e62d48d86004832e23799e65e29a1a30a9155056c01619b815a102412704e9f4e9ad9301014c40a1bc8fb6005805219f800e007800254a812616b85aa6d284aa0d19d81056c0021cc813b1bd88f9014c016014812504dd69a016c05a2be412700087326e680160479b32102946e1298632760411f1cc801600086f619b8e3a003801e130981251686f21028f0a04588a237c810b0739e8679b85a270240d796680a1029c58277340a30659dce70285927a140630ff81ca6e4405710a80d6702401700080161b6806238e8a8e015808b20c8455015c05600080161b6806238e8a8e1d2862a16c85b607686f23ed9b4a01ec4aa01bc16a6f54063015874a0158016188862a018856676a4063000805616d84aa04d8409015c00200586da0158e3a017c8fa2a3405700080161b6823e1024017000805e19e85a6005806201586ea6e69b321bc840a86f946e1289da9015c0160189efe0179c927978176000867a1699f0601b807a70d80561f7407b7c19bb26ed85a6966a59e01e82b2136975501ec08602f882a630815901bce9a1a085fa22f9ed1018c0166ec9bb6000805e19e85a638b8b9e04e8c6a02986ea6cca5923ef80ce07a40571689eb9005c002017867a169806238e86ea6e69b3215180d2033801695780561bc840a3efa1be405946e12880a231a9da676789de22499e5015c13a01e89c20709b166c39bae01b816e099805629e81c5005c002018941a017867a1698e3a1ba9b3215180d20339afe6bd807a00d8016130808aa298fce70084fa009408ba5e98d61408fbe40290161f889b101ecdf28164063000805e19e85a601880a61f786f210287ea3ed801e4058c7231a961603f99e5018c07a000805e19e85a60428742018808a02f80869678e3e1bc808f057901501ec002017867a169807a023874d041c6d2734408f00086e6076819e05a407b0428002017867a169810602f882a01e85a613086e602341070428002017867a1699c326ef81060479aee9ad808a5a6411f70e840e0d791a653e969e436811d041c6821b98105047c1ba106410b017867a00080a71308e2e37c9c4a04a8b9e01dd30a102405f01d856a01d80021919e02047855216d85b27bf9eba70d83e23fc805e45f918243d92a604981b64859ce602989c22778b7a2a69ee5029c0a604283be12a9da906ddefe7bc89e239641277bf86b67c1409b0b884e101ec8fe966a1be635407701d800201e941a02682d21d287de19181266f5409b000807a5068076076809a10287ea1bc801e3cd8fb66799b4a062c0f6585409b70c9c1a0269bd504de5fe1bc407b01d800204d85a616c807a0a986e65d5808a06d9da676b9d5a7648e1206241b703186e612a86f202be1be786854d022dbfe02b9c3901ec07604d874a01d800204d85b2169855224e81da06d97560d781ee102822a2978a9a022807908acb720de93e69ec84b507bc1ee73a82767bd41ef0228b3a73786c279541b701d873e04d419f129821e102413700084c204da4220b280be1d386e604a850e635a1be786854904dc7de04782a60b487425d586460d781270bd9da5047c93a000874e102890606da9e1041dbfe70c840e70e9c263a488bd02bc6be709408b3a380ae1b09ce20229ca902bddc6796808b164808901dc00216d9c4a130807602f941a023c12a143840901dc08e01d800216d893d01dc6460009c4a02b807672a858a73440af191800216d86ea1d382d2756858a764407701d82d2018838275d407700085b601d408f00085b602386ea1d382d26f5408f00085b6712835e018807724386f1018c7420e540031bc8fd60189e3a0009e16003801e01d855202b867619f9c720239e36041a532963873a78c9cb609f9bf2303825d041cdbe067408f00086f20038106023807502bc6f20189e3a000800e00780761548126)))) (q (q (q (ReplayFast.packedGroup 6 0x14c0020228016002804a9c18fbe10287627ec810e972404b005800e00280c616b900a1028fb64058c56950804a26c854d012c4e61cb401700586f100bc29e16a8669005c00e00286fe015400b002800e00b804a16c801623f8052635404b003800a00b804a9678e3a02fa5929668016000a6b6014a5ba96085fe016871e18e80a5014e59e38f80be96480ae240404b1bc8002003801600b800a00d85ba02f80ae10297563eda36e3cd805a4218ea605b861d00dc5aa16e8ea238e83ce3c887621bc83ce86f922e1c6816e1878669002c016003800201280360029186014400b00d800a012802e00398b263581260164037017800a012802e005800e000865618b864a08f8f665a687d20d7811e1628105002c04a0058002002a62a00d80530888656014403798a8222021a925002c02e012800e38e854600d9b320008ea2130800a3c8808a8a2404b1bc804a015e966102404b1bc802e0008ea20038e3a0128f2216d80163ed9b4a195807a21b404b00b8002012863e015805a62c802e000804a18f8056016801601d806253e407700b8002012863e04d8057000804a0058ea201782220158a9e198a9ea178404b012801621b40530128052a49402f003802e1ba8731014c64a15d402f1bc800e005802e0148076102a96602f86f6968a1be887882a19a408701286620284077014802e000808601d8049021c02e014801604294f101dc66202880160008f6653c80630348055014c00e000852a130805204a80b610240530228051017c016000840a21b8056034804900bc00200b800e38b860237984c2017812a01d402f01886f204a800e16e85b60008de638b80161308e764c287d200b8049018c00e000805f37980533a8814100bc0562a78b79005c002017865600080960178662003805218f801600b805a5f498b29ad8062035402f0148002025805e198800e1308ea238e8f26967854600b803607580860288196a4940170178002014863e0039bda005805a5d5406338b8de6964a56a3a080ce3ef8c6a0184053000805e102870e1bc800e0008ea2022805104eda3a0079725047de0672a86c2771405f1cc800e38e8002025805e1ba800a151811e2d28835047c002003864a5068ea21f7a9ea15d405f003809601780023a8866a37f811e04e8143014840904ece3a3c9a59ea18411f01781ce19a405f38e86f601740971d2809501adc8677d9ee279f806a9224097025873102dc08a4c24097102800e0008e3a3a886f2022a53a07980523c98b4a29282ee2c185ba836405338e84c205740171308ea238ea97a4048db5003c40a1cc800200388b21bc87de02d886e01480161d386561928f1a3c59c0e1bb809610f903610b874617b405302d88b2003840a00087323a88de63888052057874d014c7320008ea23888de602d800e1f788b2102811e19880520578631047c732000800e8228ea23888de602d886e1bc88b2102811e04e819d047c15a287804902dc142005800e1f7800219282d9005c40a1bc8fb600387de00087323a88016047863a023803602d81a25d58f16228414300387de00087323a88e22a7aa08a050864a1d0800a2099f59050c732000800e8228ea2a7a8b5e22c80863888de610286f20678e223798ea23c6813a232843e0bb88a219a407306d93a5003c00201c86560008072071800210286f201c8142034886e22c87323a88de63888e7618f815e5d581ea003a135057cf1a2a1414301c80021cc8ea207981761bc40873a881e6a7a407310286f23ed85520008732021814218b86ee5d5815e1d2886e19280721729b4a12a817d057c6ee3a882c22bc8f262dd8e223cd414302180021cf975618b858d021c40a1bc8fb6050816a072815e021886d057c1ca05086f23f5855207085d60ab815d070c16a07280021cc840a050813a5d586f23a88dfe18e81ea13981c21cb8f25070c6f23ed88b223b822e07088ae24e87ea34e9356007841663ba1e268d41cb0008732102814204e86f222c8ea23798e22067c22a3c9413b3c6813905ac14210286f222c80021cc8ea22bc843e04e8f263658e224d4872d04ecf161be813a19a4143072815a21b81ca05686f23f5855200081ee5d581a218e8142094816a1eb825e76f9c7237283b601a917e89b9fde0078d61050c00207b81ca0bc82ee050819e10286f23ed88b21cc8ea2388a9ea8d88f2612888022928b061b58bfa004900e3db87ea00787e507bc6f2000808a072840a06788b204541cb07b800210286f217b8fb61cc8ea23ba81ca099826a2dd8f2631a88a909ac8b223b426740d9c01072c1ee099840a1bc87323c681c9099c00210286f222c87323798e762dd822b23b8dae7f941ef07b86f23f588b2154800208a82de0998eea2d2843e09a9756068863a057426b0458409099c22a0b781ee1bc8fd615480021cc8ea23bb8dfe057425f1a687ad094de8678d869a738422b17781ef22c80021cc8ea23798e22a7a8b4a2a1417f769817e75a41eb21d9e81) (ReplayFast.packedGroup 6 0x48d915e458910e44f839647d926603088b62a8a29e1798ef23bd8c82291844e11485fa01982fe46790c2038838e435829614187161c1419f342800aa5081da0028c6685681a20079a0a0678202068841600780920028c66856843e3428d4a2c59f4a68c9a3a51499e626981b60e5819a004839224a9f1a11b9f26a15916230a8ef2443913e4999a1a8a781be5de8c8211384520c681aa80ea5c23da8a9610e8db6774981214c80fa54ea78d06dc2ea8b88b09067c19e068d6de0028d0aa5081da0028c6685696fe06882020be80920028c66856843e3428d4a2c59f4a06493aa5bb8fb66fa9c02443903640ea33a0f6a3625a141a3342800a83e9671066cfbe0e883c20e78849024c04a068819a0078fd6342800a3198d4a2c5a15aa509f4a34981da6799a0a68d8c420808d0202880120e88fce1d89bea70088e6664913e49b9336331901e026a45e8b3905a06a88463b280920eb89562e89425068c04a067c01e0028d0a83e9789066cfd60c740a32698c4234883923e8a3ee4d3404b05096dd002c0a213c8c62012800a55c801e586400b012800a0079615002c00a559419734689cd012c0a213c8c6206480a28c981962d8a24a04b84f2318849634281425b7804a5e2419706580a29a384f1065c12e02884f2318a3261258b6289294263d3819689490a61d94197429908a5e5417f5ca801e68f41775c0801e684412f04b9a35056d7920079679037e40e41aa855028cd0a0378c62354849e05d815a5859c1623991960289542535958e04040a370588e63428c623528d467d2819603d96de68d99920048d020e180a205f41972398c625b39982108a18a4658f464cb99dd056c01e55b815a00794dd056c0de05d8d0a3188d4a354849e3518b168569f4a70588e600796fe5bb86720048c462188386056a0ea3de9136710a975063e1e6410417706381762398d0a0378c62354849e3528b168569f4a0be801e68e99e66829a3663b8d1e31189a60658236004419700798ee68299e63188d263ef83b284981f20659a1a2e184dd065c9a68c4a77a49b8c9e8ed417705d818f063801e20b9621063c19a55d417734280de3188d5212782fa05a81da3408c628569f4a05d817f0078d0a3188d4a2c5a15a7d29a1a6799a0a1128f7ea708c4603d831a463900a0048f9e39283868b18c9691341770ca8c322e0801e68e99e66828d1e03d89a605b80120e18faa8b0416f0078fbe7f2900e057999105ac01e68d415f3d1a5f1046c4160df8119056c43e4ea96fe00481160e187224458395041c8620e188ea81040df342831e05180de2d18a4a856a24a2ff94268b9810625596de04dd61606b9282454a3321089991037c1467d28136056849e7e3942658596de0ca80de54b99ea683931e5e340df05780de9d29531057c32a0579a1267b931e5e4415b05196160519a32076831e051813623996de68d814a10f815a05794260f19452682801204594c208198a9057db56664415b7d299e504dc31e3428136127a6dd04dc31e40f87620518d0a7d28d268b984323619f4e2ff8c0a3e78fca33681f2352865e28f8b1609396de04d94265858b8230c815a67a9a0e6518d1a269a29e0e18bf1056c15a844928207690de04a415b54c9a1267b94c2652414b9ad946e77286d5051c192050d0a604b41370eb9f1104bc01e5c8412b679a262004403733c803502ecc4e7de80ba05540c340b88b902ec0ba0309fa5049c1ba661411f30c832a0f5411b30ca3320caa1b9043c39a124a115042cd0632641072ab86662ac4103545801e53440df539801e53240d733e84262c740a70299615034e39658540cf99f8839012c4163489426894804a4098511031c85a7c740b70ef92e221a994502bc416902845d012cb8233d832a012844e199913e451929249d8a3e90181ad029da3222198ed028cc320caa1ba87c409b3f58225025d79224a994901ed91e01e408f5c384fd022d61e01f9791021e60217885ce2828e2e54f407f0df841633d832a826a0e501ec91a5d440770caa4da839406b0ca9f72839404b012a131018c8e2664405f3e8a211016c7d621040572bb832d014c11a1e2400f124800d012d1464549276037403733e9a6d00bc42266640174b88bf5003cc668d5400b4299575000c73200086f20038016022800a1028fb61b984c23a88e3a3c9826623b4017003800a00b8036005a00635f8d9a0149b9a1bc840a012818e19a40538018e3e031a59202386f1012c29e18984c29f1807e6ea804a0e8809a86f404b0a78626786a7d900dc00e002802e6e680369ad840900dc00a003802e6e680c66e3810a20f402f1bc8016003800a031800201285ba16a80ae00b840a00d8fb63cda36e4218102183866900bc002003804a02285ba40285aa154800a130826200b82b60a7814a04b82ae3aba7f251699e682f9da64058c568e19a1a01a896625889d20519e81012c016003800a03180020228052012a70610287627ec866a92ba6ee9ad868a40d8269)) (q (ReplayFast.packedGroup 6 0x8258129052c00a0158d064be9f8e125a24a2c5804a00781da6649a0a06ea2fa91787f2452a5c2494a47104dcd06007999a5879532652842286c9146452a0c2494a26208299ee0c6a736970a47205d410b002831201240e7012801e042978a039a94601584ee98b804a0079a3658580d20049a0a6798f4e0ca8fa20e18195042c04a007978a03b814a012801e2388182015800a042868a32da7360d98135052c8e20608056052810b0128fd6007810a5854183012801e002960a0408f4e67e416747088e5054c41600799fa8439609042cb96012801e00281021448f4e108994a0429531051c3be2e581a101ad7aa0078069042c38621c8f4903ecfa20e4a3c1012c05603e804a3fb971d03ed6de03e8056a308145041c88e21788665a240fb041810a01580fa12687be3188fb60f6919605481660609c024208cb640e8e2290c8d49060cd225c88cfa55781825b495665af96ae5b58a4240984262459cca8734183557956e5b197065bf9026073416701591960f6810604287969898f6e5c881664e8939e7f941679898f46060956e5b197065bb81666fd8ced060c796561a25a32da36e5b193aa4eb97060e59026109a3be56496fd054c05670587bd03ec152041845a042805612787be3ed83da465a1963d18f6e700903a39293aa4eb97065bb94de8d8997203e9685054cc5e041845a04280560028d2612787be3ed83da465a99a39aa1963db87ee1fc8fde063819a06087221d3a592071a7367d889aa2d38cae99c815299241c711682560839cc272c9ca61569685060ce6a3988a3210f81824e79385066dc16015418f01583da4ed93ba7f941835b196fe9d494dd041c7be041816fa308055041c1061259671041d6de1ef88e259c80560f6800a05b81da3ed931a124801255b8c623528fb65b181822db96ee305872204141834eb93aa3eda646700416f3188b42015405f0818b2221ca2a244a913647583e6446805e58d869e0a5416b4298191056c37e311841633f8d1e29089a69bd8ca6419916a90541331058131049c4160d3411340984224a4410b00296f5025ccee7dda1b101ecb6635d40570be801e68e800a0be851a007831e01e805667c98ee042809606ca94235da3463418b6604940970078c6220b83260259a1a8928b162d5816a408978a68284167a7844e41a8641025c1e63d18f5a8378095042c01e67c851a0cf81ba04281122e1a24a056978a105822a86c819a44f98aa691905d056cd2608d8fbe86f83a227f41130cf81ba0e98235042c01e63b882e1279f8e68681d63d69a35038c01e05681c667b406b0e29541015c2fa01e88e6007831e00299f263b805698ba94612592ca50a830a3caa2727e39a1a07b882e68da8ca50581823d682c20ad98120d999e668281127a5859e71140570be807a239831e0cf91c2002801e67c81ba2398d2620b806a0389a1a8928b6e015801263b99e62158b7d015cfbe84983b201540e3070822501ac82e002801e67c81ba270810a01a9a1a8928b162d3801263b80e2682406b070806a1118f464519276410410b20b800a00799f23498fbe0ec810a6868b86892881e7e9410b06e8c620708446451927606340e30c98856111a2fa44e91464528f4603c91ca49487ce459895d01ec00a0be851a007831e038807a04280ee05b849a8d1a43667c81275e29a1a1058d1e0079a3640880123ea83922e099e60499a0905bc2fa038807a03b800a146831205b8237088822b105845244f9a467c68011088c01e5e2412730aa6f901ec82e0c782fa049801e01e82226868f7e08a4223007a25a3419a1901ec2fa0388222238801e01e99625e24097007815a0259961088c0e20be800a049a62ea5184967e3882e07bc01e6868c322e08d1e00780120d999e66828faa0e1a08e06b412720b800a0be801e0c7822207b8126686822b318800a34183d1049c00a0c782fa08881ee0ca812605b822700784d267942230078f463df810268641ef0be801e0c781ee686a24a9808a0a40241ef03882fa0c7812605b806b007806a4028e76a1741eb606886a652416f06e833d01acce601a41270be801e00299f1040d0424a091520ca801e4cb844610888e20498101038c31e038882e0c782fa05b8fbe318900e3d1a9c20079a1a079c01e8949789075d042894832a4a084f693c416f0c78c620be882ea70801e05b9a1906ce94232b849a90d8c62349a1be13883a2a6f81b1073c166109911d072c3929bd41c710587c9070cb96007832a0fe41a30da8f8e27240879b88085067ca4231e40c331283262218bc9024d1f603040671058fd9002cd0a002a9420768066068801e024800a319a15a10f8d0a3528b1683e9f4a68c978a51499e6682819e3ed9bea40d903a00992320f68c9a392a3626868792604419f0079c0e68c40670028d0aa5081da06781a2342800a3198d4a2c5a15a83e9f4a01940e31388fbe0e887da21040670079a3a5e2944e51599e6682999217a8416269820240ba382a1581b6) (ReplayFast.packedGroup 6 0x284be1328182071801e283936101dc1c600781c206081a2124938e01d93964ed818e7158fb68b99399071c1c212f84ca51193f20028f9a36c8d8e3fb8f89070d452071801e07041a37e3800a12f804600884ca0db81a21f141c7517801e4ef41c342493b5068cdb23638f95067d8ee00796a1066d45a00793ad065cd0a5a440773f38075063c01e4ed90a64ec4187514801e4ea41834fc801e4e4417f2ca99e505dce5e450828ea0681ad05cc3860f741270c9812505bcfa24f041670dfa1767d18461057e1e20faa185028c23210f8219010c202028403b83ca2e500ac082133401b010802a006803a9fa8611054c02e42e414b31692c617c9d3104dc01ea788136705811104dc136051c01e664413734d88a604a413339399e5040c4ca36384be36c8f86040412b03e8001046c01e63ba4260044113007a865043cd0204440b722280b5042c5aa20a410700ba071040c02e1ff40ff00b87f903ec02e23940f300ba679039cb2249540cf0028321031c02e984409700b9fb5023cd06203408b774a3a101fc01e04140770e8a65101ac01e59c405b0ae961500bc02e015c00a102402f00b801e00287e900bc00a689800a22c945aa788fb600b9b4aa788fb600b93da865402f002808a238998e002808a00b805668a961201a978601698a624796da0029962a709a15016c00a022806a5e18426584837e016980e5129a2e0159a2a00b96da1288d0201d9a1601f811a03c80fe16585a254999e21d080967614077002944a01d980e315810202599e231180fe913831a2f0a0a632d808d01de6da3de87da0338075025e6da39aa64601d408b00b808a1d8800a234408b585802e016800a01aa9e2a70808a31a87ea4d5815e862408f37b90ca8c0408b00287ea1f793565e299e603f811901dc09607e406b00b805a1b5a6b66e6946d00bc00a689961603e8fb6016807607a994a5b983864659a2201aa2e600b407700287ea016800a1f7994221a838603e8fb68b9999201d80e5016c08e3f3805600280c603e81020229a1668b8cf2042800a5e196120409a1620285521e796da128832a894807e04684161138f4622691467efa03647a927630099e248781ae919805a84b9d05022c08e03180fa040800a04288b24d5876240288d23de8089042c0fa031808e817a30d040cf7e3159fbd03ec0560028659031c00a689800aa788e6e031408b0388ad2585800a1fa808a44f9a469a79789038c116a2a843d031c8b21d59fe5025cf6e3d0408f002808e0159a2a0258fb64028f464659a168b9800a663961297c96d9025c08e002805668a944a51188f5023c08ea788fb68b99991023e9e25859196002808e3d187ea108932e4d5408f30f9196002837665093561fa8386338832a0228422913914645092764ae81ae90089d6679408b108a859021c0f60c140573f5805501ae0e6825a859012c04a87c40630e18fa2619405700286f1012e096082400b0128056018800a239808a3fb80b21d8801e01aa9428d1807a341970e509978a68c99f2679801203e9a0901ac0b21d8801e0318086509a24a2d9806a105808e63c817e651961a4f199e9023c01e68d98ee9a5961501ac01e01a978d022c0560188fee01280622398056002808a05981860c4808a088808e89284161d881da038801286c8b6e44fa4e6691a16a0e5408f00798f650980e2025408b1d8801e03180865099f8e34192fa12740870078b96070808d01ac01e63b978a58581464be8d065094063018804a015808601a849aa50807a32d81860f6a36e989879643287f28dc406b0218c66018804a00780560028d26022845a10581863ed919698987963db83120388102550806a510943e86ca3be44f81728db930a6918cce9a4a191040e6263d18097105801e0768096679408b021804a0078056022a6261fc8c8a5e2408b018804a00780565e3849241e4087012801e015808602280e74659a19022c04a0188185021c04a022808600280620078056039961690fa251039c41600799f65868132046a33267a80da4518c5e8968b6649d8cb606b9c02255aa05022c086018804a0079a325e2849605b4087018804a007805600281925859196686a43e04040630128fd601894267e3a24a341800a14d801e022849a89682e60b780863f58e8658599e66048e4e04a408b0128fd601894267e38d06313a24a039845a015800a127835a7458bbe28a8f72042801e51480e22dba3be945406302280e6012801e042810e8d1807a04b99e6682819e018410f04280e6012800a04b8f4e043841600781da0d9a1b27dda229043c08a01280e601580e3319841600781da656a1b2682913e9cd92427d889aa6918cae3c681f2979839650c8926004408b01280e600780560028152043845a007961e022832a21c80e2652817a3f39319043cf4e8949615039cfd6012801e0399426043978904ac896708410f01583ae8c3800a34192fa7e38496043804a007810a04d81da585999205281ba9cda45e))) (q (q (ReplayFast.packedGroup 6 0x5c803a13a8fce3f2a911071d6de016880667c40b307180b2877925e05e8d8608b8485071c136070d9be03c8102672413704d81c242a96bd070c13634d9c161ed41bf42981b70288191037c0de679417f3b2847d013cc4e3419f8e127803e1fd8c4e341a24a7e3804e0b9817d00bc02e35440730dfa0e900edf4e00e8179002c00a01c41b3002a48500ac00a00a401b002801906bc00a163406f002806d069c00a133418f002830105fc00a47e417b0029fc105dc00a4ba4173002a7e9056c00a93241530029cf9052c00a6bc413b0029ba104cc00a235412b0029ec1048c00a6be411f0029cd5046c00a6f14077002861601da3d5018cb5a07c800e03c81920509a0a67982025e2a8ca351805a018801103fda0a00796fd01dcdea01d40fb016887a067404f35282d6354403731980363419221000c002002c00a01386f1031c93a04d96dd00eceba00e40a370580f204a407f03c800d00dc35600d407303f80f900bc02e9fa903e054903234ba802069a786181a486235877e3329f4e4f784fa01c8742028a7c21c081c60b5852601f80f23ed84a231c851d01fe2e62ff8d4a1bc40738b9802e40f81a6129849e7d3802e40f8c1230680f2921877e9fa93de13e8606a0080c60468e86048801e01f807204741233a181120478132064411f00b9eb5046cc6600b88d60549f4a0489f820d4835a88c867a98a8df9044e77268c40eb05f9a09031c02e9fa903e0068152139a7ca03a81d20529f0a0314107319a1e9040d0a666440fb06785f69c640f306181c1037c01e5bb40bb34180b9010cb2a01040cb03c802101dc4ca3ce807502dd89a03d95b9005cbf601f801602d9619027c10200840930cd8609022c76e07b40575d487625d8404f03e9c1601540370d2804d003c00e5b78112019400f04e800e4278035003c13a427800e24e406724e8036003c13a00381065b7812e0c78c6202499f202280661da408b04196de67ca3ae682841611681863498f46022809e341a24a3dd8f6a9cd806686c801244f83a23ef9a4690e832e4178ae201d8aea2bb98aa1cf8522091409f11681065b7841667c8f46022a3ae6828c6207e809e44f914669192767c68cee00499e60e88fbe077a735027d9f2105a1b1024c31e318812e003813a04196de105845a098800a3429f4a8569fce35499e66828b1612789a608080de06d923244f926e4cd98aa0278f4602481fa2e08c2a80984ae0c680128b7a1e9024cf463409022105845a06f830e114905a06a8eca03285e618185ea664809248d40cb19d867a1cfa6ad027c2621168c62354849e3408416138801211b8c2a07ea17280e408b098805a1278dc27e381f9003c13a041978a0c796de002808a585a0faa32849234299f206e800e9439c69022cc625b7808a2e0813a3478c320ca809e6799f4a67c811a39d922e0048faa0e180ca8309276439811e8bf81ad032c1ba032411b5b781ba0ca8cf624f80ca30ca0c249d81720cc8ba9027c32a3188cf6270809e682a15a67c836606e87762cd825a327924e2a0409f03d832a30c8b822ca89a602780123ef900e3d1904249e923e821a1a1027cd1e3ea8386814a0d5022c13a07e831e0278d0683e805a8928b5a67996de061812e3408b163138d26022a60282a89560c6825a40391463ec8fba87c898e0759991022cd0683e805a8928b5a67980f62d19a0a061812e7e396de0028d263df8f6a0678326046a1f24c5999210481d6022893e8868882706411b5b7819e0c98c4644f91460f9a0c20ba837204698aa904893d027c1fa341a0fa016a24a2c596de098800a67c81ba02799e603d815a3df84821239bbd056e60280e89560c6825a032409f07ea24a2d39a0a27096de67c81ba04b8d02341a0fa016809e3d18f7e0678326111914645291ca83092520dca75a24f916648b864e1f3409f892a60280e809e72f403724e8036076813a041815a5e2890a07e415b041978a0c7a9466798c2a98b9a0a26984968c999f229096de33d8d1e2e08c62354812e32e90220af90620c2942a3238402664801201684220e1a6f5041d09204b403704e8d2211681da061815a07e831e31884f204b902242480365b799f2105817a0168c3205da1e2456819e9059f1a17a892e004810647fa24262a861a851853a063417b31884f267c8b82348a34601e81b268299e60048a422698c2a3ea81c9056c31e341a942016837e8928b567e382e60b5845a05e8b860028d2631884f204b902242496de67c99e6682851a0568c462f78c9262a91fa46f87f67fca502067a5ee13aa18ea368eaaa1b999107ed7060079a1907bc4e603f419b066821507ac19a946403b0668039052c19a05241e7066a515075c19a28e40530668051074c19a3b941170668115048c19a04841cf0668a25071c19a07441c3066a3e9068c19a8ef418f066a079060c19a83c40770668db5013c19a0134073996971d008c02234d88b1008c02201c40473f384c213283b22134023008804601d8362) (ReplayFast.packedGroup 6 0x32f8d4a4bf8a028d9a02e04a401b023800e1d8999268d80f268c806a0069a0a4a5805200799f20299fcd007d026035401b00380f20239a32a2a8822002d6de001c002003802a03c81920068422001801e5e2804e016891e8f88166030915a24f819e45091f604ba1f2a6084e60c68752002402b04b801a007800600b978a013a3e2456933a45080f21088d024098022a46a1b241681aa05f8075008c19202c8085006c03e04b80061a0801e013803a006849e00897625d095820c9800e05480260da85420ea802a0698d06313824a92f806d008c04e34081fe0678126016401b007999201083a200e802200b804e04b804607f819e003803203c8fce00994260069fa64bf89ba1e18035011c006010880a007804500ec006010880a007803a011c056003403b010803a051a142003403b00b801e6648006127804e07f8416010801e1db819601d81ba00e808a0c6a11e44f9a46417a29202b8fce588403b013868224f874e1c79c9e02a9c6500bc02e03f40331059c5a8618bd68a3400700b80fe01080320008b86313800e00e800500cc00201f804200080323428b460038046001804a3179f5aa0b803a3c48b8e9f1819900cc0420008032003804b0ec8fce011800631789aa99ba74200e8cbe37b8b8e068a30100cc04a00c8042019a27e000805e98b83b21a080ca0188fce00186d631789aa122810a32f823a02581cea4e406301380620379f6249081eaa5e87aa04f90b5018c01e0184067010800200c804a0178082757a30e003405f0ec8c6612481e26f0a11a11e835207aa8b2027404b000807a3348cba0c58d4d00cc04244c800d00bc0020198d262b180421a0802e0018c5e0ec8fce9ad868a32d8cc6335a61d00bc12e00b806a8eb804d00bc00e01d802e013807600f80f2064806a012805a127929600c404b01a868200f8ac6095804e0818042007804a3bca762664891e047404b01083a2013806a081818601d812e03c81923f38ac60079f4a03780ea3108aa2903926a48c916a854a3e624f9992985903e0068fc6802819e00d9c5a50940430008012013800e01780f2064804a03780060108069012c05e01280927d28075024d95a013404b012801e03b9789017c04a007805e0379a0a0008b4ea678002003804a01780de31b801e6828b4e03c8192004803e1a0806a105816e24f814e714a74239c9f62856a24a205405f003804a0008c66270801e001804e0049a0a01a81fe105892611a915a450a15a86c8075012c00e016800203c8192007804e00f8012024838604b8d0283b9a1a3418c4e8929f8e12780067d2a73601d92fa03f81ba0408206244804a917805e0c6913e45280da97083e64948a0a03940b3341801e0268f5263b40a72d680dd028c0fa0294093004805a218887268c406734d8065023c14201f8191021cf4e509407b001800d014cc5e037404f076803f003803e01a800604ba94624e90aa031403f023804e04b800e06d805a021803e01d81860008d768d1807a1078b1603f80de07e89a649c8052393408f04b800e06f808e067804e016812e00396de105815e07e81b610790a224e408f00380267008fce3f08012084892606386060e5404f013812e021c16a028800d013c00e00080f2013819202381f9013c12e5b783be116800e03c81929a5819e341a25a013403f003800283280f2342805a064808601a803e023c12e3d390a689496dd01ac06a5e2403f00f81f9021ce8a00140770c496f5018c19250980625b999fa090961d018d42642296ea588824267f403b3f383b2883403387e80dd00bdf4a001401740f860604c843605681b28b980022ff802e98d400700596de0059a3600e800203c803250980061088016585a10e06d403b03b800100cc002341a0fa00080160379f8e12581da0628002313803a856a24a0059f8e12581da2c58d0600180f201d961600c812205294520188b86340842234b81f211d84720a5910e444810e4508a3e1139316336831a643903a28a8182045a61e079406304680027e38496076814a313a15a018a24900cc0027e384963418c4e03c80ba7de8fc28bc815600c80be02183c686d808d021c182045821e3ae81ae2e2407700e8002001842200580de7e38496313a15a8928d4607680f25858c4601da24a35180f2004818691684ba0454077119839600494ee682403b00580027e38496076a24a2c58d060018d02409842203c80de2dba8ea5858c4603d99f286c80ce523913e45191522f98be22fa8466043923a83093460218a6227a401705081b5001c12e04d81c202c800206fa2e607691c203c817a10c8c1a3028fce8af81f200180165b7903e037860661a80b656ea2625309136628911a2bda4c6627401718198ad001c0f20648fce1a081da47080f2001893e0248016058871e1d39c05001c682306a2be2ff81da47080f205e80de7d3807600e8716001a24a7f381c650940773f28fce3e791c203c817a392807654f96165b780d2980a10a509403b)) (ReplayFast.packedGroup 4 0x800e03c8192050800a031800e03c9a3200599925b7945200198aa68d801a0169b566868c4a108a24a045801e35183c6004a45a067401f00280c600380f268c801666496de514800662a9a36013801a0169b56686a24a2c58116a3a9a0a346842267c81ba290a1b28be913e3e0810e0288139006c00a03b80c5005c00e0058021002c002023804e00298aa003806a006801268d96de00799f206e93f60059991007c04e007802300298a9007cd0a68d800e03c9a32006801201a802200a9992084a10206780320168c665b7801e009809a24f915e4aa8ffa00b4033342a1ce457a0c201c805200bc0a6352402b005800d009c06a105801a0048392003a3ca11781f668240235149a3600380f268c801a004806a9db81125b7801e0749991007e33e245915a139873e45091f605d401b00380f201a808e68c9a36514801a3f98ff61d89992109804e5b7800662aa8aa038a25e6828d7e32d8cc6009a3ae67c83c607e9b566f996160c68c6697981062808d49006c08e5149a360038fce03c8762013801a5858c660e896de001802262a80e2a2aa25e35f8cb6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  intro h16 h30 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31565 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 59 1 [57,51,43] (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z614 u92 92),(zp true [26,28] [16] 1 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1357 u92 92),(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z162,(zb 5 2 (by decide)),Z162,Z162⟩,⟨Z933,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z933,Z933⟩,⟨Z1579,(zp true [25,41,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.2.1.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z309,(m.conC 5 (by decide)),Z309,Z309⟩,⟨Z1068,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1068,Z1068⟩,⟨Z1870,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1870,Z1870⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(m.conC 3 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1195 u95 95),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2043,(zp false [3,39] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2810 u56 56),(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,bk109.2.2.1.2.2.1,bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z676,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z676,Z676⟩,⟨(R (R Z1409 u92 92) u95 95),(zp true [19,41,59] [] 0 0 (by decide)),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z184,(zb 13 1 (by decide)),Z184,Z184⟩,⟨Z984,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z984,Z984⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2476,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z2476,Z2476⟩⟩,⟨⟨Z344,(zb 35 5 (by decide)),Z344,Z344⟩,⟨(R u86 Z1132 86),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z485,(zb 61 2 (by decide)),Z485,Z485⟩,⟨(R u86 Z1230 86),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2076,(R (zp false [17,29] [40] 0 0 (by decide)) u30 30),Z2076,Z2076⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z774 u95 95),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1427,(zp true [22,28,37] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 17 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1001,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1001,Z1001⟩,⟨Z1773,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1773,Z1773⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z366,(zb 41 5 (by decide)),Z366,Z366⟩,⟨Z1148,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1965,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1965,Z1965⟩,⟨(R Z2677 u120 120),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1292,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1292,Z1292⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 0 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1498,(zp true [22,47,59] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R Z268 u22 22),(zb 24 2 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1028,(zp true [11,22,59] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1837,(zp true [28,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z389,(zb 47 3 (by decide)),Z389,Z389⟩,⟨Z1164,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z1995,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1995,Z1995⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z568,(zp true [14,28] [16] 1 0 (by decide)),Z568,Z568⟩,⟨Z1323,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1323,Z1323⟩,⟨Z2205,(zp false [3,5,39] [] 0 0 (by decide)),Z2205,Z2205⟩,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z618,(zp true [26,47] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1362,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z167,(zb 7 1 (by decide)),Z167,Z167⟩,⟨Z958,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z958,Z958⟩,⟨Z1583,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z321,(zb 31 4 (by decide)),Z321,Z321⟩,⟨(R u86 Z1076 86),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1877,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1877,Z1877⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 57 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1200 u95 95),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2048,(zp false [6,20] [40] 1 0 (by decide)),Z2048,Z2048⟩,(zu 54 1 [50,62,38] (by decide))⟩⟩,⟨⟨⟨Z35,(zu 61 0 [60,57,53] (by decide)),Z35,Z35⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1414,(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1414,Z1414⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z188,(zb 13 5 (by decide)),Z188,Z188⟩,⟨Z989,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2484 u128 128),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z349,(zb 37 3 (by decide)),Z349,Z349⟩,⟨(R u86 Z1136 86),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨bk109.1.1.2.1.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2650 u56 56),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z499,(zb 62 3 (by decide)),Z499,Z499⟩,⟨Z1254,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2082,(zp false [18,23] [46] 0 1 (by decide)),Z2082,Z2082⟩,(zu 57 0 [59,61,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z810,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z810,Z810⟩,⟨Z1432,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1432,Z1432⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 18 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1005,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1779,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1779,Z1779⟩,⟨bk113.1.1.2.1.2.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 42 4 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1152,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1976,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1976,Z1976⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1304,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z904 u22 22),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1515 u95 95),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u86 Z276 86),(zb 25 5 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1037 u92 92),(zp true [11,25,35] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1849,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z393,(zb 48 4 (by decide)),Z393,Z393⟩,⟨Z1169,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1169,Z1169⟩,⟨Z2012,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2012,Z2012⟩,⟨Z2751,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u95 95),Z2751,Z2751⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1338,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1338,Z1338⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,bk45.2.2.2.2.1.1,bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨bk45.1.1.1.1.2.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1371,(zp true [19,35,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2242,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩⟩,⟨⟨Z176,(zb 9 0 (by decide)),Z176,Z176⟩,⟨Z967,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z967,Z967⟩,⟨Z1588,(zp true [26,28,37] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z332,(zb 33 2 (by decide)),Z332,Z332⟩,⟨(R u86 Z1122 86),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1883,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1883,Z1883⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z470,(zb 59 2 (by decide)),Z470,Z470⟩,⟨Z1209,(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),Z1209,Z1209⟩,⟨Z2053,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),Z2053,Z2053⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u64 (zu 62 0 [63,58,54] (by decide)) 64),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z747 u16 16),(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1419,(zp true [22,25,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z192,(zb 14 3 (by decide)),Z192,Z192⟩,⟨Z993,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1745,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1745,Z1745⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z353,(zb 38 2 (by decide)),Z353,Z353⟩,⟨(R u86 Z1140 86),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1949,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1949,Z1949⟩,⟨Z2662,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Z2662,Z2662⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1276,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1276,Z1276⟩,⟨Z2090,(zp false [20,23] [40] 1 0 (by decide)),Z2090,Z2090⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1439,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1439,Z1439⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1009,(zp true [11,19,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1784,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1784,Z1784⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z381,(zb 44 2 (by decide)),Z381,Z381⟩,⟨Z1156,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1156,Z1156⟩,⟨Z1986,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1986,Z1986⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1309,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1309,Z1309⟩,⟨Z2176,(R (R (zp false [27,29] [40] 0 0 (by decide)) u30 30) u92 92),Z2176,Z2176⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨Z148,(zb 2 2 (by decide)),Z148,Z148⟩,⟨(R Z908 u22 22),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u86 Z1550 86),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z286,(zb 26 4 (by decide)),Z286,Z286⟩,⟨(R Z1041 u92 92),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1856,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1856,Z1856⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z398,(zb 51 5 (by decide)),Z398,Z398⟩,⟨Z1178,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1178,Z1178⟩,⟨Z2021,(zp false [3,17] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2760 u22 22) u56 56),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1342,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,bk45.2.2.1.2.2.2,bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨bk109.1.1.1.1.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1385,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z180,(zb 11 2 (by decide)),Z180,Z180⟩,⟨Z971,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z971,Z971⟩,⟨Z1630,(zp true [26,28,59] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z336,(zb 35 0 (by decide)),Z336,Z336⟩,⟨(R u86 Z1126 86),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1887,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1887,Z1887⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z477,(m.conC 1 (by decide)),Z477,Z477⟩,⟨(R (R Z1224 u22 22) u56 56),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2060,(zp false [17,18] [46] 0 1 (by decide)),Z2060,Z2060⟩,bk49.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zu 62 1 [60,58,54] (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z752,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),Z752,Z752⟩,⟨Z1423,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 17 1 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z997,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1756,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z359,(zb 41 1 (by decide)),Z359,Z359⟩,⟨(R u86 Z1144 86),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1959,(zp true [37,41,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2670,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2670,Z2670⟩⟩,⟨⟨(R Z511 u78 78),(zp true [11,28] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1283,(zp true [14,28,59] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R Z2099 u120 120),(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(zu 57 1 [56,41,25] (by decide))⟩⟩,⟨⟨⟨Z113,(zb 0 0 (by decide)),Z113,Z113⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1488 u30 30),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk109.1.2.2.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z256,(zb 23 1 (by decide)),Z256,Z256⟩,⟨Z1021,(zp true [11,22,26] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z385,(m.conC 4 (by decide)),Z385,Z385⟩,⟨Z1160,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1160,Z1160⟩,⟨Z1991,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1991,Z1991⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1316,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1316,Z1316⟩,⟨Z2201,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),Z2201,Z2201⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨Z158,(zb 3 2 (by decide)),Z158,Z158⟩,⟨Z924,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z924,Z924⟩,⟨Z1575,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 28 0 (by decide)),Z300,Z300⟩,⟨(R Z1063 u22 22),(zp true [11,28,41] [] 0 0 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1863,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1863,Z1863⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z403,(zb 53 4 (by decide)),Z403,Z403⟩,⟨Z1186,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),Z1186,Z1186⟩,⟨Z2032,(R (zp false [3,29] [40] 0 0 (by decide)) u30 30),Z2032,Z2032⟩,⟨Z2787,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),Z2787,Z2787⟩⟩,⟨⟨Z602,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z602,Z602⟩,⟨Z1352,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z615 u92 92),(zp true [26,28] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1359 u92 92),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z164,(zb 5 4 (by decide)),Z164,Z164⟩,⟨Z936,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z936,Z936⟩,⟨Z1580,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk109.2.2.1.1.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z310,(zb 31 0 (by decide)),Z310,Z310⟩,⟨(R u86 Z1070 86),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1873,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1873,Z1873⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 54 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1196 u95 95),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2044,(zp false [3,39] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2827,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Z2827,Z2827⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,bk109.2.2.1.2.1,bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R (R Z692 u16 16) u30 30),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z185,(zb 13 2 (by decide)),Z185,Z185⟩,⟨Z985,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z985,Z985⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2479,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),Z2479,Z2479⟩⟩,⟨⟨Z346,(zb 37 0 (by decide)),Z346,Z346⟩,⟨(R u86 Z1133 86),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2626,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),Z2626,Z2626⟩⟩,⟨⟨Z488,(zb 61 5 (by decide)),Z488,Z488⟩,⟨Z1233,(zp true [14,25,41] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨Z2077,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),Z2077,Z2077⟩,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z775 u95 95),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1429,(zp true [22,28,41] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 18 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1002,(zp true [11,14,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1774,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1774,Z1774⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z369,(zb 42 0 (by decide)),Z369,Z369⟩,⟨Z1149,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1149,Z1149⟩,⟨Z1967,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2679 u120 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1293,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1499,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1499,Z1499⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R Z270 u22 22),(zb 25 0 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1031,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1031,Z1031⟩,⟨Z1840,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1840,Z1840⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z390,(m.conC 10 (by decide)),Z390,Z390⟩,⟨Z1165,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1165,Z1165⟩,⟨Z1996,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1996,Z1996⟩,⟨Z2731,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u95 95),Z2731,Z2731⟩⟩,⟨⟨Z573,(zp true [14,28] [32] 0 1 (by decide)),Z573,Z573⟩,⟨Z1327,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1327,Z1327⟩,⟨Z2206,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z2206,Z2206⟩,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨bk45.1.1.1.1.1,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1364,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1364,Z1364⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z172,(zb 7 2 (by decide)),Z172,Z172⟩,⟨Z959,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z959,Z959⟩,⟨Z1584,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,17,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z328,(m.conC 11 (by decide)),Z328,Z328⟩,⟨(R u86 Z1077 86),(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1879,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z455,(m.conC 2 (by decide)),Z455,Z455⟩,⟨Z1201,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2049,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),Z2049,Z2049⟩,(zu 54 1 [50,62,22] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u64 (zu 61 0 [63,57,53] (by decide)) 64),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u96 96) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1416,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1416,Z1416⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z189,(zb 14 0 (by decide)),Z189,Z189⟩,⟨Z990,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨Z1731,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨(R Z2485 u128 128),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z350,(zb 37 4 (by decide)),Z350,Z350⟩,⟨(R u86 Z1137 86),(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2651 u56 56),(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z500,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z500,Z500⟩,⟨Z1255,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1255,Z1255⟩,⟨Z2084,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2084,Z2084⟩,(zu 57 0 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z812,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z812,Z812⟩,⟨Z1433,(zp true [22,28,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 20 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1006,(zp true [11,19,26] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1780,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1780,Z1780⟩,⟨bk113.1.1.2.2.1,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92) u95 95),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 42 5 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1153,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z1981,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1981,Z1981⟩,⟨bk49.2.2.1.2.2.1,(zp false [23,33,54] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1305,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1305,Z1305⟩,⟨Z2155,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),Z2155,Z2155⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨Z139,(zb 0 5 (by decide)),Z139,Z139⟩,⟨(R Z905 u22 22),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1516 u95 95),(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z277,(zb 26 0 (by decide)),Z277,Z277⟩,⟨Z1038,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1038,Z1038⟩,⟨Z1850,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z394,(zb 51 0 (by decide)),Z394,Z394⟩,⟨Z1173,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1173,Z1173⟩,⟨Z2017,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u95 95),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,(zp true [19,25,41] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,bk45.2.2.2.1.1,bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨bk45.1.1.1.2.2.1,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1381,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1381,Z1381⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z177,(zb 9 3 (by decide)),Z177,Z177⟩,⟨Z968,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z968,Z968⟩,⟨Z1589,(zp true [26,28,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z333,(zb 33 3 (by decide)),Z333,Z333⟩,⟨(R u86 Z1123 86),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1884,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1884,Z1884⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z471,(m.conC 8 (by decide)),Z471,Z471⟩,⟨Z1218,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1218,Z1218⟩,⟨Z2054,(R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30),Z2054,Z2054⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R u64 (zu 62 0 [63,58,30] (by decide)) 64),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z748 u16 16),(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1420,(zp true [22,26,28] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z193,(zb 14 4 (by decide)),Z193,Z193⟩,⟨Z994,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z994,Z994⟩,⟨Z1746,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1746,Z1746⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z354,(zb 38 3 (by decide)),Z354,Z354⟩,⟨(R u86 Z1141 86),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1950,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1950,Z1950⟩,⟨Z2663,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,14] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1278,(zp true [14,28,41] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2093,(zp false [20,24] [40] 1 0 (by decide)),Z2093,Z2093⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1466,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(zp false [6,17,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z244,(zb 20 5 (by decide)),Z244,Z244⟩,⟨Z1016,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,37,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z382,(zb 44 3 (by decide)),Z382,Z382⟩,⟨Z1157,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z1987,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1987,Z1987⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1310,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1310,Z1310⟩,⟨Z2177,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),Z2177,Z2177⟩,bk43.2.2.1.2.2.2⟩⟩,⟨⟨⟨Z150,(zb 2 3 (by decide)),Z150,Z150⟩,⟨(R u86 Z920 86),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(zp true [25,26,59] [] 0 0 (by decide)),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R u86 Z289 86),(zb 27 0 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1042,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1858,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1858,Z1858⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z399,(zb 53 0 (by decide)),Z399,Z399⟩,⟨Z1180,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96) u126 126),Z1180,Z1180⟩,⟨Z2022,(zp false [3,20] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u86 Z2770 86),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1343,(zp true [19,26,47] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk43.2.1.1.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,bk109.2.2.2.2.2.2,bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨bk109.1.1.1.2.2.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1400,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1400,Z1400⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z181,(zb 11 3 (by decide)),Z181,Z181⟩,⟨Z979,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z979,Z979⟩,⟨(R u64 Z1632 64),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2435,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2435,Z2435⟩⟩,⟨⟨Z340,(zb 35 1 (by decide)),Z340,Z340⟩,⟨(R u86 Z1127 86),(zp true [11,41,47] [] 0 0 (by decide)),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1888,(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u96 96) u120 120) u126 126),Z1888,Z1888⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z478,(zb 61 0 (by decide)),Z478,Z478⟩,⟨(R (R Z1225 u22 22) u56 56),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2062,(zp false [17,20] [40] 1 0 (by decide)),Z2062,Z2062⟩,bk113.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z755,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z755,Z755⟩,⟨Z1424,(zp true [22,26,59] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨Z2294,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z2294,Z2294⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 17 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z998,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z998,Z998⟩,⟨Z1768,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z360,(zb 41 2 (by decide)),Z360,Z360⟩,⟨(R u86 Z1145 86),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1961,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1961,Z1961⟩,⟨Z2674,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z512,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z512,Z512⟩,⟨Z1284,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1284,Z1284⟩,⟨(R Z2100 u120 120),(zp false [20,33] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1489 u30 30),(zp true [22,38,59] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z258,(zb 23 2 (by decide)),Z258,Z258⟩,⟨Z1022,(zp true [11,22,28] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u113 Z2521 113),(zp false [17,18,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z386,(zb 47 0 (by decide)),Z386,Z386⟩,⟨Z1161,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1992,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1992,Z1992⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1317,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,⟨Z2202,(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),Z2202,Z2202⟩,bk107.2.2.2.2.1.2⟩⟩,⟨⟨⟨Z159,(zb 3 4 (by decide)),Z159,Z159⟩,⟨(R u86 Z926 86),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1576,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1576,Z1576⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z305,(zb 28 1 (by decide)),Z305,Z305⟩,⟨(R Z1064 u22 22),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1866,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1866,Z1866⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 53 5 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1187,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1187,Z1187⟩,⟨Z2035,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),Z2035,Z2035⟩,⟨Z2801,(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),Z2801,Z2801⟩⟩,⟨⟨Z609,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Z609,Z609⟩,⟨Z1353,(zp true [19,28,47] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 59 0 [63,43,27] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z616 u92 92),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1360,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z165,(zb 6 1 (by decide)),Z165,Z165⟩,⟨Z941,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z941,Z941⟩,⟨Z1581,(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨bk109.2.1.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z318,(zb 31 1 (by decide)),Z318,Z318⟩,⟨(R u86 Z1071 86),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1875,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1875,Z1875⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 9 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1197,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z2046,(zp false [5,20] [40] 1 0 (by decide)),Z2046,Z2046⟩,(zu 54 1 [52,62,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z693 u16 16),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk43.2.2.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z186,(zb 13 3 (by decide)),Z186,Z186⟩,⟨Z986,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),Z986,Z986⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2482 u128 128),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z347,(zb 37 1 (by decide)),Z347,Z347⟩,⟨(R u86 Z1134 86),(zp true [11,47,59] [] 0 0 (by decide)),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2628,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z489,(zb 62 0 (by decide)),Z489,Z489⟩,⟨(R u86 Z1239 86),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2079,(zp false [17,51] [46] 0 1 (by decide)),Z2079,Z2079⟩,(zu 57 0 [56,59,61] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u64 (zu 63 0 [62,61,59] (by decide)) 64),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z776 u95 95),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1430,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1430,Z1430⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1003,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1003,Z1003⟩,⟨Z1775,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1775,Z1775⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z372,(zb 42 2 (by decide)),Z372,Z372⟩,⟨Z1150,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z1970,(zp true [37,59,62] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R Z2680 u120 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1301,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1301,Z1301⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1513 u95 95),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R Z272 u22 22),(zb 25 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1034,(zp true [11,25,26] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1841,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z391,(zb 47 5 (by decide)),Z391,Z391⟩,⟨Z1166,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z2000,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2000,Z2000⟩,⟨Z2734,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z579,(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),Z579,Z579⟩,⟨(R Z1330 u30 30),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨bk45.1.1.1.2.1,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1365,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1365,Z1365⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z173,(zb 7 3 (by decide)),Z173,Z173⟩,⟨Z960,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z960,Z960⟩,⟨Z1585,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z329,(zb 33 0 (by decide)),Z329,Z329⟩,⟨Z1083,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1083,Z1083⟩,⟨Z1880,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1880,Z1880⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z459,(zb 59 0 (by decide)),Z459,Z459⟩,⟨Z1206,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),Z1206,Z1206⟩,⟨Z2050,(zp false [9,20] [40] 1 0 (by decide)),Z2050,Z2050⟩,(zu 54 1 [62,38,22] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z724,(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96) u120 120),Z724,Z724⟩,⟨Z1417,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1417,Z1417⟩,⟨bk107.2.1.2.1.1,(zp false [3,54,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z190,(zb 14 1 (by decide)),Z190,Z190⟩,⟨Z991,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1742,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1742,Z1742⟩,⟨(R Z2486 u128 128),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z351,(zb 38 0 (by decide)),Z351,Z351⟩,⟨(R u86 Z1138 86),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1939,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1939,Z1939⟩,⟨(R Z2653 u56 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z501,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z501,Z501⟩,⟨Z1257,(zp true [14,26,59] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨Z2086,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Z2086,Z2086⟩,(zu 57 0 [61,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z821,(R (R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120) u126 126),Z821,Z821⟩,⟨Z1435,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1435,Z1435⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,9,30] [] 0 0 (by decide)) u95 95),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1007,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1007,Z1007⟩,⟨Z1781,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1781,Z1781⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u95 95),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 44 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1154,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1982,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1982,Z1982⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1306,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1306,Z1306⟩,⟨Z2172,(zp false [23,51] [46] 0 1 (by decide)),Z2172,Z2172⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨Z141,(m.conC 5 (by decide)),Z141,Z141⟩,⟨(R Z906 u22 22),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1517,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u86 Z283 86),(zb 26 1 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1039 u92 92),(zp true [11,25,59] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1852,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1852,Z1852⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z396,(zb 51 1 (by decide)),Z396,Z396⟩,⟨Z1175,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1175,Z1175⟩,⟨Z2018,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2018,Z2018⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u95 95),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1340,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1340,Z1340⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 59 0 [58,57,27] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,bk45.2.2.2.2.2.1,bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨bk109.1.1.1.2.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1382,(zp true [19,37,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z178,(zb 11 0 (by decide)),Z178,Z178⟩,⟨Z969,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z969,Z969⟩,⟨Z1591,(zp true [26,28,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z334,(zb 33 4 (by decide)),Z334,Z334⟩,⟨(R u86 Z1124 86),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1885,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z472,(zb 59 5 (by decide)),Z472,Z472⟩,⟨(R Z1222 u22 22),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2056,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),Z2056,Z2056⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z749 u16 16),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1421,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 14 5 (by decide)),Z194,Z194⟩,⟨Z995,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1754,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z356,(zb 38 5 (by decide)),Z356,Z356⟩,⟨(R u86 Z1142 86),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1955,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1955,Z1955⟩,⟨Z2668,(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),Z2668,Z2668⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,14] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1279,(zp true [14,28,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R Z2096 u120 120),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1477,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z247,(zb 22 3 (by decide)),Z247,Z247⟩,⟨Z1018,(zp true [11,19,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z383,(zb 44 4 (by decide)),Z383,Z383⟩,⟨Z1158,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),Z1158,Z1158⟩,⟨Z1988,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1988,Z1988⟩,⟨bk113.2.2.1.1.2.1,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92) u95 95),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1311,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1311,Z1311⟩,⟨Z2178,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2178,Z2178⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨Z152,(zb 3 0 (by decide)),Z152,Z152⟩,⟨(R u86 Z922 86),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1573,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1573,Z1573⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R u86 Z292 86),(zb 27 1 (by decide)),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1056,(zp true [11,26,59] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1859,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1859,Z1859⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z400,(zb 53 1 (by decide)),Z400,Z400⟩,⟨Z1181,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1181,Z1181⟩,⟨Z2028,(zp false [3,23] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨(R u86 Z2779 86),(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z592,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),Z592,Z592⟩,⟨Z1350,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1350,Z1350⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,bk109.2.2.2.2.2.1,bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨bk109.1.1.1.2.2.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1407 u92 92) u95 95),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z182,(zb 11 5 (by decide)),Z182,Z182⟩,⟨Z980,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z980,Z980⟩,⟨(R u64 Z1634 64),(zp true [26,28,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u64 Z2452 64),(R (R (zp false [9,27,30] [] 0 0 (by decide)) u92 92) u95 95),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z341,(zb 35 2 (by decide)),Z341,Z341⟩,⟨(R u86 Z1128 86),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1889,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1889,Z1889⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z483,(zb 61 1 (by decide)),Z483,Z483⟩,⟨(R (R Z1227 u22 22) u56 56),(zp true [14,22,28] [] 0 0 (by decide)),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2064,(zp false [17,23] [46] 0 1 (by decide)),Z2064,Z2064⟩,bk113.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z772,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z772,Z772⟩,⟨Z1425,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1425,Z1425⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 17 3 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z999,(zp true [11,14,22] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1769,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,(zb 41 3 (by decide)),Z363,Z363⟩,⟨(R u86 Z1146 86),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1962,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1962,Z1962⟩,⟨(R Z2675 u120 120),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u95 95),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1286,(zp true [14,28,62] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2101 u120 120),(zp false [20,39] [40] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1490 u30 30),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z262,(zb 23 5 (by decide)),Z262,Z262⟩,⟨Z1025,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2522,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z387,(zb 47 1 (by decide)),Z387,Z387⟩,⟨Z1162,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z1162,Z1162⟩,⟨Z1993,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1993,Z1993⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z559,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),Z559,Z559⟩,⟨Z1321,(zp true [14,47,59] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2203,(R (zp false [29,57] [40] 0 0 (by decide)) u30 30),Z2203,Z2203⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨Z160,(zb 3 5 (by decide)),Z160,Z160⟩,⟨(R u86 Z927 86),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1577,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z307,(zb 28 4 (by decide)),Z307,Z307⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1867,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1867,Z1867⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zb 54 1 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1190,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z1190,Z1190⟩,⟨Z2038,(R (zp false [3,29] [46] 0 0 (by decide)) u30 30),Z2038,Z2038⟩,⟨Z2807,(R (zp false [29,39,57] [] 0 0 (by decide)) u30 30),Z2807,Z2807⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1354 u92 92),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z617 u92 92),(zp true [26,47] [16] 1 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1361,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1361,Z1361⟩,⟨bk107.1.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z166,(zb 7 0 (by decide)),Z166,Z166⟩,⟨Z957,(zp true [7,26,59] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1582,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1582,Z1582⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 31 2 (by decide)),Z320,Z320⟩,⟨(R u86 Z1072 86),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1876,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1876,Z1876⟩,⟨Z2575,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1198 u95 95),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2047,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),Z2047,Z2047⟩,(zu 54 1 [52,38,22] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (zu 61 0 [60,63,53] (by decide)) 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u96 96) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1412 u95 95),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z187,(zb 13 4 (by decide)),Z187,Z187⟩,⟨Z988,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z988,Z988⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2483,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),Z2483,Z2483⟩⟩,⟨⟨Z348,(zb 37 2 (by decide)),Z348,Z348⟩,⟨(R u86 Z1135 86),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2648,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z2648,Z2648⟩⟩,⟨⟨Z495,(m.conC 6 (by decide)),Z495,Z495⟩,⟨(R (R Z1252 u96 96) u120 120),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2080,(zp false [18,20] [40] 1 0 (by decide)),Z2080,Z2080⟩,(zu 57 0 [59,61,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z808,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z808,Z808⟩,⟨Z1431,(zp true [22,28,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 18 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1004,(zp true [11,14,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1778,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1778,Z1778⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 42 3 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1151,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1975,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1302,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1302,Z1302⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 0 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z883,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R Z1514 u95 95),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,24,30] [] 0 0 (by decide)) u95 95),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u22 22),(zb 25 4 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1036 u92 92),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1847,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1847,Z1847⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z392,(zb 48 0 (by decide)),Z392,Z392⟩,⟨Z1167,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1167,Z1167⟩,⟨Z2006,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨Z2742,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u95 95),Z2742,Z2742⟩⟩,⟨⟨Z581,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z581,Z581⟩,⟨(R Z1333 u30 30),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.sepC 60 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨bk45.1.1.1.1.2.2,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1369,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1369,Z1369⟩,⟨(R u107 Z2241 107),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z175,(zb 7 5 (by decide)),Z175,Z175⟩,⟨Z962,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z962,Z962⟩,⟨Z1586,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z331,(zb 33 1 (by decide)),Z331,Z331⟩,⟨Z1094,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1094,Z1094⟩,⟨Z1882,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,⟨bk49.2.1.1.1.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z463,(zb 59 1 (by decide)),Z463,Z463⟩,⟨Z1207,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1207,Z1207⟩,⟨Z2051,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2051,Z2051⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.sepC 62 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z746 u16 16),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1418,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1418,Z1418⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z191,(zb 14 2 (by decide)),Z191,Z191⟩,⟨Z992,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1744,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1744,Z1744⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z352,(zb 38 1 (by decide)),Z352,Z352⟩,⟨(R u86 Z1139 86),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1943,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2654 u56 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z505,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z505,Z505⟩,⟨Z1275,(zp true [14,26,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2088,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),Z2088,Z2088⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1437,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1437,Z1437⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1008,(zp true [11,19,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1782,(zp true [28,35,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z380,(zb 44 1 (by decide)),Z380,Z380⟩,⟨Z1155,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z1985,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1985,Z1985⟩,⟨bk49.2.1.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1307,(zp true [14,37,41] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2175,(R (zp false [24,29] [40] 0 0 (by decide)) u30 30),Z2175,Z2175⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨Z146,(m.conC 11 (by decide)),Z146,Z146⟩,⟨Z907,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z907,Z907⟩,⟨(R Z1518 u95 95),(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2329,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),Z2329,Z2329⟩⟩,⟨⟨(R u86 Z285 86),(zb 26 2 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1040 u92 92),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1853,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z397,(zb 51 2 (by decide)),Z397,Z397⟩,⟨Z1177,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u96 96) u120 120),Z1177,Z1177⟩,⟨Z2020,(zp false [20] [40,46] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2759 u22 22),(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z589,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z589,Z589⟩,⟨Z1341,(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),Z1341,Z1341⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zu 59 0 [58,51,27] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,bk45.2.2.2.2.1.2,bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨bk109.1.1.1.1.2,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1383,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1383,Z1383⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z179,(zb 11 1 (by decide)),Z179,Z179⟩,⟨Z970,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z970,Z970⟩,⟨Z1592,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z335,(zb 33 5 (by decide)),Z335,Z335⟩,⟨(R u86 Z1125 86),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1886,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z1886,Z1886⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z475,(m.conC 0 (by decide)),Z475,Z475⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2058,(R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30),Z2058,Z2058⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zl 62 0 [60,58,54,46,30] (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z750,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z750,Z750⟩,⟨Z1422,(zp true [22,26,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 17 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z996,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1755,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1755,Z1755⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z357,(zb 41 0 (by decide)),Z357,Z357⟩,⟨(R u86 Z1143 86),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1956,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1956,Z1956⟩,⟨Z2669,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,28] [16] 1 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1281,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1281,Z1281⟩,⟨(R Z2098 u120 120),(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1487 u30 30),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z249,(zb 23 0 (by decide)),Z249,Z249⟩,⟨Z1019,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z384,(zb 44 5 (by decide)),Z384,Z384⟩,⟨Z1159,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1159,Z1159⟩,⟨Z1990,(zp true [41,47,59] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1315,(zp true [14,41,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2179,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Z2179,Z2179⟩,bk43.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z154,(zb 3 1 (by decide)),Z154,Z154⟩,⟨Z923,(zp true [7,19,37] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1574,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1574,Z1574⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,30,53] [] 0 0 (by decide)) u95 95),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 27 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1057,(zp true [11,26,62] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1862,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1862,Z1862⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z402,(zb 53 2 (by decide)),Z402,Z402⟩,⟨Z1184,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1184,Z1184⟩,⟨Z2029,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2029,Z2029⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z596,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z596,Z596⟩,⟨Z1351,(zp true [19,26,59] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 59 0 [57,43,27] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,bk109.2.2.2.2.1,bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z665 u78 78),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z183,(zb 13 0 (by decide)),Z183,Z183⟩,⟨Z983,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z983,Z983⟩,⟨(R u64 Z1643 64),(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2457 u16 16),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z343,(zb 35 3 (by decide)),Z343,Z343⟩,⟨(R u86 Z1131 86),(zp true [11,41,59] [] 0 0 (by decide)),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1890,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1890,Z1890⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z484,(m.conC 7 (by decide)),Z484,Z484⟩,⟨(R u86 Z1228 86),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2067,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2067,Z2067⟩,bk113.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z773 u95 95),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1426,(zp true [22,26,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 17 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1000,(zp true [11,14,28] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1771,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z365,(zb 41 4 (by decide)),Z365,Z365⟩,⟨(R u86 Z1147 86),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1964,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2676 u120 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1287,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1287,Z1287⟩,⟨Z2102,(zp false [20,51] [40] 1 0 (by decide)),Z2102,Z2102⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,11,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1497,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1497,Z1497⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,20,30] [] 0 0 (by decide)) u95 95),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z265,(zb 24 0 (by decide)),Z265,Z265⟩,⟨Z1027,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1027,Z1027⟩,⟨Z1833,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z388,(zb 47 2 (by decide)),Z388,Z388⟩,⟨Z1163,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1163,Z1163⟩,⟨Z1994,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1994,Z1994⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z565,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1322,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1322,Z1322⟩,⟨Z2204,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z2204,Z2204⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨Z161,(zb 5 0 (by decide)),Z161,Z161⟩,⟨(R u86 Z928 86),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1578,(zp true [25,41,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.2.1.2.1.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z308,(zb 28 5 (by decide)),Z308,Z308⟩,⟨(R Z1067 u22 22),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1869,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1869,Z1869⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 54 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1193,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1193,Z1193⟩,⟨Z2041,(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),Z2041,Z2041⟩,⟨(R Z2809 u56 56),(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z613,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),Z613,Z613⟩,⟨(R Z1355 u92 92),(zp true [19,28,59] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
