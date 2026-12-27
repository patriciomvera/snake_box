import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s9106 : Store4 := (node (node (node (node (node (lf 1597575) (lf 13087211566) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 100067101442102) (lf 1450033) (lf 1450033)) (node (lf 1504262753983479878) (lf 138546787582024) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 1135045111048913082)) (node (node (lf 11610988683) (lf 112161125761100) (lf 11610988683) (lf 11610988683)) (node (lf 101167352135846) (lf 11543707720) (lf 101167352135846) (lf 101167352135846)) (node (lf 974871) (lf 101164197019656) (lf 974871) (lf 974871)) (lf 3490073)) (node (node (lf 1261038683667202056) (lf 11543707672) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548475) (lf 100061195862070) (lf 1548475) (lf 1548475)) (lf 1908841) (lf 3424599)) (node (node (lf 1035927981061849222) (lf 113257751363608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926222979120) (lf 1135012667535720512) (lf 175926222979120) (lf 175926222979120)) (lf 16175145137) (lf 3359103))) (node (node (node (lf 10000343173) (lf 918841539252813888) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446953) (lf 1135007173199233078) (lf 62126769446953) (lf 62126769446953)) (node (lf 647245) (lf 1080976068271833164) (lf 647245) (lf 647245)) (lf 210014909153390)) (node (node (lf 1695879) (lf 131952335061104) (lf 1695879) (lf 1695879)) (node (lf 66524816023607) (lf 131952939040880) (lf 66524816023607) (lf 66524816023607)) (node (lf 2048202) (lf 6789149491433807593480) (lf 2048202) (lf 2048202)) (lf 3359031)) (node (node (lf 1540236) (lf 102259413696536) (lf 1540236) (lf 1540236)) (node (lf 12953559213) (lf 918834385179476022) (lf 12953559213) (lf 12953559213)) (lf 1941613) (lf 3195235)) (node (node (lf 31338833174537) (lf 7084369471799921393704) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 9298077853035035983936) (lf 1614019) (lf 1614019)) (lf 68727597867093) (lf 107213658325016))) (node (node (node (lf 4765048839) (lf 1080971125838446656) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357025861650) (lf 1135009372222488634) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 630857) (lf 9298239989218691383372) (lf 630857) (lf 630857)) (lf 2072817)) (node (node (lf 1220629) (lf 819747494782369816) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 5637734446) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 1368227) (lf 113254932742168) (lf 1368227) (lf 1368227)) (node (lf 1581243) (lf 1080963974181027894) (lf 1581243) (lf 1581243)) (lf 7584211051) (lf 3424633)) (node (node (lf 57728186064937) (lf 918826688598081576) (lf 57728186064937) (lf 57728186064937)) (node (lf 112163408068740) (lf 1080976068271767624) (lf 112163408068740) (lf 112163408068740)) (lf 974903) (lf 11543101475))) (node (node (node (lf 2751668233) (lf 13086916680) (lf 2751668233) (lf 2751668233)) (node (lf 1098979476094877844) (lf 105564659679296) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12544308438262509879364) (lf 1135020364117508174) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3547567)) (node (node (lf 1261021641035644936) (lf 100067101294616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16845856939) (lf 1080976068271767598) (lf 16845856939) (lf 16845856939)) (node (lf 7047274567) (lf 8560081975002093977638) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 11342749829) (lf 112155823800344) (lf 11342749829) (lf 11342749829)) (node (lf 1581121) (lf 918839882200711232) (lf 1581121) (lf 1581121)) (lf 62129856946281) (lf 3219847)) (node (node (lf 8560081976655523119240) (lf 11543412782) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7047028745) (lf 1080977167783411784) (lf 7047028745) (lf 7047028745)) (lf 1024123) (lf 13086818350)))) (node (node (node (node (lf 1597579) (lf 138551552344110) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 100067101540406) (lf 4362477615) (lf 4362477615)) (node (lf 15973605578) (lf 8855365009061525962828) (lf 15973605578) (lf 15973605578)) (lf 2072701)) (node (node (lf 11610988677) (lf 1135019267223158860) (lf 11610988677) (lf 11610988677)) (node (lf 1515577) (lf 113261241368654) (lf 1515577) (lf 1515577)) (node (lf 1540295949250248726) (lf 103363220307976) (lf 1540295949250248726) (lf 1540295949250248726)) (lf 3522841)) (node (node (lf 12617678988) (lf 138550008840216) (lf 12617678988) (lf 12617678988)) (node (lf 12685107373) (lf 1080963973643829302) (lf 12685107373) (lf 12685107373)) (lf 66528037642313) (lf 3539287)) (node (node (lf 31339370061863) (lf 131948912214040) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581241) (lf 918839882737614912) (lf 1581241) (lf 1581241)) (lf 7852679219) (lf 3383707))) (node (node (node (lf 10000375941) (lf 105564055699520) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 102266124697658) (lf 7583834161) (lf 7583834161)) (node (lf 647241) (lf 112158239785036) (lf 647241) (lf 647241)) (lf 25636585590)) (node (node (lf 13825556614) (lf 1135039058432458864) (lf 13825556614) (lf 13825556614)) (node (lf 31339772715033) (lf 138550008840312) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820749) (lf 8560036922513145774088) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 319523) (lf 1080966172666970136) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 8855355989767643299894) (lf 1548461) (lf 1548461)) (lf 139104396091597) (lf 3309929)) (node (node (lf 57728185999399) (lf 819747499211669544) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 927847081992372288) (lf 1663171) (lf 1663171)) (lf 66528306045013) (lf 10939334680))) (node (node (node (lf 1122439) (lf 107215269593152) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 105564659580992) (lf 12282388627) (lf 12282388627)) (node (lf 925773) (lf 1135019264605880396) (lf 925773) (lf 925773)) (lf 2072769)) (node (node (lf 1220755) (lf 864783491727163416) (lf 1220755) (lf 1220755)) (node (lf 66524816023577) (lf 131948912115758) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 1400995) (lf 5637734424) (lf 1400995) (lf 1400995)) (node (lf 1581239) (lf 927843783054786618) (lf 1581239) (lf 1581239)) (lf 7584210991) (lf 3449251)) (node (node (lf 57727649128457) (lf 100067101294638) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 112158239719496) (lf 5302198343) (lf 5302198343)) (lf 1693419988264583272) (lf 11543273518))) (node (node (node (lf 4899151881) (lf 10939727944) (lf 4899151881) (lf 4899151881)) (node (lf 11437512781245968695318) (lf 1080969475228827712) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12544200348022960848916) (lf 131949449314388) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3375385)) (node (node (lf 1261038683667218452) (lf 11543314456) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126003273486450858) (lf 138546787581998) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535)) (lf 3391829)) (node (node (lf 1368103) (lf 1080976068271767576) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452080) (lf 927847081589669952) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16175194349) (lf 3391869)) (node (node (lf 8560118005452542083208) (lf 131952938975278) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893214411) (lf 113257751363656) (lf 13893214411) (lf 13893214411)) (lf 8389615675) (lf 112163272884270)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080966176089964602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446959) (lf 1080963977670688822) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231113) (lf 927853681478058060) (lf 5302231113) (lf 5302231113)) (lf 14020088513050675347548)) (node (node (lf 13758734477) (lf 131952334995540) (lf 13758734477) (lf 13758734477)) (node (lf 35737953558569) (lf 131952938975316) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 107761266884616) (lf 1007699) (lf 1007699)) (lf 3211559)) (node (node (lf 1212556) (lf 1080963973643681816) (lf 1212556) (lf 1212556)) (node (lf 16980091067) (lf 100063611781174) (lf 16980091067) (lf 16980091067)) (lf 66528037642281) (lf 3318163)) (node (node (lf 26940786663433) (lf 131949449314328) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581233) (lf 8855355995265201438784) (lf 1581233) (lf 1581233)) (lf 2007157) (lf 3408255))) (node (node (node (lf 13221601413) (lf 107215269298240) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833321) (lf 1080966176693944378) (lf 132503030833321) (lf 132503030833321)) (node (lf 925775) (lf 1135019264605585484) (lf 925775) (lf 925775)) (lf 25636585582)) (node (node (lf 3422724115) (lf 138549404860536) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1080963973643681838) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 6789194527430081380360) (lf 8389369941) (lf 8389369941)) (lf 3375425)) (node (node (lf 417827) (lf 1080969471201902616) (lf 417827) (lf 417827)) (node (lf 2072765) (lf 918834387595395126) (lf 2072765) (lf 2072765)) (lf 132507057627309) (lf 3375481)) (node (node (lf 57727112241161) (lf 864783495485456424) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 8855365002464456196160) (lf 1613893) (lf 1613893)) (lf 991351) (lf 131952334995480))) (node (node (node (lf 1368199) (lf 1135014321366990912) (lf 1368199) (lf 1368199)) (node (lf 12685041829) (lf 918839888643194944) (lf 12685041829) (lf 12685041829)) (node (lf 925769) (lf 1080977167783460942) (lf 925769) (lf 925769)) (lf 1974465)) (node (node (lf 1220741) (lf 92367030124568) (lf 1220741) (lf 1220741)) (node (lf 12416639145) (lf 8053653550) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 127555697705016) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 1466531) (lf 131948912115736) (lf 1466531) (lf 1466531)) (node (lf 1532087) (lf 1080966172667084858) (lf 1532087) (lf 1532087)) (lf 7449731119) (lf 3506553)) (node (node (lf 57728185999369) (lf 102266124582958) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217785703672605851654) (lf 1135019264605519944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988264583224) (lf 11544060024))) (node (node (node (lf 9195012228) (lf 138549404860488) (lf 9195012228) (lf 9195012228)) (node (lf 11437512781245968597014) (lf 105564659974208) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12544308438262509879316) (lf 1135039055815114836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3408153)) (node (node (lf 10330428896601853558792) (lf 11543412760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 8855301946572114755638) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 8560118009296671146032) (lf 7449927719) (lf 7449927719)) (lf 3490133)) (node (node (lf 30239724216359) (lf 1135019264605519896) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223011896) (lf 1080969471201968192) (lf 175926223011896) (lf 175926223011896)) (lf 16175194345) (lf 3416479)) (node (node (lf 8560118009301034123400) (lf 11543707694) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 1135020364117164104) (lf 1679437) (lf 1679437)) (lf 1007675) (lf 13086916654)))) (node (node (node (node (lf 9463472261) (lf 107215269199936) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 100067101835318) (lf 7583703087) (lf 7583703087)) (node (lf 7583948877) (lf 9298086866831360507980) (lf 7583948877) (lf 7583948877)) (lf 14020088513050675216444)) (node (node (lf 1695883) (lf 131954482479188) (lf 1695883) (lf 1695883)) (node (lf 35737953558553) (lf 11543707732) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 6494001586253917896712) (lf 1007691) (lf 1007691)) (lf 3195187)) (node (node (lf 1540244) (lf 100063611633688) (lf 1540244) (lf 1540244)) (node (lf 1581245) (lf 1135007169977581622) (lf 1581245) (lf 1581245)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 57727649128487) (lf 1135039055815114776) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 918839885153534016) (lf 581699) (lf 581699)) (lf 66528306159701) (lf 3441023))) (node (node (node (lf 2617319431) (lf 1080969474624847936) (lf 2617319431) (lf 2617319431)) (node (lf 105564995944616) (lf 102266125090874) (lf 105564995944616) (lf 105564995944616)) (node (lf 7583932489) (lf 1080976068808933452) (lf 7583932489) (lf 7583932489)) (lf 25636552814)) (node (node (lf 11946590355) (lf 138551552344184) (lf 11946590355) (lf 11946590355)) (node (lf 35737953443865) (lf 102259413696558) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 8560081958509419560968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 1351843) (lf 112155286896664) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 9298077847537477845046) (lf 16980091053) (lf 16980091053)) (lf 1957999) (lf 3408249)) (node (node (lf 31339370061833) (lf 92367030386728) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412161093) (lf 927853678659469384) (lf 46734412161093) (lf 46734412161093)) (lf 8121147447) (lf 107213658587176))) (node (node (node (lf 1122313) (lf 10939433032) (lf 1122313) (lf 1122313)) (node (lf 12416491669) (lf 927847087897952320) (lf 12416491669) (lf 12416491669)) (node (lf 696403) (lf 1080977168320561230) (lf 696403) (lf 696403)) (lf 16913400000)) (node (node (lf 3691192343) (lf 11543101464) (lf 3691192343) (lf 3691192343)) (node (lf 12953526441) (lf 112155823800366) (lf 12953526441) (lf 12953526441)) (node (lf 7852597349) (lf 6789194543922755797030) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 11611218085) (lf 8053653528) (lf 11611218085) (lf 11611218085)) (node (lf 12886425782) (lf 918836584202731578) (lf 12886425782) (lf 12886425782)) (lf 131957436268774) (lf 3539321)) (node (node (lf 6789194545579406164104) (lf 11543314478) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047028807) (lf 113255335444552) (lf 7047028807) (lf 7047028807)) (lf 1693419988264484920) (lf 13087637624))) (node (node (node (lf 1155211) (lf 138551552344136) (lf 1155211) (lf 1155211)) (node (lf 12282388647) (lf 1135012670757371968) (lf 12282388647) (lf 12282388647)) (node (lf 974919) (lf 96766150443016) (lf 974919) (lf 974919)) (lf 3424537)) (node (node (lf 1261038683667218440) (lf 131952938975256) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311931) (lf 927841584031531062) (lf 68723839311931) (lf 68723839311931)) (lf 6912794663) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 1080977167783411736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011888) (lf 105561169920064) (lf 175926223011888) (lf 175926223011888)) (lf 16175194289) (lf 3506557)) (node (node (lf 8707709976289488486564) (lf 138550008840238) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756131049668) (lf 131949449314376) (lf 129756131049668) (lf 129756131049668)) (lf 16980598971) (lf 131952334995502)))))
set_option maxRecDepth 524288 in
private def p9106 : Prog := (q (q (ReplayFast.packedGroup 6 0x91a04cc029019901d603a8233016208d203ac07504d202b41364075814e02c41354073811a03b2038c0b3010e08e2037c0e103920632036c0cb011d01ae05c812880d30194034814b03f604440fc4069800608040758103029e080c0bc81d303ca0d040ec81fd02d204b40c2814901d207ec0fc806782d2026a032c00301d604cc09881570205018e031806500ea01c4037832a80cb018c194833700e60cea031c06300d20194033833280d3018c196806d0679018e031806b00d20cba02cc059013102a60aa818e80c3022c070401983d2006c00c81ee80bb00dc07d817c805b050c0a3401180760184007819301da064402e8011006e00b2043c0a701520902030c0610076003c0c88115050900fe07081df068d00b600d80a7005a00fa042c0b30116069a030c03b00c2064402ec05d047d018601d806101a603b2030c05d01aa017c06c8191051a0aa40598087034d017608a800e808702cc042403b8076010c076403b80760a2402e80d5052101761558243016604f40d340438076034c144403b84860aac056816f006e003c1a3801b033606640d082ef007603dc091403b824a08c2007c03b01da08ec02182a1001e00ec07680118106017a007c0b302da069c14580d5050200dc070834500c206b40d8813703520bbc07f800f013a03c409c801100ba05540734043807603b411d8043054101160dd818c808702cc05f403b84760a8406980d105020a2c0be80ad006e079c0cf80430075007605981a68013002400e8007008900ae04180de80070004001802a8113091409f82bd05a202cc04480d70276006c161413b827600c4020c02d008104fe09f82cb01fa0a1209fc111058503c60b6818e817f021402f40ab817e0a3a044c0830155017e13e80f104f6017c044819681e308dc0ca819101da09f413c827f016605b4078818880bf08dc0c9805e825f00dc056803a81fb032401240dd81fa03bc00683248157022c156408982a6065413d405f84f203b4059816d03e607c413b82f1015607340eb827305de06cc049808900be09fa055c0b302da0bc40e682ef01aa05cc13a405f806e045c059816d0692037401881a905de06d40e380ab031e004409f816b02ce017c0a8812e82a709e40218159032609fa021c031008502ae0b8809c80fb0654076405d81560172017c033005d005e00b807c828f05b40bb40cf819e0082095c19d03aa04aa09ec08304fd04ee0608046825704b40de40c38186009208cc0bf02f606bc0c34025804a012204dc0ef02560462030c34302e90136041813c805b067c0d880e0801f02cc0e0819f0356071403081db034a026c04e8163005a013409d800e820306e40804135826a04cc075818081e306fc0ce40e781ce051a021c0c7008d0036006804301e104f60f0819c810b02140b68153027906be0d780de834f07840b941a38046032c021c03500850086010804880ef02d402b8076823702fc08d40cd819a0d2401981a30091046e0b6812b02d2069a07fc2ef036a04940e840f58256046a073c0e701e903a607480eb01fd06060c08128829703a4075814a83b702cc01d41b7836e07120e5c1550545012e02a80530175003e025800e827b03840e4818e80bf04f402f40278052009c00241478396051a0e1c01b0081046e077811a823b05a4096811c836f06fc0be414b829603fa0c4c16902e903ee0b881b703cd003600680f0812705c404940ed81da064407d411d83ba047207dc1db053503b614f81db05360a64149829d025a04440858169052a0a5c0bc816d01f6040c0a7815b031203fc0f280ed0385076e08a829283a705e40b6818883870d0408c41a1838606840e24009801200720e8c16d031507160568326838700dc056803e833b05b4049c179031500be049802e812305a4096811d033a0d0409081da80bb05c402e40878106021a007c06d001d0136026809080bf012c02f411d822e047208cc117023106de0e981b68383074c0e840f5838a03d2091c1c3024506de0e0812281eb06dc07a406182de0cfa028c05100c103c607480f083c30724070417782ee07340f181e1031505f60be8230864f05bc0bb411b822e046a044c0a5011203820dcc1e30371077e0cf81b080eb0ce403a832680bb017404e41af83b206ba0eec34b02e9073e07d812882b304b40ac41c7807606840ba415982f205b408b816902b106f608b8169023906ee0e480de82e705b40be818a82b304740dd81bd03ba071c0e781e503be05cc0c4815903090d2e1a081ce8353078c0d441db839e05d20dfc2ef039906d60f181bf024506ce0da81b281bb06b40cd80dd007602f40ed4349819a011a1a3c01b007d0c0e07d810285e3050c0bb4039803600e20d5c1d30355067e0e9819e839307240f0419d822e06720eac1d503750bbe0f181e0846305c40c541db8062011a0ecc1dd03b5069e0bc81a70316076c0eac1dd03c9067608e803b037607740ce41c983c606b20d3c179030d0696059803e834307540e381a08347002c00241998332068a097c12f034a07640e4413b834a07640d3410d82760434178810905f10436089810d05dd02c605880a9016608c209dc1150222042c181400f801e04ec02f434582da05dc1a1c0e103a2074c0d84087810e0a6a1a0c1dd0375013e027805100f50c9e193832d00d60cba19fc0ad02e9) (ReplayFast.packedGroup 5 0x4c40ab8302807b00f40068207021e084201ec0a5029e0654109820d040e074c0ea806680470644032401180560122006c00d001f0044007802d004500de0158046801f008c08b803701da07dc0fa800f0056012406980d1008e0904143828f001601740798033004e0a8a01bc045009e003c0088241015603540388287007a00dc01f404f8056003c022800900f20902022c023002200b6015802f008d008e15380230056011c018800f002205e40e881e7033e08f405981c2804700440bc80ed001e0a9c069823d050602b40168195054900360c980d3032a003404480fd0046044c1664023832a032400680fd008e00c40448023058e043c167402382b20454160400d81fa03240248023008a011c006822d045e0c4c084805906310036071819501fa03240248023008a013c02380ad0012003402d801b022a0cc418880ef0639016e10f82f5043a042402c82fc809f099c089825c808b0324023803101fa0654022804f00be044c04982ff00b60c6a02fc2f3022a0c3a027c0c9008e00c4024802301fa06540b780ad023a005c02f8227009e089402c405f80620474083811504320bdc10b80598066009a027c109062901160ca804504ae045413240458192011c01880fd032a01140958262808b044c12d8115049d00be018812a805700ac004c013001100ae063802b005d00e60c18196805700e4015818301b2065a01dc15b014900ae065807d0076025401d802b0196003c00d803d063d00ee0658039017a026c02f403981960042017c0cb01d900ae015819500e601b2015c15f02c206540c8803b019602f404a802b02f20294040808f010e028c02780df008a06b40d882ef033e062c09080c101ae01ec017805f05420a9c14781cb013e00e40968119004e00c40b28058810f023c05e802b02f2020406d81ad03620bbc0cf8093031604841a3808701aa0b12015c2bb060200ac18c811106060c4a04ac0cb048101ee050809500f500ee0ca81910075021e06b80b5066a0c8407c800e8077020405e808700da023401d409d85be0444173407980360c8a02bc057011a01e203ac0d900e900ae0aa80830056027402281ad023e049c080409d837602a202dc1d501e900f6041827c802f02e4171819506160c240b680d301a2096416482d7015a00dc0be81b703ce05040a2819f035609c4063809d016e011c02d8031007a039400b40b98172064c05d82e280df055403740b981720c3205dc30b04b206441848043056d02e615b8259017202cc18540b9809a0c2a058c17f0175029607581030005026e04180878376067203ac0750162026a038c071010e0a1a04dc0af014a)) (q (ReplayFast.packedGroup 4 0xb410d8033005e002412b80af014e09bc1628023002a00ea017c011006e005c016821b005e05e40068029001600cc00082b505f6020c037402d805e005c0068029005a094c059804d056100be00b8191006e0044005802500b5005e00b8037006606440088025005e0444111402f80160004088810b060d005e01b8017005e005c0048035006e00cc008800b004a00040888220806b0094015803502160c1200bc0250222005a01ac10504c2006c06e4029804a027401b8031007204ac01b8011004a005c105810905d6007c0148034807300940c882e902220b8201ac0350066001200ac01f002a0012001c045049600e4133817f000609540e7810b04bd000e01c826703da00ac12d8109000600fa01cc00d00710116012825b001a09340f6801104c6007c132811b0212099c01fc02104bd00960158024801f033c0074025804a003a01ec0c3001d00ee03b800e804f068c0074023811a003a000c001004d00860008098800b00040024019818a05fc02540038042003a000c00100760192000c00301b2008c0cb800f014a057c0ae80690006020c015802301d604c40008009008e04d406a806b00a201fc02b809700ea018c00c832c8007008c001800d0429000e01e8003007e03a40a6800e800700f4001803f801a0822001c0030266) (q (ReplayFast.packedGroup 3 0x812006c025002a003401b8027006600040848012801b00341074015801a0b92009c00d05d9003e00c801f0032003c00b8015006e00cc00c802103d600dc008800b004a004c12740218032021400b4019802e00640108009004600a400e4021801e002416a401980120bfa007c02b003200f4007819100420432015c00d0012065a014c0830565008e0048002803f009408982f2802f0094006800905ba044c16c40138002041c00940158492010c157401385f6003412882db0166002401b82f90062022c03081b1033e04bc15f80d5034e0b4a003c02b01610016003801f00260012004c0370022002c0068029002e) (ReplayFast.packedGroup 2 0x9000204540074001800600dc018800d000201540298229044a07fc0598091010608ac0038012800300dc00080a300620034007801b0082020c01281110571000601b80330022002c006800f003600040028321021602cc18b4013803a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9106 : (runProg 5 (evenMask 217) (s9106,get4 s9106 0) p9106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h78 h79 h87 h90 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u108 := (R u112 (R (R (R (R Z2483 u80 80) u104 104) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have u71 := (R (R (R u79 (R (R Z772 u75 75) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z773 u75 75) u77 77) 79) u80 80) u111 111)
  have u31 := (R u95 Z1572 95)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s9106 := ⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4412 u87 87) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,(R (R Z5445 u22 22) u100 100),Z1201,Z1201⟩,⟨(R (R Z2022 u7 7) u47 47),(R (R Z5814 u100 100) u124 124),(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u78 Z281 78),(R Z4638 u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1410 u75 75) u123 123),(R (R (R Z5478 u22 22) u100 100) u124 124),(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,⟨(R u43 Z2224 43),(R (R Z6769 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3437⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z4963 u22 22) u76 76) u124 124),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R Z5674 u100 100) u106 106),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,Z2628,Z3719⟩,⟨⟨(R Z988 u87 87),(R (R Z5039 u76 76) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5759 u100 100),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u128 Z2884 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4560,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1219,(R Z5452 u22 22),Z1219,Z1219⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z5824 u106 106),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R Z4710 u124 124),(R u79 (R u71 Z344 71) 79),(R u79 (R u71 Z344 71) 79)⟩,⟨Z1420,(R (R Z5503 u22 22) u124 124),Z1420,Z1420⟩,⟨(R (R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110) u111 111),Z6796,(R (R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110) u111 111),(R (R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110) u111 111)⟩,Z3572⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z5003 u76 76) u100 100),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u78 Z1559 78),(R Z5681 u106 106),(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2734,Z3767⟩,⟨⟨Z997,Z5353,Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5766,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2958,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4576,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1279 u26 26),(R Z5462 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z5833,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z459,(R Z4940 u76 76),Z459,Z459⟩,⟨Z1431,(R (R (R Z5553 u87 87) u100 100) u106 106),Z1431,Z1431⟩,⟨(R u113 Z2513 113),Z6841,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5022 u76 76) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 (R u79 Z1601 79) 95),(R Z5702 u124 124),(R u95 (R u79 Z1601 79) 95),(R u95 (R u79 Z1601 79) 95)⟩,(R u63 Z2789 63),Z3860⟩,⟨⟨Z1007,(R Z5391 u106 106),Z1007,Z1007⟩,⟨(R (R Z1779 u100 100) u106 106),(R Z5792 u100 100),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,(R u63 (R u43 Z3018 43) 63),(R (R Z4313 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4600 u100 100) u106 106),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1357 90),(R (R Z5467 u22 22) u106 106),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R Z2176 u44 44),(R Z5850 u124 124),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3339⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4954 u22 22) u76 76),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u95 Z1507 95),(R Z5562 u87 87),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u49 Z2578 49),Z7507,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3680⟩,⟨⟨(R u90 Z923 90),(R (R Z5030 u76 76) u106 106),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1625,(R Z5753 u100 100),Z1625,Z1625⟩,Z2841,Z3868⟩,⟨⟨Z1038,(R (R (R Z5425 u22 22) u87 87) u106 106),Z1038,Z1038⟩,⟨(R u40 Z1856 40),(R Z5798 u100 100),(R u40 Z1856 40),(R u40 Z1856 40)⟩,(R u63 (R u45 Z3108 45) 63),(R (R Z4388 u87 87) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4416 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1209 8),(R (R Z5448 u22 22) u106 106),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2043 u99 99) u104 104) u111 111),Z5819,(R (R (R Z2043 u99 99) u104 104) u111 111),(R (R (R Z2043 u99 99) u104 104) u111 111)⟩,Z3158⟩,⟨⟨(R u78 Z290 78),Z4642,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1413,(R (R Z5491 u22 22) u124 124),Z1413,Z1413⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R Z6770 u16 16) u80 80),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,Z3439⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4964 u22 22) u76 76),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u78 Z1553 78),(R Z5676 u100 100),(R u78 Z1553 78),(R u78 Z1553 78)⟩,Z2645,Z3724⟩,⟨⟨Z994,(R (R Z5043 u76 76) u106 106),Z994,Z994⟩,⟨(R u128 (R u95 Z1658 95) 128),(R Z5762 u106 106),(R u128 (R u95 Z1658 95) 128),(R u128 (R u95 Z1658 95) 128)⟩,(R u49 Z2902 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4566 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1221 8),(R (R Z5455 u22 22) u100 100),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R (R Z5825 u106 106) u124 124),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R (R (R u71 Z349 71) u72 72) u87 87),Z4714,(R (R (R u71 Z349 71) u72 72) u87 87),(R (R (R u71 Z349 71) u72 72) u87 87)⟩,⟨Z1421,(R (R Z5506 u22 22) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2334 45),Z6801,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5008 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5683,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2774,Z3799⟩,⟨⟨Z998,(R Z5360 u124 124),Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2960,(R (R Z4086 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4580 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1283 90),(R (R Z5464 u22 22) u100 100),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z5835 u124 124),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4942 u76 76),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1432,(R (R Z5555 u87 87) u100 100),Z1432,Z1432⟩,⟨(R u113 Z2516 113),Z6843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5023 u76 76) u100 100) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 (R u79 Z1604 79) 95),(R Z5718 u100 100),(R u95 (R u79 Z1604 79) 95),(R u95 (R u79 Z1604 79) 95)⟩,(R u63 Z2796 63),Z3861⟩,⟨⟨Z1008,(R (R Z5419 u22 22) u87 87),Z1008,Z1008⟩,⟨(R u43 Z1789 43),(R (R Z5793 u100 100) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z3073 u44 44) u64 64),(R (R Z4315 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4610 u100 100) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1383 u31 31),(R Z5469 u22 22),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2177 u44 44),(R (R Z5857 u106 106) u124 124),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3432⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z4957 u22 22) u76 76) u100 100),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1517 u77 77),(R (R Z5584 u87 87) u124 124),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩,⟨⟨Z936,(R Z5032 u76 76),Z936,Z936⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z5754 u100 100),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,(R u128 Z2868 128),Z3874⟩,⟨⟨Z1039,(R (R Z5427 u22 22) u87 87),Z1039,Z1039⟩,⟨(R u109 Z1918 109),(R (R Z5799 u100 100) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u45 Z3115 45),(R Z4392 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1210,(R Z5450 u22 22),Z1210,Z1210⟩,⟨(R u40 Z2050 40),(R Z5820 u124 124),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z293 78),(R Z4678 u106 106),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1418,(R (R Z5495 u22 22) u106 106),Z1418,Z1418⟩,⟨(R u45 Z2307 45),(R (R Z6772 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3500⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4998 u76 76),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u78 Z1555 78),(R (R Z5677 u100 100) u124 124),(R u78 Z1555 78),(R u78 Z1555 78)⟩,Z2646,Z3756⟩,⟨⟨Z995,(R (R Z5051 u76 76) u124 124),Z995,Z995⟩,⟨(R u128 (R u95 Z1660 95) 128),Z5764,(R u128 (R u95 Z1660 95) 128),(R u128 (R u95 Z1660 95) 128)⟩,Z2946,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4568 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1240,(R Z5460 u22 22),Z1240,Z1240⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z5826 u106 106),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4722 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1423,(R Z5528 u87 87),Z1423,Z1423⟩,⟨(R u45 Z2335 45),Z6819,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5017 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5684 u124 124),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,Z2776,Z3858⟩,⟨⟨Z999,(R Z5379 u124 124),Z999,Z999⟩,⟨Z1731,Z5770,Z1731,Z1731⟩,(R u63 (R u43 Z3005 43) 63),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4584,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1338 90),(R Z5465 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z5839 u106 106),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,(R u128 (R u112 Z3310 112) 128)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4949 u76 76) u124 124),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1441 90),(R (R (R Z5556 u87 87) u100 100) u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2518 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5025 u76 76) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 (R u79 Z1610 79) 95),(R Z5721 u100 100),(R u95 (R u79 Z1610 79) 95),(R u95 (R u79 Z1610 79) 95)⟩,(R u63 Z2807 63),Z3863⟩,⟨⟨Z1009,(R (R Z5420 u22 22) u87 87),Z1009,Z1009⟩,⟨Z1807,(R Z5794 u100 100),Z1807,Z1807⟩,(R (R Z3075 u44 44) u64 64),(R (R Z4358 u22 22) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4614 u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1385 u31 31),(R (R Z5470 u22 22) u124 124),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R Z2178 u44 44),(R Z5858 u106 106),(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3433⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4960 u22 22) u76 76) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1519,Z5668,Z1519,Z1519⟩,⟨(R u49 Z2588 49),Z7647,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩,⟨⟨Z941,(R Z5034 u76 76),Z941,Z941⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z5757 u100 100),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,(R u128 Z2871 128),Z3875⟩,⟨⟨Z1040,(R (R (R Z5428 u22 22) u87 87) u124 124),Z1040,Z1040⟩,⟨Z1943,(R Z5800 u100 100),Z1943,Z1943⟩,(R u63 (R u45 Z3121 45) 63),(R (R Z4400 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4556 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1211 8),(R (R Z5451 u22 22) u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 Z2052 40),Z5821,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R Z4680 u106 106),(R u79 (R u71 Z341 71) 79),(R u79 (R u71 Z341 71) 79)⟩,⟨Z1419,(R (R (R Z5496 u22 22) u106 106) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z6794,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3555⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R Z4999 u76 76) u124 124),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5678 u100 100),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,Z2651,Z3763⟩,⟨⟨Z996,(R Z5052 u76 76),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5765 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2949,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5461 u22 22) u124 124),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u40 Z2061 40),(R Z5832 u124 124),(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u105 105),(R Z4724 u124 124),(R (R (R Z455 u75 75) u77 77) u105 105),(R (R (R Z455 u75 75) u77 77) u105 105)⟩,⟨Z1430,(R (R Z5533 u87 87) u100 100),Z1430,Z1430⟩,⟨(R u49 Z2505 49),Z6824,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5021 u76 76) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1565 78),Z5685,(R u78 Z1565 78),(R u78 Z1565 78)⟩,Z2787,Z3859⟩,⟨⟨Z1006,(R (R Z5387 u100 100) u124 124),Z1006,Z1006⟩,⟨Z1742,(R Z5789 u100 100),Z1742,Z1742⟩,(R u43 Z3009 43),(R Z4280 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4598 u100 100) u106 106),Z141,Z141⟩,⟨(R u90 Z1347 90),(R Z5466 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5847 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4952 u22 22) u76 76) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1450 90),(R (R Z5560 u87 87) u106 106),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u49 Z2524 49),Z7502,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨(R u90 Z920 90),(R (R (R Z5026 u76 76) u100 100) u124 124),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R u95 (R Z1620 u87 87) 95) u127 127),(R Z5726 u106 106),(R (R u95 (R Z1620 u87 87) 95) u127 127),(R (R u95 (R Z1620 u87 87) 95) u127 127)⟩,(R (R Z2835 u87 87) u127 127),Z3864⟩,⟨⟨Z1036,(R (R (R Z5422 u22 22) u87 87) u100 100),Z1036,Z1036⟩,⟨(R u40 Z1843 40),(R (R Z5796 u100 100) u106 106),(R u40 Z1843 40),(R u40 Z1843 40)⟩,(R (R Z3077 u44 44) u64 64),(R (R Z4360 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4616 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 Z1397 95),(R Z5471 u22 22),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2222 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3434⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4962 u22 22) u76 76),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1523,(R Z5673 u100 100),Z1523,Z1523⟩,(R u49 Z2591 49),Z3716⟩,⟨⟨Z959,(R Z5038 u76 76),Z959,Z959⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R Z5758 u100 100) u124 124),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,(R u128 Z2875 128),Z3878⟩,⟨⟨Z1143,(R (R Z5429 u22 22) u87 87),Z1143,Z1143⟩,⟨(R (R Z1990 u104 104) u110 110),(R (R Z5811 u100 100) u124 124),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R u109 Z3141 109),(R Z4406 u87 87)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9106 ok9106)
