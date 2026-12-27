import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s31368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 711647910256951312) (lf 10805780625) (lf 10805780625)) (node (lf 1126004372998078618) (lf 7600977402648716738632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 801734202898137130) (lf 16980353237) (lf 16980353237))) (node (node (lf 92918464454791) (lf 3424567) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716705222823) (lf 774702701878804504) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874309) (lf 950356289404665892) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1062939679261163556) (lf 7449927719) (lf 7449927719))) (node (node (lf 927820697673220230) (lf 3228021) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 61026184060943) (lf 9298167906335885885470) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300559) (lf 1099009165123027054) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 828759092486406192) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893319) (lf 1116999921515298860) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 102258876825646) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 765699907113009166) (lf 729159) (lf 729159)) (lf 2023607))) (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 927820693310390288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356211759) (lf 9150593980134220103758) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709555343520) (lf 97867272781874) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 6789194545579406164104) (lf 9150422813661565763608) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906181) (lf 950363986388828202) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 7674638259462424887334) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940559) (lf 79169334018064) (lf 14026940559) (lf 14026940559)) (node (lf 3288719405) (lf 954855485616947240) (lf 3288719405) (lf 3288719405)) (node (lf 44535523155985) (lf 738665109706276872) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315726385) (lf 8560226095687728234544) (lf 7315726385) (lf 7315726385))) (node (node (lf 101715631349897) (lf 102265520652346) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322675) (lf 1135030259721961518) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 792711603769704462) (lf 1777753) (lf 1777753)) (lf 1121531563521933496))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 927820693310537744) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592313) (lf 936823495659749384) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 1044949473497514064) (lf 1892515) (lf 1892515))) (node (node (lf 1417355) (lf 3391829) (lf 1417355) (lf 1417355)) (node (lf 8633913990596238000266) (lf 9298167903037351002136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 1098994319367241776) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 9003074048749571244070) (lf 7181262891) (lf 7181262891))) (node (node (lf 1204243) (lf 900827138058944536) (lf 1204243) (lf 1204243)) (node (lf 97318323159184) (lf 1008900880973807660) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858316945) (lf 8707628889501600137224) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306159701) (lf 8707800052675719594040) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 123156241842240) (lf 1269899) (lf 1269899)) (node (lf 66524816023577) (lf 927843783054721082) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885001) (lf 7674728318260832927758) (lf 16711885001) (lf 16711885001)) (lf 2072701))) (node (node (node (lf 10134610055) (lf 3309863) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 9150512881256066826256) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 950356288330924052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 7231889378995314442276) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204103) (lf 3342691) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611234469) (lf 9297996769550045495326) (lf 11611234469) (lf 11611234469)) (node (lf 15906480331) (lf 116012436029500) (lf 15906480331) (lf 15906480331)) (node (lf 68726792233005) (lf 936842186350624810) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220755) (lf 954870333990141982) (lf 1220755) (lf 1220755)) (node (lf 8929061901273685835922) (lf 7822320301741961707564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 1062924286098374664) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 8560172060188781084734) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777367054) (lf 1135020366734786638) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1531963) (lf 1135017065582231616) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 8707655917696434176020) (lf 1728667) (lf 1728667)) (lf 16577847487)))) (node (node (node (node (lf 548871) (lf 3227907) (lf 548871) (lf 548871)) (node (lf 303139) (lf 6862945479326081286160) (lf 303139) (lf 303139)) (node (lf 68723839311931) (lf 9150512912042392404040) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072797) (lf 882798996190953514) (lf 2072797) (lf 2072797))) (node (node (lf 110512261111943) (lf 3244349) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 9297933715856727310360) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 950352991003951142) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 8707718976887310499876) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 34637770743823) (lf 774711499179786280) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717255) (lf 7674485120582419595272) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976937) (lf 882802288551755824) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546503) (lf 109964249595950) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 113254932676654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 936836692953399310) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121131113))) (node (node (node (lf 1597587) (lf 3440913) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 1134986279256440848) (lf 15369314469) (lf 15369314469)) (node (lf 34638576148511) (lf 9298167936022699835476) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 936849888300892216) (lf 876647) (lf 876647))) (node (node (lf 1171595) (lf 3457353) (lf 1171595) (lf 1171595)) (node (lf 8560118009301034123400) (lf 954846689523925016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 1062965521945559082) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 7674674288259443916838) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114909770817679) (lf 1116982327450206224) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737416622097) (lf 7822320299542938452008) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412305) (lf 8707601867903835865096) (lf 53331750412305) (lf 53331750412305)) (node (lf 860241) (lf 8781695110963702595632) (lf 860241) (lf 860241))) (node (node (lf 6789122479188201341064) (lf 1008913531397734458) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 8707655914397899292686) (lf 5973385241) (lf 5973385241)) (lf 1121530463204868280))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 1035920284480454790) (lf 1134986279256588304) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575921) (lf 950340894765252622) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 1099005863165591656) (lf 1990851) (lf 1990851))) (node (node (lf 11611021445) (lf 3359067) (lf 11611021445) (lf 11611021445)) (node (lf 33538393350187) (lf 9297933719155262193694) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634004080183119200394) (lf 950373882530496562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 7231916403891613597738) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 1116982327987077144) (lf 12013723795) (lf 12013723795)) (node (lf 11879645328) (lf 9150404810258172526636) (lf 11879645328) (lf 11879645328)) (node (lf 123709085556937) (lf 7674638242969750470664) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724918087124272316500) (lf 936856480001851452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550660251) (lf 138549404860480) (lf 12550660251) (lf 12550660251)) (node (lf 11511308769138242289688) (lf 1135009369000771642) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 761931) (lf 8781695092272004923406) (lf 761931) (lf 761931)) (lf 68727329366077))) (node (node (node (lf 13356032135) (lf 3244331) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 9298113855443775946768) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 950373880517230612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 6789194542823244169252) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 3309929) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304007577765) (lf 954849988058808350) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513101) (lf 134154579509308) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 1098971775351881770) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295441557) (lf 1134996726899245086) (lf 14295441557) (lf 14295441557)) (node (lf 12013838485) (lf 9150503889449974857772) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 7674728314962298044424) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 8707800059272789360708) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282391) (lf 1117015863829921888) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064422427) (lf 1117004865827602496) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126020867216195738) (lf 765702107344224292) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 16510730430)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 8264898028930557345808) (lf 1351843) (lf 1351843)) (node (lf 11658900736126696767532) (lf 8265069198701746569292) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1843297) (lf 1098971778305130538) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3375425) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289445) (lf 6863008534118911098904) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 950367284655325222) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 8560226089090658467876) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 3219847) (lf 44533509398537) (lf 44533509398537)) (node (lf 61027123585063) (lf 1008898681950552104) (lf 61027123585063) (lf 61027123585063)) (node (lf 936862535504150670) (lf 765699906710355976) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 909417) (lf 1071953475719888944) (lf 909417) (lf 909417))) (node (node (lf 1253401) (lf 123158389325870) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 138546787123246) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 7674584203072756809742) (lf 1777815) (lf 1777815)) (lf 113643491687329514818043960))) (node (node (node (lf 2483101701) (lf 3195157) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9297978747454954586128) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 950350789967396872) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 114359947362364) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3457357) (lf 10403045515) (lf 10403045515)) (node (lf 90067113590792198824411146) (lf 7822320290746845429784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 950360688256548912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425576) (lf 1044926379994873894) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14026940553) (lf 1134986279256612880) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605713) (lf 9150512894450206359592) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223437) (lf 7674593206973476683784) (lf 6510223437) (lf 6510223437)) (node (lf 13577299093589848621104) (lf 8707718984583891894322) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 7969822190145161576584) (lf 109964249595968) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558569) (lf 9150485880549023481910) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 7674674275065304383502) (lf 8120901657) (lf 8120901657)) (lf 16980599027))) (node (node (node (lf 1006706695) (lf 3227941) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 8265042144118633463824) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 950360685974847502) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 747687702123823140) (lf 1876069) (lf 1876069))) (node (node (lf 13758734481) (lf 3375457) (lf 13758734481) (lf 13758734481)) (node (lf 59927477723179) (lf 1008893184392413214) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 116010825252920) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 9002803834970951778346) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074131) (lf 1135014318682636312) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289920815357227327522) (lf 9150422824656682041388) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1008921229322191048) (lf 7674647250169005228040) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905641320661) (lf 1062963868517138492) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1319061) (lf 1135017068199903304) (lf 1319061) (lf 1319061)) (node (lf 101717107875993) (lf 9298086856935755857978) (lf 101717107875993) (lf 101717107875993)) (node (lf 614427) (lf 738671706776043540) (lf 614427) (lf 614427)) (lf 139105000128748))) (node (node (node (lf 22541666230281) (lf 3522863) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 711652308303462424) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181895) (lf 116009886548010) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 8707655926492527198244) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349415) (lf 9150485867354883948574) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 1098994320709419076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 7674728333653995716650) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408773) (lf 878304193193394216) (lf 14295408773) (lf 14295408773)) (node (lf 16443187365) (lf 9150539918246993887276) (lf 16443187365) (lf 16443187365)) (node (lf 134704738771141) (lf 8560226073697495678984) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 8781695128555888640080) (lf 8121147447) (lf 8121147447))) (node (node (lf 720663361889681550) (lf 1135043458626453624) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015911276715) (lf 1117005965339246656) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389402717) (lf 1062939682751217700) (lf 8389402717) (lf 8389402717)) (lf 8389599297)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9150359758868735950864) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 936845490254381104) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 9150404799263056248856) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 950356289807319082) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 6494019617145101828134) (lf 8121032777) (lf 8121032777))) (node (node (lf 1225023082331250696) (lf 878288798419763216) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1450033) (lf 7379535391378320605224) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1044923083607834632) (lf 1712209) (lf 1712209)) (node (lf 909361) (lf 8707718983484380266544) (lf 909361) (lf 909361))) (node (node (lf 10330573028832560988168) (lf 878304194132918326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 1117005965339246638) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 8707610878401625505806) (lf 2023623) (lf 2023623)) (lf 136905641238713))) (node (node (node (lf 4630814725) (lf 3375385) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 9150422809263519252496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356260921) (lf 950360685572194312) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 936853186835775550) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532267569981440010) (lf 9150503878454858579992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 950373882396278832) (lf 1663051) (lf 1663051)) (node (lf 1117020815994978472) (lf 7674728331454972461094) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 97317584773257) (lf 837759151089598488) (lf 97317584773257) (lf 97317584773257)) (node (lf 3288670225) (lf 9298167911833444024360) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 765686707470549000) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 7674701319752812838968) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595979) (lf 112163272884288) (lf 2080595979) (lf 2080595979)) (node (lf 66524279136297) (lf 9298167919530025418806) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368537) (lf 1062927584633257998) (lf 14564368537) (lf 14564368537)) (lf 2056427))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 8265060158517142978576) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 1098994317085540366) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 6494019616045590200356) (lf 7047258149) (lf 7047258149))) (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 59927477723173) (lf 819741997895434270) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802504266) (lf 1062965522885083192) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742797) (lf 7674674290458467172394) (lf 7315742797) (lf 7315742797))) (node (node (lf 1243039678052057092) (lf 89620801388574) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12282388627) (lf 954857684640202796) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 9002839845076273135624) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662549) (lf 1071984262045827132) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 1117004870861127756) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 918844280247222336) (lf 16711622825) (lf 16711622825)) (node (lf 2056413) (lf 7674611227969055965204) (lf 2056413) (lf 2056413)) (lf 139104597410012))) (node (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 756688304577249304) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 116012436684880) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 855774093315112996) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994343) (lf 9150512888952648220702) (lf 34637904994343) (lf 34637904994343)) (node (lf 100948774286038799349235726) (lf 1062977069569114216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 8707800044979138199594) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2080563219) (lf 94568939257900) (lf 2080563219) (lf 2080563219)) (node (lf 134152768077988) (lf 9298276000423524368428) (lf 134152768077988) (lf 134152768077988)) (node (lf 8117540287063797563540) (lf 8707908112678497615880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 8781713156148537688168) (lf 16712130743) (lf 16712130743))) (node (node (lf 855771350710796430) (lf 8264825971336519286800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001528610987) (lf 1135023662652096576) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305037) (lf 936839992696242214) (lf 15101305037) (lf 15101305037)) (lf 991329))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 7822131135164449013776) (lf 15100813465) (lf 15100813465)) (node (lf 1126004372998013082) (lf 8265060189303468556360) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810645) (lf 828755800662409258) (lf 1810645) (lf 1810645))) (node (node (lf 110510650499207) (lf 3211577) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824393) (lf 774702703086764056) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 116009483075620) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1071946878650122276) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764490) (lf 3277173) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34637770743847) (lf 9298275992726942973982) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967751) (lf 6051171642093026263048) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 7010591507102250238000) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 107214866432046) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 1116994970222805038) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 792721504877281294) (lf 729111) (lf 729111)) (lf 16577781943))) (node (node (node (lf 1204363) (lf 3391755) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 954842291477266448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356211743) (lf 9298167932724164952142) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 855781796473192498) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3375433) (lf 2885804043) (lf 2885804043)) (node (lf 8560118009301034123428) (lf 900803493190172696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 950367284923760682) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 8560081975002093977638) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520417992841) (lf 107212047908880) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416622121) (lf 1008898681950699560) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465225) (lf 7231862342004387381256) (lf 5436465225) (lf 5436465225)) (node (lf 893009) (lf 8707800048277673082928) (lf 893009) (lf 893009))) (node (node (lf 119307817394313) (lf 107214866481210) (lf 119307817394313) (lf 119307817394313)) (node (lf 100617327796375) (lf 1135043453861691438) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 7010555459613533536270) (lf 6510288981) (lf 6510288981)) (lf 1121531563521802424))) (node (node (node (lf 1220741) (lf 3408159) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 954842291477413904) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592305) (lf 1044951121154342920) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 1062963872007028816) (lf 1990891) (lf 1990891))) (node (node (lf 1679499) (lf 3473749) (lf 1679499) (lf 1679499)) (node (lf 1053944578863022218) (lf 9298275989428408090648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 950360688390766642) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 6789194546121779052586) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 11879678120) (lf 1116987273641312300) (lf 11879678120) (lf 11879678120)) (node (lf 123709085573321) (lf 6789194527430081380360) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867093) (lf 936853181466918972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1532059) (lf 123158389325888) (lf 1532059) (lf 1532059)) (node (lf 66524279021593) (lf 954865381221597242) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 8560226076996030562318) (lf 14564270233) (lf 14564270233)) (lf 8389566573))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 9298086833846011674640) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 950357387842568212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 7674611236765148987428) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3178857) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 900806791725056030) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 127557509644348) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 1044928579018129450) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295408787) (lf 1008913529518686238) (lf 14295408787) (lf 14295408787)) (node (lf 12416606373) (lf 9150485875051465343020) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 7231979435594699227144) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 8560226103384309628990) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 1135020368882270286) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 927853678659469376) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 1062930883168141332) (lf 2056395) (lf 2056395)) (lf 16779231470)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 319523) (lf 756683906530738192) (lf 319523) (lf 319523)) (node (lf 68723570860077) (lf 9150593976835685220424) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 936842191719497770) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3277117) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 83567179055128) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 950356289538883622) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 7674728330355460833316) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3424633) (lf 26939175854089) (lf 26939175854089)) (node (lf 61027123585067) (lf 9150359772062875484200) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 8559928836122088685576) (lf 131405532717199) (lf 131405532717199)) (node (lf 909421) (lf 936845484885508144) (lf 909421) (lf 909421))) (node (node (lf 12282224791) (lf 112163272884270) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 116553870213166) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777875) (lf 1062937482520002574) (lf 1777875) (lf 1777875)) (lf 8121131065))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 819734301314039824) (lf 11611185285) (lf 11611185285)) (node (lf 34638576082975) (lf 9298276022413756923988) (lf 34638576082975) (lf 34638576082975)) (node (lf 942183) (lf 1062950677867495480) (lf 942183) (lf 942183))) (node (node (lf 1269899) (lf 3539273) (lf 1269899) (lf 1269899)) (node (lf 8560118009301034107016) (lf 1008889885857677336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906121) (lf 1071972721200316458) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 8707691956389057855526) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559503) (lf 1116971880478695440) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477615) (lf 9150485872852442087464) (lf 4362477615) (lf 4362477615)) (node (lf 5436465169) (lf 6494001586253917896712) (lf 5436465169) (lf 5436465169)) (node (lf 860209) (lf 8781713125362212110384) (lf 860209) (lf 860209))) (node (node (lf 7969714099905612644488) (lf 1116994973108994106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076626847213796245654) (lf 1008906378532094006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 9002803819577788989454) (lf 6510288921) (lf 6510288921)) (lf 2056315))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 7527172381168909221904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362543153) (lf 950352989393338382) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1099008062188847212) (lf 1990819) (lf 1990819))) (node (node (lf 13758505093) (lf 3391835) (lf 13758505093) (lf 13758505093)) (node (lf 59926672416811) (lf 819741997224280094) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 1044951123972915250) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 7674638261661448142890) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 12013756563) (lf 12013756563)) (node (lf 97318323159184) (lf 9297978762848117375020) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912724066449) (lf 8560081958509419560968) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724936101522781798484) (lf 1044942872669356092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10805797013) (lf 138551552344128) (lf 10805797013) (lf 10805797013)) (node (lf 12416639145) (lf 9150485882748046737466) (lf 12416639145) (lf 12416639145)) (node (lf 761883) (lf 8781713106670514438158) (lf 761883) (lf 761883)) (lf 139105067245805))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 9150593946049359642640) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1044951121959649300) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 792723698397610020) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794823) (lf 3342697) (lf 43432789794823) (lf 43432789794823)) (node (lf 15906250925) (lf 1008893184392560670) (lf 15906250925) (lf 15906250925)) (node (lf 14832738501) (lf 950373883335802942) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 7674701312056231444522) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295441557) (lf 1135014319085289502) (lf 14295441557) (lf 14295441557)) (node (lf 16443138213) (lf 9298077842039919706156) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 8560172030501967134728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549845) (lf 8781587035567761784900) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 1117015865977405536) (lf 105014166282383) (lf 105014166282383)) (node (lf 67624059232299) (lf 1135019264605519936) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 792723705108496420) (lf 1810525) (lf 1810525)) (lf 137455464202430)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 9297915697060171284496) (lf 1368227) (lf 1368227)) (node (lf 1423205656265465914) (lf 9150512914241415659596) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12986944728738600517712) (lf 801737501433020464) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3506497) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 819738699360550936) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 1044951123167608870) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8707800041680603316260) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851336) (lf 3416479) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 61026049777679) (lf 819747495453573160) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074416656526) (lf 801728703729385480) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449944145) (lf 1098975073886765104) (lf 7449944145) (lf 7449944145))) (node (node (lf 31337759285257) (lf 136352529055790) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 1117002666804314158) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 747675607495917582) (lf 1728711) (lf 1728711)) (lf 136905775554793))) (node (node (node (lf 4630585349) (lf 3227925) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 837748699823554576) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325087) (lf 950352988990685192) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 127554087092284) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532267570048622626) (lf 8265042148516679974936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262138234951729288) (lf 116010288382000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 1062940778772791334) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879587985) (lf 1135014318145765392) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 9150539916047970631720) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 8560036922513145774088) (lf 5436448785) (lf 5436448785)) (node (lf 1990771) (lf 8560172053591711318066) (lf 1990771) (lf 1990771))) (node (node (lf 7969822190145161560200) (lf 112155286831139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558553) (lf 9298059833138968330294) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 882783596854083598) (lf 15101272277) (lf 15101272277)) (lf 16980599019))) (node (node (node (lf 2617319431) (lf 3260709) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 9150485859658302554128) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 116008006680590) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 7674593222366639472676) (lf 7315726437) (lf 7315726437))) (node (node (lf 1417349) (lf 3408225) (lf 1417349) (lf 1417349)) (node (lf 33538393350181) (lf 1116979577059917854) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 950367285863284792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 7674647268860702900266) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074117) (lf 107212987285534) (lf 46730922074117) (lf 46730922074117)) (node (lf 11289920813158002606098) (lf 900814488306450476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 941365585509941392) (lf 828737102253850632) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114419) (lf 1071971067906097212) (lf 16712114419) (lf 16712114419))) (node (node (lf 1810593) (lf 1135017070347386952) (lf 1810593) (lf 1810593)) (node (lf 136901614297257) (lf 9150593969139103825978) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608356753915930) (lf 7674584206371291693076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139105000128732))) (node (node (node (lf 40133852274697) (lf 3211569) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 9150296712871999160344) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 116010289201200) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 828752495416639524) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431691) (lf 3342701) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994347) (lf 9298059819944828796958) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 1062965524495695952) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 8560172049193664806954) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237015) (lf 92369916002344) (lf 1237015) (lf 1237015)) (node (lf 16443187349) (lf 9298113870836938735660) (lf 16443187349) (lf 16443187349)) (node (lf 134705007206597) (lf 8707800026287440527368) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 9003056057440805912656) (lf 16712130803) (lf 16712130803))) (node (node (lf 855771900802187414) (lf 684626312492679184) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 105015911276699) (lf 1135020364117164096) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 765703206855852070) (lf 6241820749) (lf 6241820749)) (lf 1024097)))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1138823) (lf 1138823)) (node (lf 10773096719422698307588) (lf 9297933711458680799248) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356244535) (lf 9298167931624653324364) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013430876934635680) (lf 1044931881311469616) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 9297978751853001097240) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013061) (lf 950357389318963242) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032745) (lf 765703200144965670) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956873) (lf 107212047761424) (lf 9731956873) (lf 9731956873)) (node (lf 26941189365801) (lf 9297996775047603634216) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 6125057697579801018376) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449747505) (lf 7674728336952530599984) (lf 7449747505) (lf 7449747505))) (node (node (lf 101715631349911) (lf 107214598045750) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669479) (lf 1135020364117164078) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 6494019603950962294798) (lf 1630359) (lf 1630359)) (lf 136905641107641))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 9297996761853464100880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356260913) (lf 116007604027400) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 936856485370658884) (lf 1925351) (lf 1925351))) (node (node (lf 1187979) (lf 3457359) (lf 1187979) (lf 1187979)) (node (lf 837764100167843978) (lf 9150512885654113337368) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302231115) (lf 1044951123838697520) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 8560226090190170095654) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 878304192119652376) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362477585) (lf 9298275998224501112872) (lf 4362477585) (lf 4362477585)) (node (lf 6510223377) (lf 7231889363602151653384) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 8560145035292481929272) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 113260637044800) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136281) (lf 9298276005921082507318) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 1071934784022216718) (lf 15101272265) (lf 15101272265)) (lf 2056379))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 9150503874056812068880) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 116009215361044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 6789167521225479897124) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648376964) (lf 3539297) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 97318390292645) (lf 9150404802561591132190) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802504260) (lf 1071972722139840568) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8389501005) (lf 8707691958588081111082) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243039678253408260) (lf 107212987432990) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16308953267) (lf 1008900880973955116) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 882780298319200264) (lf 696403) (lf 696403)) (node (lf 139104933028069) (lf 1071986461069115452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960965571011592206) (lf 1135019267223158860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711622809) (lf 927851479636181056) (lf 16711622809) (lf 16711622809)) (node (lf 1810587) (lf 8707628896098669903892) (lf 1810587) (lf 1810587)) (lf 16846348527))) (node (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 7822176175558769311768) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 129756533358700) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 882795691481989156) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189316623) (lf 9298086841542593069086) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1099005866588143720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 8707908131370195288106) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691241495) (lf 94562496806956) (lf 3691241495) (lf 3691241495)) (node (lf 134152768077972) (lf 837769590141796398) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406036) (lf 8781713103371979554824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023667)) (node (node (lf 10805829785) (lf 9150269686876188377104) (lf 10805829785) (lf 10805829785)) (node (lf 138001260109995) (lf 1117015860944044096) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 1071947981517602854) (lf 16980386013) (lf 16980386013)) (lf 991297))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 9150296708473952649232) (lf 15100813457) (lf 15100813457)) (node (lf 1126002723126591642) (lf 9150503904843137646664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 93469226270762) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001325703) (lf 3277113) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289447) (lf 7379472332187444281368) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 936838888017231908) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1098968476816998436) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764486) (lf 3309941) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 25841409253391) (lf 774711497971826728) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 6124958618387998687240) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7674674293757002055728) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 10939269166) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930791) (lf 109955995140142) (lf 34638441930791) (lf 34638441930791)) (node (lf 680007) (lf 801728704132038670) (lf 680007) (lf 680007)) (lf 2039929))) (node (node (node (lf 1335435) (lf 3162383) (lf 1335435) (lf 1335435)) (node (lf 11611218085) (lf 1008885487811018768) (lf 11611218085) (lf 11611218085)) (node (lf 35738356146207) (lf 9298276019115222040654) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 101165807665208) (lf 876645) (lf 876645))) (node (node (lf 5033517067) (lf 3408201) (lf 5033517067) (lf 5033517067)) (node (lf 8560081976655523119240) (lf 918817891968090136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668971721) (lf 950373881993625642) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 8707655927592038826022) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 954852740864573456) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189333009) (lf 1116985074618204200) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523123217) (lf 7674584199774221926408) (lf 44535523123217) (lf 44535523123217)) (node (lf 892977) (lf 8781587024572645507120) (lf 892977) (lf 892977))) (node (node (lf 119309428072601) (lf 900827140340645946) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642742935) (lf 837769590544482358) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 7231916388498450808846) (lf 5973385289) (lf 5973385289)) (lf 9187586568371679461560))) (node (node (node (lf 1351813) (lf 3440927) (lf 1351813) (lf 1351813)) (node (lf 819747502366670982) (lf 1008885487811166224) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738222010417) (lf 1062965519663857672) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 1098992669026058320) (lf 1925315) (lf 1925315))) (node (node (lf 13758734475) (lf 3359063) (lf 13758734475) (lf 13758734475)) (node (lf 1417261) (lf 774706001621647390) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 116010422599730) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 792726996932493354) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 97318323159184) (lf 1135001672419229740) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858284177) (lf 792708305234821128) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306045013) (lf 1062953972912341052) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671579283) (lf 136350381572160) (lf 10671579283) (lf 10671579283)) (node (lf 11511056563710617518104) (lf 1008908577555349562) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711884953) (lf 8707800029585975410702) (lf 16711884953) (lf 16711884953)) (lf 8389566525))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 8265096187314162008080) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 950360686377500692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8560054952304818077732) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3211625) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218155) (lf 918821190502973470) (lf 15906218155) (lf 15906218155)) (node (lf 14027432133) (lf 129756532932668) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639757) (lf 1062942977796046890) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268876933) (lf 1116982328389730334) (lf 10268876933) (lf 10268876933)) (node (lf 12416606357) (lf 9298059827641410191404) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 7674701293364533772296) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 8707800055974254477374) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 1117009266760155220) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399019) (lf 954875276826345536) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 7674701299961603538964) (lf 1663131) (lf 1663131)) (lf 16779231422)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 352291) (lf 7527028265980833103888) (lf 352291) (lf 352291)) (node (lf 68723839311917) (lf 9298167929425630068808) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 1044928582776586282) (lf 778319) (lf 778319))) (node (node (lf 92918464454789) (lf 3162431) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222821) (lf 1116976278525034520) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877768) (lf 950360687585460262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 8560172045895129923620) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3449251) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049810447) (lf 9297933724652820332584) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 8707502788712033533960) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976913) (lf 1044931877553012784) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282159239) (lf 116561319460910) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 123151745286190) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 1071944681774759950) (lf 1777863) (lf 1777863)) (lf 66528306077753))) (node (node (node (lf 1089541) (lf 3522833) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 7822239221555506102288) (lf 15369347237) (lf 15369347237)) (node (lf 34638307647519) (lf 9298276029010826690656) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 104464342564924) (lf 942187) (lf 942187))) (node (node (lf 1400971) (lf 3375437) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1116976278525181976) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1098994318964588586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 855775192826740774) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10805715081) (lf 1116999919636250640) (lf 10805715081) (lf 10805715081)) (node (lf 3288719377) (lf 9298059825442386935848) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 747672308961034248) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 9003074054247129382960) (lf 7047094321) (lf 7047094321))) (node (node (lf 7969822190145161576596) (lf 1116999922454822970) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653868811560468630) (lf 1116992771199598646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 7010564466812788293646) (lf 8120901705) (lf 8120901705)) (lf 8389615675))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 7600959357463881646096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 950356287928270862) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1597603) (lf 6272640672762163413028) (lf 1597603) (lf 1597603))) (node (node (lf 1417361) (lf 3539291) (lf 1417361) (lf 1417361)) (node (lf 33538124898341) (lf 837756396002197534) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 1062965522482430002) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 8560081977201117233194) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 837764092986343468) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 8707655911099364409352) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936103172250566740) (lf 1062957271447273532) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1319067) (lf 1117002669690388552) (lf 1319067) (lf 1319067)) (node (lf 12416639129) (lf 9150503897146556252218) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 765699907515662356) (lf 680011) (lf 680011)) (lf 139104664527069))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 9298167898639304491024) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 1062965520469164052) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 7674638258362913259556) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3178861) (lf 43433863667727) (lf 43433863667727)) (node (lf 15906218149) (lf 1116979577060065310) (lf 15906218149) (lf 15906218149)) (node (lf 15906480325) (lf 1044951125180874820) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590573) (lf 8560145027595900534826) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220741) (lf 107213658374184) (lf 1220741) (lf 1220741)) (node (lf 16443138197) (lf 9150512896649229615148) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 8707745983091911983112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513108) (lf 8707908145663846449220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014032031887) (lf 1135030262339436640) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576115755) (lf 954876376337989696) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 90170691387428) (lf 6510321749) (lf 6510321749)) (lf 1024121)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 774698305040252944) (lf 1400995) (lf 1400995)) (node (lf 1423205656064114732) (lf 9150539935839179931724) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 123709890896033) (lf 96767761154096) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 7379517368183718068248) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1062965521677123622) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 9002947946860493013028) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023082331250702) (lf 3383707) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 61027123585039) (lf 9150404808059149271080) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071971074416623758) (lf 87970057519112) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449944113) (lf 7674701315354766327856) (lf 7449944113) (lf 7449944113))) (node (node (lf 10330573011789929414664) (lf 138549404860462) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 1117004865827602478) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 7010510423617259749390) (lf 2023635) (lf 2023635)) (lf 136905775456441))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 7527109330774125920272) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292319) (lf 950356287525617672) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 129753110380604) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 9150485864056349065240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 950367285326413872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 1071947978161750054) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027071633) (lf 878288798956634136) (lf 14027071633) (lf 14027071633)) (node (lf 3288702993) (lf 9298113868637915480104) (lf 3288702993) (lf 3288702993)) (node (lf 6510223433) (lf 8707610875103090622472) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 936849882932019256) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 112161125400640) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 9150503894947532996662) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 936826793187835918) (lf 14564368585) (lf 14564368585)) (lf 16980598971))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 7600977371862391160848) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 1044951121556996110) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8560036937906308562980) (lf 7852597349) (lf 7852597349))) (node (node (lf 1679493) (lf 3440993) (lf 1679493) (lf 1679493)) (node (lf 59926672416805) (lf 1134993975837835294) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249052440094493458500) (lf 950373882933149752) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9224444023324234301610) (lf 8707664936990316838954) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243006692703223812) (lf 837759151492251678) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11289920815357025861650) (lf 918828887084367916) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322190992) (lf 7674674271766769500168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139104664576213) (lf 1098992666072973372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1810581) (lf 1008918479804039244) (lf 1810581) (lf 1810581)) (node (lf 136901614297241) (lf 9298167921729048674362) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810643) (lf 6494019607249497178132) (lf 1810643) (lf 1810643)) (lf 139105000063196))) (node (node (node (lf 40134926016521) (lf 3162419) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 6715371531134182948888) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 14161281084) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 7674674287159932289060) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189349391) (lf 9150503881753393463326) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 1071972723750453328) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598572) (lf 8707746001783609655338) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080579607) (lf 1135014319756378152) (lf 2080579607) (lf 2080579607)) (node (lf 16443023509) (lf 9150593961442522431532) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 8781587002582412951560) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040055) (lf 8781713142954398154832) (lf 2040055) (lf 2040055))) (node (node (lf 855771900802187406) (lf 7526956208386795044880) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 138001528610995) (lf 1008922871206674496) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369933) (lf 792724804620124198) (lf 8389369933) (lf 8389369933)) (lf 1024065)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 10773348923201055662114) (lf 79169132544016) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244527) (lf 9298276018015710412876) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709823844512) (lf 1062946279820984368) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 837753097870065688) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 950360687853895722) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 792724797909237798) (lf 7047028777) (lf 7047028777))) (node (node (lf 10805715087) (lf 878304191582781456) (lf 10805715087) (lf 10805715087)) (node (lf 35737416622125) (lf 900812289283194920) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 6272631650169745866760) (lf 53331750412365) (lf 53331750412365)) (node (lf 893033) (lf 8560172052492199690288) (lf 893033) (lf 893033))) (node (node (lf 101715094462601) (lf 1008913531129298998) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 1117009263874179118) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 765690006005432334) (lf 2023575) (lf 2023575)) (lf 136904835801273))) (node (node (node (lf 10000343173) (lf 3473689) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 900799095143661584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592317) (lf 936823494854443016) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 1044942876427747396) (lf 1990887) (lf 1990887))) (node (node (lf 11611021451) (lf 3539279) (lf 11611021451) (lf 11611021451)) (node (lf 1053944578930204834) (lf 9150539907251877609496) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7181279307) (lf 1062965522348212272) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 8707800042780114944038) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 89620398735384) (lf 114910844559497) (lf 114910844559497)) (node (lf 91880723694654925561987088) (lf 837764092583591980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 7674611221371986198536) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056519836713138) (lf 8707718987882426777656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 113262784528448) (lf 1302683) (lf 1302683)) (node (lf 35737953443865) (lf 900822184887844922) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711950553) (lf 7674701296663068655630) (lf 16711950553) (lf 16711950553)) (lf 16846315707))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 7822347307946563190800) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 950350790772703252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 765702100633337892) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 11879686315) (lf 837756396404949022) (lf 11879686315) (lf 11879686315)) (node (lf 14027432139) (lf 1098994319904112696) (lf 14027432139) (lf 14027432139)) (node (lf 8389500973) (lf 855777391849996330) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268876947) (lf 900827138461597726) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 1116987273641459756) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 936823494652952584) (lf 1745107) (lf 1745107)) (node (lf 139104933028053) (lf 1099008059235991612) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777399830) (lf 1117005968225271886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136901614182553) (lf 1008916274136809536) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728715) (lf 792714902304587796) (lf 1728715) (lf 1728715)) (lf 16846348479))) (node (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 9150341748868272947224) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 134154579869812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 936838887815741476) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 3178869) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026184060967) (lf 9150539910550412492830) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 1071986467847127148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 9003074050948594499626) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268893331) (lf 107213926957100) (lf 10268893331) (lf 10268893331)) (node (lf 134152365310100) (lf 100059853537326) (lf 134152365310100) (lf 134152365310100)) (node (lf 9002984002601856041108) (lf 6493920524759159963662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880247)) (node (node (lf 10805829777) (lf 9297843639466133225488) (lf 10805829777) (lf 10805829777)) (node (lf 855786745484361882) (lf 1135030259721961536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843421) (lf 1098969579281874982) (lf 1843421) (lf 1843421)) (lf 8120967233))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 1008894837821472912) (lf 756683905322778640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 35738222026797) (lf 8265069196502723313736) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810637) (lf 855777398426681386) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370119) (lf 3178813) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 9150359763266782461976) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1062965521542905892) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 7674701308757696561188) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61026049810471) (lf 6862963506918730334248) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 639585917903945736) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344877774) (lf 855780690384879664) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 13086752814) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 112155286831150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 87970460172302) (lf 581655) (lf 581655)) (lf 8121147497))) (node (node (node (lf 1597579) (lf 3375377) (lf 1597579) (lf 1597579)) (node (lf 11342749829) (lf 1116971880478523408) (lf 11342749829) (lf 11342749829)) (node (lf 34638576148527) (lf 9150593983432754987092) (lf 34638576148527) (lf 34638576148527)) (node (lf 942181) (lf 882806692772347960) (lf 942181) (lf 942181))) (node (node (lf 9814001136677396004875) (lf 3424585) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 8560118005452542083208) (lf 927825091357048856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 1044951123436044330) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835899593) (lf 828753594928267302) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97317584773263) (lf 954870333050617872) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288719401) (lf 1134999473396121640) (lf 3288719401) (lf 3288719401)) (node (lf 6510223439) (lf 8560027915313891016712) (lf 6510223439) (lf 6510223439)) (node (lf 7315529777) (lf 8707908134668730171440) (lf 7315529777) (lf 7315529777))) (node (node (lf 119309428007049) (lf 927843788759089210) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 7674638246268285353998) (lf 8120901717) (lf 8120901717)) (lf 1121531562716496056))) (node (node (node (lf 1613957) (lf 3473695) (lf 1613957) (lf 1613957)) (node (lf 1035927981128999074) (lf 1116971880478670864) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362575929) (lf 1098994316682887176) (lf 4362575929) (lf 4362575929)) (node (lf 1925283) (lf 1062977066146562152) (lf 1925283) (lf 1925283))) (node (node (lf 1187973) (lf 3424599) (lf 1187973) (lf 1187973)) (node (lf 26941055131685) (lf 9150359766565317345310) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 950367285460631602) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 7010555475006696325162) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 12013707411) (lf 12013707411)) (node (lf 11879678096) (lf 819749694476828716) (lf 11879678096) (lf 11879678096)) (node (lf 123709085573265) (lf 7231916385199915925512) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936103172250681444) (lf 1071961172301299772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671579275) (lf 136352529055808) (lf 10671579275) (lf 10671579275)) (node (lf 11511308769138242404392) (lf 1116994970222854202) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9150593986187708924056) (lf 8707908115977032499214) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8389500989))) (node (node (node (lf 11208417415) (lf 3195179) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 9150539902853831098384) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 116008409333780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 8707628904894762926116) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863553039) (lf 3260777) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686309) (lf 927828389891932190) (lf 11879686309) (lf 11879686309)) (node (lf 14832771277) (lf 130856044576828) (lf 14832771277) (lf 14832771277)) (node (lf 139104127639725) (lf 1071950177185005610) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253525) (lf 1116999920575774750) (lf 1253525) (lf 1253525)) (node (lf 16443187379) (lf 8265060173910305767468) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045589) (lf 8560145008904202862600) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 8560226106682844512324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88521357582479) (lf 1117009268907638868) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064487979) (lf 1008918473160097856) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 7674728321559367811092) (lf 2056347) (lf 2056347)) (lf 16779165886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 1423172670715281452) (lf 9298276015816687157320) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778271) (lf 1062942981286101034) (lf 778271) (lf 778271))) (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121808009) (lf 1134990677302951960) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 116009617293350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 8707745998485074772004) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637770711055) (lf 92363272077352) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656582) (lf 7674512142180183867400) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449976881) (lf 1062946276330930224) (lf 7449976881) (lf 7449976881))) (node (node (lf 6715326495144419672198) (lf 123156241842222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 136347495432238) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 738668408241160206) (lf 2023641) (lf 2023641)) (lf 8121032761))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 9150404794865009737744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11732417495893935570990) (lf 950340894362599432) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 106994141370981130044981282) (lf 107762877497404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1663115) (lf 3391821) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 1134990677303099416) (lf 32438747504683) (lf 32438747504683)) (node (lf 7969930299079227113608) (lf 950357389721616432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425608) (lf 936839987327369254) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456905) (lf 1134996725959720976) (lf 11879456905) (lf 11879456905)) (node (lf 3288703017) (lf 9150503887250951602216) (lf 3288703017) (lf 3288703017)) (node (lf 44535388905489) (lf 7231871349203642138632) (lf 44535388905489) (lf 44535388905489)) (node (lf 663601) (lf 1062947375842558002) (lf 663601) (lf 663601))) (node (node (lf 7969822186296669536392) (lf 109962102112320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 1135007169977516086) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 7010591488410552565774) (lf 5973286937) (lf 5973286937)) (lf 2072827))) (node (node (node (lf 1105927) (lf 3195173) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 7822320286348798918672) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 950357387439915022) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 6494001601647080685604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (node (lf 59926403964965) (lf 86865713938462) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 1098994319501459506) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 8707655929791062081578) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 1134990677303123992) (lf 1220629) (lf 1220629)) (node (lf 11289668611578869858322) (lf 7822257251347178405932) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085524113) (lf 8781442887394336833544) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104933028083) (lf 1044949469739221052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269909) (lf 1117002671837872200) (lf 1269909) (lf 1269909)) (node (lf 16711622839) (lf 9150512904345811009594) (lf 16711622839) (lf 16711622839)) (node (lf 679963) (lf 936836693356052500) (lf 679963) (lf 679963)) (lf 1139548161054703836))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 9298275985030361579536) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 1098994317488193556) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 8560081973902582349860) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723245044522893318) (lf 3195245) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1062946280693907620) (lf 1134993975837982750) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906611405) (lf 1062965523690389572) (lf 15906611405) (lf 15906611405)) (node (lf 130307497500845) (lf 8707718980185845383210) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1745045) (lf 837761900606865448) (lf 1745045) (lf 1745045)) (node (lf 12416491669) (lf 9298086849239174463532) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 8781532959386884407304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8707908152260916215888) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 1135030264486920288) (lf 105014031999119) (lf 105014031999119)) (node (lf 67623924949035) (lf 1008919572671742016) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321741) (lf 936838893184614436) (lf 6510321741) (lf 6510321741)) (lf 8389599329)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 1423205656265465900) (lf 9298113888429124780108) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 123709622460577) (lf 882802294725836848) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 8264961083723387158552) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1098994318696153126) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 8707908128071660404772) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750792) (lf 878285499884830736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91277957943850287122169870) (lf 837761893963087912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 936836692550746120) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 909393) (lf 8560145030894435418160) (lf 909393) (lf 909393))) (node (node (lf 10330573028832560988180) (lf 138551552344110) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802505339063) (lf 1008919572671741998) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 7674593210272011567118) (lf 1728663) (lf 1728663)) (lf 136905641238745))) (node (node (node (lf 4630683653) (lf 3293461) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 7822257235954015617040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015844192414) (lf 950357387037261832) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876163) (lf 130852622024764) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3408207) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 8265060162915189489688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443753096) (lf 936845485086998576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129196200) (lf 8560145025396877279270) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14027202705) (lf 878301993096364056) (lf 14027202705) (lf 14027202705)) (node (lf 4362477609) (lf 9150593959243499175976) (lf 4362477609) (lf 4362477609)) (node (lf 53331750363153) (lf 6494019600652427411464) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 1062950674377441336) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595987) (lf 112155286855744) (lf 2080595987) (lf 2080595987)) (node (lf 31339772715033) (lf 9150593966940080570422) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 1044913185855340558) (lf 16711885013) (lf 16711885013)) (lf 2056435))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 7822338300747308433424) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1062965520066510862) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8707610890496253411364) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734469) (lf 3473761) (lf 13758734469) (lf 13758734469)) (node (lf 59927477755949) (lf 6863008537417445982238) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124497688531386436) (lf 1044951124375568440) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 828755793951522858) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 878304192522305566) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 927836086473326636) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 8707691939896383438856) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549875) (lf 1062977062656868412) (lf 16980549875) (lf 16980549875))) (node (node (lf 120957017735316) (lf 1117004868713644108) (lf 120957017735316) (lf 120957017735316)) (node (lf 12416524441) (lf 9298276008120105762874) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 765693304540315668) (lf 1810635) (lf 1810635)) (lf 1139548161054703836))) (node (node (node (lf 40134926082057) (lf 3195187) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 6862945483724127797272) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 116011631378500) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 8707691955289546227748) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060971) (lf 8265069173412979130398) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 1098994321514725456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 8560226092389193351210) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691192343) (lf 94562295316515) (lf 3691192343) (lf 3691192343)) (node (lf 101167016476820) (lf 9298167914032467279916) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406084) (lf 9002947931467330224136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 9003074071839315427408) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771900802154638) (lf 7822104113566684741648) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105015911211163) (lf 1117009263874179136) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 91270203015206) (lf 15101305045) (lf 15101305045)) (lf 8389402689)))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 900799095143514128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244511) (lf 9150539936938691559502) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709823778976) (lf 1071953479075741744) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 7379535382582227583000) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 116009885728810) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 7010555472807673069606) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456911) (lf 89619861864464) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365777) (lf 918826688061112360) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436465229) (lf 6493992579054663139336) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 8707746005082144538672) (lf 7315726417) (lf 7315726417))) (node (node (lf 101715094446217) (lf 1116999922186387510) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 1117015860944044078) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 8707628892800135020558) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1121531563521933528))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 918813493921579024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356228145) (lf 950373879711924232) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 1062957274937262148) (lf 1892547) (lf 1892547))) (node (node (lf 13758505099) (lf 3375445) (lf 13758505099) (lf 13758505099)) (node (lf 1053936882281627786) (lf 9298113859841822457880) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302214667) (lf 1071972721602969648) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 9002947947960004640806) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844690577) (lf 107212584779800) (lf 114910844690577) (lf 114910844690577)) (node (lf 97318390276241) (lf 94562295332908) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573325) (lf 8560054936911655288840) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 7674728341350577111096) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 116561319460928) (lf 1269907) (lf 1269907)) (node (lf 66524816023593) (lf 918836583665762362) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272217) (lf 8560145012202737745934) (lf 15101272217) (lf 15101272217)) (lf 16846250171))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 8265069165716397735952) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 950352989795991572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 7010528450110397169700) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204107) (lf 3260771) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577771) (lf 9150422816960100646942) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980293) (lf 116011630624828) (lf 13758980293) (lf 13758980293)) (node (lf 7315497005) (lf 882798990016872490) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268876947) (lf 918841536971112478) (lf 10268876947) (lf 10268876947)) (node (lf 16308986035) (lf 1135001672419377196) (lf 16308986035) (lf 16308986035)) (node (lf 1728707) (lf 1044909887320457224) (lf 1728707) (lf 1728707)) (node (lf 16980582645) (lf 7674728344649111994430) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399822) (lf 1117005970372755534) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116994424628641944) (lf 1117002666804314176) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2056403) (lf 7674638249566820237332) (lf 2056403) (lf 2056403)) (lf 16846282943))) (node (node (node (lf 84122371432583) (lf 3408183) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 9297915701458217795608) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 950352990869733412) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1044925280483246116) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 3195253) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 9150593953745941037086) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967755) (lf 1099008065611399276) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 801737494722134064) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 1116987276527599660) (lf 10671562903) (lf 10671562903)) (node (lf 134152767963284) (lf 1116992771199516718) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002017000365523092) (lf 747685508603494414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023655)) (node (node (lf 15100813471) (lf 711647909048991760) (lf 15100813471) (lf 15100813471)) (node (lf 1126004372998078634) (lf 1135043453861691456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832804045) (lf 792727003643379754) (lf 14832804045) (lf 14832804045)) (lf 794689))))))
set_option maxRecDepth 524288 in
private def p31368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c0278d09005605342cd81ef0a1e041a477cd5d106e35dc33b8d310416400c68782e71fee35541088c3f11de34f4022822f05220dac6b88d510cfe050c1c183e7069e21dc403885b049e3f147f748ef8d921bd415e82bf0f9a1f2c1fb8fd0906f34c41738211106e23bc6b88291202123be6ae87c505ce3fdc6aa878d0caa400c68782610cfe23bc34f847f202a1d34481880d113a405c80c501b88a2013433c8464a0330b9c7eb86730dee1b0c3888d74a02f400c68784cb202e35a4227803708bd405e38e84ed1ae540562b285691ad2402e228804d0cf2119a477c2e71fee35543c68655070a35948058d512006343c10888e5100e23bc47f874d0e8e15942b4862d1ad21144026867908d2132c6ae84ed1ae61b8c16887091a7a35d405688e787e23e4a41bcd312006343c1738ff71aaa20dc12782911ae219543c6867f202a15942b48d6908a2013433c846708fe1a7c473880d110a3f6c1e35015906e0a446b882e71fee35543c68655049e35747ed83c71106201c47f87c50e9920de17383429023204441b501384224046336900f808a08ba806c90f10c9402e10590031a1e0b9c7fb8d5502861cd41c1835310ea200c47e900b1fea35a433085690f161d22805c2e71fee35541c1820b0e6a400c687814306a621dc403885b049e0a446b884b700aa3fba804c85b200f244443b5001841e09841c19000a00b04cc68b500383a2345a800c4b7000e0d4a7ffc2491ffb006c15f4ffb8b6a3fe6301857a9137241c44d4ff7851a08447fa8d691fee004c01680491a1e0d8c1b88d511aee357410781430e6a15a40ac882f100621d41aa83e107ce0aec69e4ff7851a3fd46b48211045e0dbc1b183710c6619443398d0f1aa235dc6ae8d73028615a410787350f921d2c47e880310ea0d541f083e7057a34f27fac211009a19e41174ff386e235da7f8c2e701463fbe6848fed823e0d1a7f5c90710a13fa60938d169fc7197c01a82229fbf1b4c05c82c09fbb34246ba80b31e731b3c15f46fd8bee16cc30d46f98df218cc37e4105840a07fc10185fd0c3216342c785bb0b7a16cc0828fdf1aea1c6438587111a9235cc6b886b705363f6c6208bdf148e2bb45568fdd1e7205d406e8117104e206442081e108321fa27efc1050bfa18642de85bb040a3f7c6b886b70d06093c7c786af1aee194433586670cda35a46b98d2500721f0c104822110a62034481874d0ad207446874fdd97ee271c7ee8be89fbf1c746b9872b1f9635227eec4591ad219c42304fcb85d60d1a7e2c20d00aa0c1411d4f399a123edc0728bf0820b17f430c85b30b7a16ec10287fb0fda04147e58fc51ae21cac38e86991a9235cc79c8be09f9735d438c870b0e2235246b98d710cce1adc357829b0c7a35543c58d770eda3ce63788346820b17f430c85b30b7a16ec2c7820503fe041479c8d750e321c2c3888d491ae635c433386b70d5e0a6c31d8d550de61e2c6bb87cb0fc53ce63fd8f391f8a35c434c8a3d17b62b8c0728fdd1a113ce63f687fb1e721a646b886830d5e1ebc3358bf917d611646b441058bfa18642de85bb05be041479c86991ae23f1635b86831f1e1abc6bb86670f1635cc6aa87250536352216fc58f0b1a3f12082c5fd0c3207fc102858d0b7616f42d98fe31a123f343fd858f188230fc28585e9036a1c143f281051f963f7c20c8063065a0b7c08b81df1fcf209c7f2c91510813f8e3f687fb01ba14543828fdf020a038c5778ae30d3235c47f0cf8f0fa5041651e8a3f020a290a7efcb85170e2e2c082c69908b235c46b4866b0d5d040e081801b02093f767e681029e733ce43fd87af1fb31fb45f04f3997be1fd43d78c0e949b293429c852d1fb1293679c8fd90a3e293279cc5330a56300253ac3bf076a0f0453a43b987720f0c549444188823ce421e8f34888311042238f429fb735742238d549fb329542918a4a9faf1c746b94fd580a619fc11d4fd385520a8433686ae9fa302e42f44fcf8e7219a43b64d598f1e1e246ac4fcd8b1602c405a85e89f9717f407e81071f9308142a3861e9f8f02cc36482c285bf08140ff82df14013f1630b87e30bc6143a7e1c58b0bd13f0616483e716793efe47d88a89f7b34c46a482f11a793eee2dd854f0c351ae607a84a08d6f1ae431886b69f7315742d9859e9adf09741288d269a5f16f430e42df802216ec01085b308c6162c00d8109020601642fe801f159e2b8c5728ae90a5e11646b48d2f0a0e35bc18382fd0e1634ec6a38d6d05be06ca7dbc53f09821442250c1bd03e1124e25084930b3d3ed636787069f671b4415f4fb1880a3ebe3df87bd0c9d3e467c881f9038f071c01544b78cfe08f2258c4b70b1a12c27d6c4510aea19d42344fab88a2139433c816f08d13ea632a87890d3d3e9e36686cb0bd13e962e181ae9f4706fc0e0802a9f43244c46044d5897613527cfc4c70a2d1f762cf87dd0bd13e7623984c10a7a14427cdc4730a293e663dd87e69f2f15247cac5f90c313e4e36782c287ff06644208915107106ce15d82bf03861b4436985e8835306cc2c881a887fb0ffc2f383fc9f2306140e281f89f1f19a43574f8d8dca1bac3274f8b8dce1bb43274f89839207ca7c3c7130e1a3d5a7c2c3d7035d3e0e0de81f29f0335d46b9870f1a913dfe05580af0bd13df6106830b07ca0aca7bdc209043d) (ReplayFast.packedGroup 6 0x349416282c7058234f2804c851120e22242074fc184120b1c1584fad858634f243dc5b50b3d124e33486b287471a2410980091a4a082461f8223043619443318665049e35dc6b486b10d661e4c24983a300ce092a405c2090cb2088a3d4c06904951e860258fac88271e842c787a8801b0ad4006862e814b1b0c37a40098012104c6a480a504fe1cac6b848079a121a3c1aac0630499002681c83631aa221ec1aa8869101621e481c800908263ef44038fc086ab34c40529039052a35c433f800908263ef469e9033049e0d541f38d5c86ab083415982b10c5a0014005823b20120d5281dc20d10b2219411d8005056940e605282250012104c7de8d551aba35242229033167d40de30287d2900f0f84403480390ca200c7f9c887081d2006400800e9f83002469e84131a920d8c6ae8fc11aa100260048d55082635247f984451ab940d605682ba9fe702b481a8ff31a6140d6056887b2066104c6a48211057e1b3c6ba82fd167d3fce052827f1ae221ec2098d4904221c8446fc8ef1ae521ee11280a4801321ec367800890f7029414a8d710826352443bc7151ae9002600480a5044a0f8410882bc900b2014007483f8e7235da004c009107d21d633986f480130024403480d83d6345a403c0a504f634c4105837106de35dc687873502860d52004c0a504f634c42098d490422002417d82fd1a1235d405986cf044a0afa004c0091fe507be0f780fc8013029413d8d3110ee201c42d820b049e0a546b8867f0476015468480b3001221ec40688df10ea200c44390330422195439a862f0d760afc1718d5d1ae61f2420a5033858a104c6a482111aba0b2416b8d3d1ae640c605688eea05f1b442f4501f8aca15a46b4900f88a23f7627684688fb3113c330856908bd029610880a5058a403c05284131a9219cc6b982d71ab902966ae8fdd1aee02943ec802d009a35a40248d0f0f8a407a816c90f10e9407e2b486611aaa407c4798143107d407e39a883f86c6354240bc817107d1f662098d490fb23fde3928d7291e71d2c0ac8811902224123ecc7d91a1e02946aa8d5d1fba35dc1088673045e0b8c1b18d3d11e6354410683e70e6a050c1aa8ff710f2241c43447d9814a0dbc6aa47d18fa217643ec49ff88a211a2480c7b70e7923b634186b291931e2c3a348198d061ac240ac89d022723d448140a5882635246ae84451fba35dc022901f05c20bb469e88f31ae608343e480a51a1e0da46a883e71fee3fbc20840a59aba011480f82ed1fba35dc6b987c9045a196c1708d3d0d7a08344798c41187a24042b285690ace35a422884690996034437188ed100621947fb82b507ca0fa41f580a5014635942e98d091a2e232446581eb1032205441388430226077c4ff4901882635246ae8445008a407c176822d1fba35dc6ae8d730f92196c2098d490e423e046b886830d621e143a689012057202c4448416a03f104c6a48211045e19b43398d710e4235ca7eecd5d1fba0b8480f502980c60922813c247204b1a246b8501f9fba19dc2098d49042208bc1ba837106d6004c6878d551aa211141079025081e221c401901f10ea34c41c18836a04b08441f082ba9fbb19dc108900f11e634f410684131a9235747ee8ff710ca0dc44018d55110e11142074fdd9a7a0f9c7ee48f39a7a104c6a48fbd05ea23cc0318d0891e734f42098d4904223ef417b82490d1e35d2409c81311e5408e487885890bb202c42e48e18c5e204c470447d88a60194286868d08f9408635e82b2a03b1bcc80cc6c5202b1b1c2f44ff7858a3fda801cd3d1a923ef4179839d1ac93fde15986bd05da35ca3a4c85b096f2444433441385ce12dc13c8211201e400c68786771aee0b9c25b82791fea19b425890151fee35546b8878d0ca218c47ff8d3d204235a401b844f0422091c124804f00c634240518413202e35941ce8d5102861cd4007874920322002209c3812006343c33b8d7705ce12dc13c8ff50cda12c480a8ff71aaa35c43c686512042104c6b2839d20393ffe13c8211203e08bc31886331ffd408613c82e7042208341078d3d1aa2407c11786310c66091c1ab82bca03f004400982490c760afa80bc3e51ab9104e80182e7096e09e47fa8d69202e35dc7fb8d5504220114117866d0ce635c46b9878d0826357280ecd510e6a20dc3a488752033243c47e44139a1e15a43308d5508721f243a68901101622242095017896e09e4808c2e71fe3084433b900e91df1b2415f44b7896e357241bc143069d0c3e181830f1a7912de4778d65106e35dc25b83e31fbb0dac6a844b785ce23bc8088d3d106e35dc7ee8d3105ce3fdc6aa88ef1aca0e1441b8d770cee082c8018d0f0422004c059822f1a12093c148836b00aa35c46a884b702863fc27eec21105763ecc1b581c308010c3e188830f1fb940461738ff71aaa23bc6b28d31070a20dc6bb86770416400c687821106060f94022822f049e0a441b58d711aa219fc0a182391fe340241a74fefa01a221a477c8371aee23bc6ae8d731fde34f416886bd1a62082c8018d0f05ce3fdc6aa836b1aa2050c1c183e7069e21e440588691fe20ada7f7c8371aee19dc698900305ce3fdc6aa8211008a08bc127829106d635c46a88383015a343c6a881430cfe082c61f82bf0576191436986cf07c20fdc6ba834f10ee201c42d8239096e)) (q (ReplayFast.packedGroup 6 0x346aa834d10a2241c44484471a1e105a077c2dd1a7a028c0828d3100020b1410b80091a4a08246ae83a307d20e741a6884d121e219441282b505621afc1f08d750d1e1c1c12684f3009e03bc0ec8436869b0024692820906990fa616280091a4a08246b283e5056221a44838851043a197c1758d72874700346aa80091a4a35740828d3100020b7469e82c5042e0824127826d1ae21a248268d6508720f94158886910ca241c4878851110e0e8c208803905d635a46b984510cd61f2441f864e820b0b7469e82c5001a35540048d2504a60fa40828d090c470154182820910ce08ec3118629043a227c81d48678412216442d890f12222134433821d0c4a40ea1f4c0091a4a094c16282091aca0e146ae814b121e21341a6c21d069a086c32f8d7707d235ca815d02b10a1222e030859e820b345c09381eb020a081a399c8f5111510ee0a38217001234941b087330e7235dc6ae866308760d32401c2090cb21e3c10e83c7109e2444441400185ba34f4162800d1aaa002469282090d760bac6b98d5d0cbe00046988253043a2134487885910ca088c6b2823f1aea40ec684811f1006345a81dc0a3060a0ad2401c1eb0e06040a11fc3070d0240ea111c385047d00060068d55001234946ae82eb1ae6197c35d863b05ba34f416282092096088c10e8001049e41346b2843907ca200c15b504d842e0e74123504b9aba1aec16280091a4a0824426890f10ca412c15b83e12089412e4288907111200346aa8d5d05d635cc31d82c5042e028c6848063049a0e746b2843920930f94823c7c70821411635d80091a4a082415b83e51aca0e7462043a3858a00346aa80091a4a0824111821b0cb2094c6b883a31a61410e2fb857aa083170435687a48dc71f1c371503f8412094c1888238a06702cc15f50318cde401630487d286cb18043e9414b90b2219411f400d801234940068d7302960b646ae414b801a35cc0048d2506ce35dc331814b07c208246ae87c906ca40ca7f4c011101b203407e436580120d94692489fa01a2132006c14b113e070c006489f8f76052a006cc3f1fee0032016c8cf113d003600682eb0059343e3e086f30cde1f146bb402d842e40c4016480ba0462132016c0091a4a34f401682cd1ab900b6687802d1a7a052c1f0800d0012349410490051a62202c426890f06860d1c1279039060a3fa4684480b801a00246928209101635c414d86670dee18ec35887991aee198c111500585020d0a687d0050df10d9601a83651a1d202e004880b1a4940f61048222a00b401461f86091efd4016006900501b540ce111901f90a2241c44484149fef138427785e89f83095c698487789be17a2275c67f0d3d052e0068217001234946ae814b071b0b3416c8d3d1ae602b43648fdc8297002469283671aee198c1b28d0f006a357400682170412088c426890f10b2219443b814b06c20e041c5838d1aca34c411f8d3d08d30b7481a423f86060f9415982b10c52001411f414b801234941048663006a088c42988f5106a085c0a0814b02b200a400a8023187e15942b48d6908d23f0469e446985ba3f747ef86330da211a427585e89f8315a46b480091a4a082433180350446214448388f11f8219ac3388fd71ae13f062b48d690aca00a400a80091a4a198c234901f099635cc3e4887f8d7a1b8a43bc3671aee0d946878d5d001a21fc43b829b1f813f7616e82c090ef0d946878d5d06ce35dc43f80091a4a082433180350446214c47a890310ee3f063c48d709efb11dc015487f8e66002469282090cc600d4111843b90a623d4481843a90ef1ccc31e86350012349433186b10f0a10ee3e2874680af113c2b4845c801b35240048d25001a0944698824f071a085c1349026801b352402b800d071a085c21d88768acf21fc159443b87c2002469280631a1235742b3884d10a2243c4838865111210ec69e82f501463f0221dc0091a4a0b4c21d487f90d2241c428821c801b015c1c68d49042e0024692820905f221fc6209033058634f47be863d0e661ce412682471aee013c03182890cc634246b880a3043a3574426890f10ca209446e8fc1001a0f946ba8d65086e3eb638381d909e603ba7bec217071a0d8400e8877848a0934144868f10ee35c2620c2170c76190c126801d06c1003635f867d001930f66ba8d6511cf1afc7be487f871a1b0610b86c085f3085c17c86c18036008c126863d06c10be610b82f9049a007403183611a12190c17a8fac85f318ec34782c31aea0bdc69e40579a92085c698805705f63ef417e82f91a1235d46b280b311cd015e6a48057121e21346ae856780123494169834d06ce35da1f4c66f001234940168039006a35a468784510aea3f721a6c2090cc6087202bcd311a920ebc1a6821700123494104885910ca0d941b38d0f1aba35dc169903d207e34f481c83eb07ca0fa47fb87c50012349410480350436214c47a89030cc6310461e9041056a18a431686c1047208ec3a3874b00ae1dc42b383870ba621fc48988caa083002469286630412001411d862b0cfe1d2c6b885690cce35a4023901e9fef3fdc6a4503fa07e1b3c7c0c6c91f0140fe05682c2a07b002469282091a920b4c68780350436214448388891a620f8481c843b1a7940e6432885905660ac43148005047510ee1f083f11aca10ec20750338012) (ReplayFast.packedGroup 6 0x85c10482fb0c46015469e823b0d0235d40568f92820b02dc18a80ef10a623d4481884d121e21940008d49001a355410b80091a4a08240828d65073a0be462086c105e60b0c6848d3d01460e8c15a8d750c4a18b435e868f1ae60934123801d00d20aac38383610cce144439c84c11aee1bcc3e088c885e7018c0a582ab048904166ae82b91a7a00046a480b705e60e0417c831501de21344878865001a085c0048d2504120f9408282b10556028c0a58d08862b00046a480091a4a0b4c6ae430f8d9202b417282c085e700046a482b91a7a0bcc0068d55087e002469282c701de2134487888d202e10ba15cc0ad016e000410b8f931f020b0a05bc00d1aaa002469280011a920f8405b8d65087e3574169900901dd0ace1c28681207d052e344835481df00346aa80091a4a00046a48265069902de1f0800d1aaa002469280011a92099410483f107ea0fcc69e82c7069a21344878865016e35d417b86bf056502de0068d55001234946ae80011a9234f4163844504ca0d34428890711121044426890f10ca30fc05b86bb0d7a35cc7fb8d0e816f00046a480091a4a34f4163821704120adc15980a31f7a400c40340a1816e17a2000c217061e000415c8d5c8003085c000830f206a34f46ae80a1023e00041a340a1814235cc1f4830f069a213448788650296000410b80091a4a082468480a30c4634c41ce9045074635d4347824d0e0e007403483610a2218d427086f681430fa41a6884d121e21940a582170012349410486bd01de006c05080a9071a0ad2077c001062a052c21c86bd07d20c3c1a6884d121e21940a582170012349410480a30c460ad4698830d073a03bc6ba8d710d1e093400e843a862b1af40048d250cbe0fa41a68851120e23c42b3430f87d2052c00080091a4a08241f083f11a7a3574166834d109a2144487890710ca23c41878d730cbe1af415b80a10146342418a856789961b8a187c14b07e234f40048d251aba0b341f083e9069a2134487886507e60fd40008209187e3fdc18782b10142028c21cc3151a110fa60a5800d1aaa0024692825304da34c40778d70861f30fc0a583f507e63fdc1f88d3d0002085c187801b01520e36684830d060a35d4698868f073a0932187c3151a120c3418786c31ae90c5608f8fe901b50c3e37c8309a0621bda11fc66f0fa5052e0a580091a4a35741668d3d0296000410b80091a4a02b46ae82d911bd052e6b28001001a355410b80091a4a08fc0a58d5d08722d1c584838504da409c698414b86ae052a11fc14b07c23594000821700123494104824f047e34f41848d31061e0fa481c4309849e0a140048d251ae2196411f8d3d029600041ab83e11aca085c0048d2504120c24126868f1aea1afc1858566861335940068d5500c634241848b3f0872357211fc14b1aca00040068d55042e0fec6ae843906ae2d1c1c28d31167e08fc6ba87eb062a1a441c6423f8d1e1b3c7fe824c8297359411f8d5d049e085c15c834d109a243c432800d1aaa10e4004814b054e35c40008d2510ce35cc4128d3d07ca239c59e8d7506121a3c6848063049a0e044014867849e085c15c834d10a2241c444800d1aaa10e443390491a79219e0a58d710002085c15e86cf0e1235d241fc6c51fed209636482bc8297093c1428d311aba085c000830f001a35541c280091a4a082415c834d109a243c42c814b047234f43408d750d9e0af211fcd65000200346aa821700123494412825304da08fc6988d711a7a13cc68483091aba0ae41f28b3c904b35940008217104a34f46ae82b907ca2c1a412c001042e40d21f4c90f109a0d3211fc001001a355410b8009047e34921c6c3551a1108fe12982bd1a6218ec11f42b980120e34692423f8576006c12440ef842e0e743448285048d000600082dd1a790006000800d00120b146988d551a4a094c6ae834d1fb621444838889058a0bac6b987c7082d008e35f823e800300346aa80091a4a357416282170412008c000826d1ae21a24279904d1a123594051830908720f941588865121e221c20882eb0f8e35ca000c00103220b141a6884d109e243c4888865110603bc082c21700123494104883f048e0074031863d0d1e0d846848d7507c2028c35f830d0571008e0048d251aba0b14104824f067e0d34426890f10ca041434780231aea34241d1c6bf061a028c15a4105800206446ae824f058a0024692834d109e244444180ef109a243c4128865050a35c410b8209049a0074027806300d2342405181051aca0fa41868d7508760f8415b86bb0d7a1c1c6b9851109820e8a21dc00d0012085c1b0873906fe356421d43e981460024692820905620ad41f086bb0d7e10dc7d68d74820b028c20c830907d103be0068d5507020e741e284391ac9000610b81051a6200042798d7100c603bc16e8d3d058a00346aa80091a4a357441f833f004609341c0839d1aca10e4401402380c620fc077834d109a243c432863d04861a3c6ba86bf11ce359443380231019219e10b80091a4a08241b083e1056e0284406483f81de0d34426890f10ca085c12482450d1e0e7461e44f38d120a1481440ef801a355410b80091a4a093c1369025049100060828d3100020b7469e82171a1203bc184830d1aca35d41ce868f209a0934127828500d21c1c6b88511098235747eb83a3858a))) (q (q (ReplayFast.packedGroup 6 0x2212411c8f5106918be487862e9003243c400462f91ba18ba2e9c8cd0ba5202646585d28b13231c2c440a79046029a007c809001d3f1e33f823d841608f27d9c17b03bb183c0ee46138b56182e305861283e706f40fd817f03e53e5e2e290688fb300dc3ec414b8426052a1d1c20d07453e4e10a90329aa3084c81442f9842a0be26a7c2151f8d349610a8fb2950b08547c9446188a21182233c45108cd1cf62b0873c829b158c0a6422f842208ba125c21304950936109824c8577085415d424984260922123c213048d091610982448aff15742bf45798aba15e22bec55d0af9132622a84c888c71144231446588a21192161c21505850af610a82bc8583085416042bf842a0afa48ac0091a4924060008d5086c3085c1b048b58f5e4142454c77b12010c3e10a830e89e7084c2794841842a3f7a41dc2db1ffd1a6e2dd8f96835700ac0ae817d035515de8498a830aee2d742d888670fda1a6c5af87af107628541a580710672426c2fe85bb0c3a18640ff8ac502ea210241dc5fd040a3eec478861f16a6163c2d985190a8e153403b87e316b22d5c5aa86ff08b2183423684bb09ee41942474577950617f42de861d03fe2b140ba886711e22854038861906960ce44208b53013a1a746a58577075e0edc5a3906b0ef21e8c33486b30c761a0c37a8d4f0e1635322bbc8670bfa16f44788a1506722a0c038834b0c3218740ff8ac502ea210404e8c3516a61a746a585af0a324254542883b107a1e6448688fb105222a408b848f01ca115c5ab85770a7e4172420c60f0a323e5c2a18b5516ae12ec0728117104e245442088b503b6078427d81bb08321bfc7cc8b4ca137027435b8d4aa12b07fc84a8198a1331a5c20950978eea1e9a84ac175158915ee2db86030aba05bc2bd5093a10e2d6c46f87f316bd42460678b54a11f0614250508d83b6174427c508b88e6151425a457b8eca15ea6aac177062b16ac30581991aaa0c5246fc6090ebe237a844c03b0129421e8408b5aa10b05dc1c444398efe10e2841c7af02094116301855d02de4112840c7f916b941fe584816102da41f605d802aa0f711cc2cf44998932167a83cc5691981159e2b388aea0ef1894244507581e203d401550738f3e1f3c34b86d70e6141c6307817503b941be6878198a0db1ecc3d8864e914f243445348498c9e0fa43b9879e8f5321243d4844c90f3241c43c506b8ef21d7c1e787a2a0d31de41ea87a6a0cf1e0421b4fd78b723f5a082c4350209419682a88a28197032c015456d8ab615b2831d055104d41863bc83d50f45417e3ba87a2a0bb2d5422c8b58a0b30de482c837a901f003c467880e9faf1dac7eb505b80e2066282cc049045d22567df883c905b225441650579a1e20a282ac9151169350e3da875f0fa52a16433809d1a8601c403a8a8491df085447748f991f623e2829c5910b3a1e8a828c7750fc93f5e2ae86011fad413e30287d490e32254438486f91f621ba0b8c55d1fad058e0b88162a09b07240fc504b898217a2824c7811ff941163b5857aa087060c1e68167035940fe28381028117022c03f802a9ff715747fd50398ab611642b5487d922a21f281ac5bf0c39409e0b3902583862c22462c915118a162280bc77b0efe193a804c7d30faa1b0c33786f69ff315747fc50038b761862585c167161318240eb48bb91f622ea433c86716161fec5844ffd8f5e1f927f4c07303310d963b583649f1310cc7c44fd782d615ea7dec5610bd13eb634486b29f033dfc0154f3980e606526bac4591c7535662ae9042909722544254881921a22026aac8d51a1f243441d4c418eee1dcc327416382c600aa61fc6090f6a1f4a433c867161130f60f985e70fc9201e30581bb0c26234448a81750856201a406c80d10812cf63dc87b70c9d24062b08900961b0c347884b078f7610cc3f54b058aba17fc2bd496d8aba15ea481c6670de9220e2ae857690cf219c44187f5200a2c32441c7af110523c6102861c91cf1b0c00648df8f5e1f4a46cc1750dc5027e23b859e813b0274008809e91931ebc460c5fb0fa5224e34188918cce1aca446c697075e1e9a441c7f51619219e3af8b0d0fea2c22432c7530ec6193a42cc6090fa921462e281ac901b245446848079082077235cc1890d71200e10185fd03ad1ea646c8892844703c4063802a82cb10c4111415d82ca0574015475b8bfa34ba371c60f083e06ec0ee46c18bfa187233dc48f0c4b23042b3c913114910fe4608913108510ee2de838c88731a0c3f1442f81ca045a208c55d0ec23e9c32743e98e9e1d6c327438d8bf618721aac841122a22421a6c7650b6e1e8a18ac5ab0c25087e01c821e85f302b479c42b98d261a442cf42238f7604163c087e481df084c34987a8816f199c35840238f3219a4358400d8cce1bda000c009001a0414698831501de2134487886510b235546928209057234f40008d6504463572000c1051a620c54077884d121e00346aa80091a4a00046a48265057234f40118d7505423ef44b68b0510b2085c10482ef0d8602dc11d867b0cfe35c43f086670c9e1ac435987390b821e8a05bc0b71a1200346aa80091a4a00046a48265020a0c5415c8fbd01de112c054884f122221cc19e8109009e2032179c043005502de0828d31016e0c54077884d121e21640068d55001234940008d4904ca) (ReplayFast.packedGroup 6 0x1a5c247835911561cfc40b87a3075e425247dc62512f214640008a151506152429f8b5316ae01cc2d7846d218e2d7434c848d11463f9482a88fb03fe2b12863c97903fe18944bc854916a614fc5ab846d150616bc0008a1500e603ac28c8ac502ea039485b88a71a1e123484a8697075e43163af841281d72d7c07590b8a187016404b48fb82ea039447d40eb92f207fc07550c1886622363dd87e481d743045af862512f22b144468b570a7e2d5437c86db0bea1dd486180ea81d3070c3dd80e8a1872d545418b530b5e000450a80730c4a185c28c85770aca11643be86970d520d64230873f1ada0a7c3d1488d950605d48608b530b5e000450a80730c4a25e430b851908da039485b8775114e343c246888d033143065af90b9217f15dc356862512f2185c840c77512f941a63f287e308321bfc0f084fb1f5722ec423409f80c2027a4bec3d90f4d25e63128001040e06f448586092102155c2ac84c11f562d744bc858b0f5e17a24bcc6090aee25e44be90690ebe104c3d186a30d52165483685e8a1771f543e985e90cde1b1c37b508192162d6c85d9080a17b1ecc3e886710ded42ee2bb86ad0ebe41a420950b589d2036a3bed0690f4d0d6e3be835b0e7918965419093216a17ec8438b5d0b62000450a862516aa14cc7ff861916b216ec2f98b5300e61a6422c8359091e1e2c85d88aa967f3dfc06d46259506424c0ff8ac502ea42d42fd8001142a1a6c30c8b530b1e1ebc31280730a721f9420c81e1108e20ac08b832d167d42ee40b9094a16b2d7c85a90b98fda2d72312c0e3167d0d6624786250ad5061e0c38358a16f211445c88faa16b424c859c5fd210d42c62c3848aa15f00ec06d801b012d42b62da9044a1573e9c28584c8a15311cc28850a7a0da1f4a84ec17707760662845c46d09f141de33786f4a077130c2f440018002146483b909d214a41dc00090a716aa14b45a9851f16ae15dc2dd809121161ab481d4907831a241a853d077000214642fc861f213b081483b50878b7a186283bd08716b615dc00085350a4e2d4c5ab8e4581221704356908a916311642b684d309ab22c446140e98fc613fc2f4400181d2424c7228a8300021352835c5f308b241dc2b648a582de1db226ac54f16a62d7434c854716ae153481d8b5316aa13545ac88a18b660e3226ac46d0b5e17cc22c8489114a228426a503ba0762d722b3c4890ace134a722d0931b9f16f4478c5fd11e135d681481dc9aab061401547a18b221282074c00101d21bf45ac8d751b9e42845ae8d550bf617e45af8b550e8639143d08e3b08b23f8e5a985bb0c413556000861f01d335540008dcf01d242726aac0e916b22a0c83580010aee25e44be814f0326345c040808d01223f8c1dd8b471f4635542c880bb00560d661ac814c9fc715dc0008a8320d6064c0a78d17012202340748b5916ba16dc6aac6030af225b406781958cea1192074cb5b150616ac6ba80e920d617b430588d31f423f8a074cb5b16ba03a46ba85ed150616ac83583af000215dc68b860b0122234c46a8b531f42229c687856f032a1cfc2c38d5481d32d745ad85ed150616ac305857700da03a46bac56520d600042bb8a830326345c046809116a6033c6ba50a58bf6187a851c70109f935d65aa84631ae942862de8620a0d70004835909f8bfa187a84ec16f16b1426e2e884f8a0d72d6c8359080a13306140a650918d1e0932846cfa70e0d03a64698fa10ada03a4848506b800215dc1ec8e28a0d30f642bb505d8f5e1f9a81dc7ed16bd40ce7f5821aa053106482450038bf6400a810c66b08c93ffe2fb85b30c313f8e3c5856e9fbf1ebc3f14fdd897613da7eac36904fe0eaa000c00116ba08147d5c7f916b535be2cc87a69aab426424640e988ae11645a986ad0961000609a8000801319ac230400181d215ec541820516b616ac0fe8ac502ea2d642f68613062a23541d78d0f032a053c096800100120dda075c57b16b103a61028b5b03fa2b142bd8a830b5615dc5ac85ed0c2623444698fe520aa3e840748b53019e2d5422c856d0ad6053c0c9873f07b23cfc80d837e81d301b45418175021215dc127897b12ee11fc2e086ad211612d42588b5708d6115c47d856d01d203ac017815100f6201440e49138bee1872488c3b71aa9243e02f859e921b19bc338879f0b3212b2485cb5f0fe62d6a483c187005523fe28f86db0ea3134c27b9055115910463a8841091f7183484648f58d861bda0d9c2150365201e2d5880691d701147d5421f8cca087a412c2151049237610a8fdc877f082c81d43b9877e0ee241bc25b1add083e1078836919f098c7ea48cd841a4082465c2091fc5077e30781de846f082c11b4353841e0d4a1a8c20f06a10d3e107834e8477082c11d4239841608e215ac20d05690ac610682b0856f083415b445b889e116a22ec44f08b9117e227845e843b082410e44f98c1a13e22b7c55b0add15ae2ad856a83c7183c0f141db8c1e076a0f0c60f03c113f630684fc89ef183427b44fb8c1a13ea110c2090441086e104821a801f241c0074833920e20ca402c9111009231e48888fe9133244444c4831922220c2427c911109d22c647d88b0905723ec4154589921a1622457c90d121520264898808814f244c05348a1922622ba447c88f11d5221644788a0903f233c40f483591ea)) (q (ReplayFast.packedGroup 6 0x454e28f85231805300629385351801454636186f28ebb16dc300875d1105453e251866b0082119a7dfc5a51f7d4536333866f0f3d20362c085870c1620340ee514b815a0b0a8a4c6a90f49451e020866b094611928a2c6c90ce60b8c37b4e4f82d215e2695c47f0d5d347e33886750fa1346e68f826904ba09d468d4d1f9a3e09bc12b8d2a9a3f393c68f5143a2863b8c73f82c71e19450e8a182c905a639928a1ce6f059a3b328a0c6050dd61f5289fc257043944f608f81370a21079612b825d1cd502c60f280b0974f2e9c5d440b1816203f289dc7af10b144e600f8021202d44de339822e92ef168c4bb5135905a236a87dc5a321f544ce29f8618a26343c4358512f8d9e0af2727c2631c9d2e9e3fc8ba696a71a3c5a949f58a7614c44fa512d895a0a7c257512b89f6172430551298fce1fa43bf8b3ca24f18cc38350cd8c06220a2e6c8471176211430785cc912b16c434c80730332225424745cd81ca11b42c485cd09f1131e263802aa0eb05340154dfb85f637ea0e3c043008e15e20c2c185038d0e1e866838683ef199c15241c7a0ea06140fb81f50312071a892c0a90201088e0de86b9030a088c0fa506b8a6e41aa891c1bd0c0e075a709ce131c2a0f9c6ff5121839207d207bc47b01ee144283ec0c720f942662df845a838b071484c4185830a3e0a88fc1bd03ad4476302911b8de21f5288cc81f11d1445e2838554a22b12ec27d4d5583123552887c5f9221d444e01d90c28913229c3c48488a22316ec2a78620a21f153430f510d8c861bda82dd05b03c5442e0e181d69f7f17cc22c8fbea2131ee43f55107858e0b541698ee4a20b0b341678f0ea0d701cc18a48b18be612ec835871d1161440e0bd817714e51a1e34386850b3d43c633490f08adb11642b651018f6a1f5487f84048563028c17a82b0a1ff0b9447744b7896e21ca87ec1c3217943ee40690e2a1f312ec0769068a1ef004c04b50f580e2045a879c0b3005543c633387d0a1df1ebc3ba87d30fc6181447a50ed865a045a875c6ad0ab121d63648874a0b73eac27e43c38786416a874c0ad057d439e3048d42a1cb11542f450e38bda182a870c6a320d9437e3548412a1bb0cb40718116a1b71a0c59e50d98b3a07e286bc6830cd2193a86ac42d21a7038c0f050d1967a1f8a867c42b03bd43361f38316a1971a94355864ea1931ebc80250c78cde42fe361864ea17b1eec200481781ca205c27d50b98d5a1e9a849c6ad10cd419607281daa053181c2f44fe39136116a41fc4c30c0e13c40e6883e9fbb01c44884857a07a16fe44288568003424c00085bf0d82000410190929f9f1c14381864e9f671f8c3f286ff08323ecc27e4fbf8ad6135426d4fb3917a212c0ef49139226076a6fcc67508c135d63dd87ea950711cc2874085810a06045414b5f8ee61cf25aec04708c52d6e2ce81ac96b3011c33a846696af11b47ee4b5581ee00aa5a9c06304992d363d78b478eea1f8a2cdc58d0b3606ba562c6a90c9d2a0e2e283dd035d285633c89fe92f739046fc82571bdd25e61bb8fcf06fd235e45d88d692ef15bc7d088d30c15244e2c384f88a3b14747ee490b8cd623ee02389fe915710a40dd8fb2835706040d548a18b2a17a240bc5d103b51856239855489ef16cc489406f80ba0a8a000c615000201bc54185ab0b622d6c21d8b5c8003424c000806f11421852000cb5900de1854849843b16ba23ec5a986991506000450a8073102e182427b85e711562d5422c85f306b21cfc3e948ab950613dc0de8ac502ea179c0da806f0c2a424c21d8b5d11f62d4c34c8001142a01cc40b86091216163c30f853f0fca2d5c20c846d03ba12347df884689ef01bc30a909308762d7447d8b530d322a0c0008a1500e6205c30488ab0cf62d54485858b0b1e187c29f87af0fc62d5c2f486ff08da12e4246906509ed19ee22c85f30cf615b2485c06f071a185247dc06f0c2a182423748ab8c2a01bc0a78b089147011c23248178a3201bc0008a150a7614e47f18b5a900b343c85b478381f612823bec0a901b51dbe2e090968c4b0f64209461596be185485c457788da03942bb90b68c2b01bc3ad890a8aef229c246446f8b7618721f7c37303ad0e262c38198832f090c3c1869481d71ebc3ea40a78082025a037c06f16b203ac31289790c2e4112037c97903fe35d42ca88fb16aa2a0c3be8b5d0b6203ac31289790c2a14640008a15158a05d484a8b4d037601bc5ab854316a601cc22c8699091e228c4558fe5102e077484e9029168d01be56289790c4a185407588fb1aea16540009095169a06ec54181750c1e1dbc5aa85f30ab61df45ae85b10a3228542bb824f12f625dc25d80e503b6210c42288471012343c440858911761eac237847109f61bfc38087810fce2d1c20c83bb213a0e241c3819700de08ec0a183ef10b6029c4024d7592f207fc47d8b550be62a0c3be8b5d0b6203ac31289790a32000450a8ac502ea42f45ab854316a601cc22c8699091e0d6445188ab0e7e3f9440b8c3f213a2d345a381bb1ae942f65aa85f30ab612ec07290bd169a1ed483450bd8c1e06ec0ed8843101242ee3d590688efb23ec075862512f2185c30a877d16b21d7444190bd0fa51df647d8b5512f217cc85f8b5308b21dd43be509583861ed485d477d9506000450a80730b52189430b85190efa) (ReplayFast.packedGroup 6 0x452402c46d100949e68369278a52f03044835295879610da949c7ab0fcd136629986df09b14a467f381149c8338ec0048e40a51f0b7c30c45858c1e1612946c7810fc5161625d80e50a4248640ed85852517202442152898a861862943c32114393f467e881b2a50b199c3574b1186560cdc5885283901e2182940c0cd05f149fe3b386ed0fad49f628f80ed243949ee28f80ed03c63eac90e52798faa1f4c3aa8f8aa4ef024425a52759176230a939c2b90495492e318924aa4e318e432086aea4df18dc31f86aea4db0a840a582aaa4d702a49335269851e4042933c05901f9499653d807513ed498e0268a14a4c3347c230525f887244c282bd057022d49761978e1ca0ff006c0e0907ea4b718cc31d86b0a4b312a435b5257815203f292ac6390c8e1bda929c06f01120aaa122c245048e019c15c510d81720b0a26dc6352219135e26b85c909b5494615582a10d123e3a810c49d2041493e0e187bb0805493633386af249718ec37943a98b1e16441d4524988ee0224259524780b20252922c2ed0df148ee31986430ed923ee33a88faa46748ec91943a182ea41921cfc3a1073e167a921c60306e215fa920c7810fd148fe17586f89083210405685e9247b1ee4160523b8c6a190c379523988ee12d25aac0ad01b503ce0798b54a46f180c2bfcffb0afd48d67f290d4a46719bc3b652318c0617a243dc47310f52ece072906880df01bc1554a31976601cc518406f80de025a0c3c1bf030d434e2f187e283eb05d48694145837a3e0c0fa80a9028918562598615096148be0728fb2a45b42b480784b0a4570a0c02e8098a453144c28b84730ab14426337915122121bca913c7bb1fa2100a2bfd01b0afd48961088376a447038c0ef52219f4641fa90fc3370676284a540c32b06662a0290ec7012229486e008801301f9486625d80e503b63eac27c5217866e0ccc43345798bfa16cc2bc50458b664112798ce71220a3b3a76aced51dde3cc41f38f449dab485c77283e31da9485e1f683e51e5d4856229855f0b3d03262ae86010f5e3dfa05ec0bd019200aa901ce4f0b72065490141ab8b2206aa5adc58f16b5484e10b8213075548467848f130ad23772907c4b5095e19ac4ff520d80b200ec04c520b98a2167a52fc5330a62147c52f52098ab617cc40452078a5a1a6433d520592d225ac015520382d23fe2179cb0902c20bca8cbc603038642a60b781d692db151485445b18bfa16cc0b7896c8adb17cc2b641458312051401543c38b620f0a33dc5a50cf52436333890c8f2316c43c8413d827a465a8a9c52722a525de2f68976a27f196489f5105858e441286ac17b21a942762d8909c9f9317f47e445758cea15d2900c683016d44ce2fc9132a2ab019c8aa51ff81660aea8fec5bd20bd087e104821e88d308542344fbb8bfa3eea8e5c5b3239540d61019034a10f17ec84346b983fa1ae28fdc35f1151131e28a851308f6131a855c1bd03f6075a43dc55d10f502d62f480b521553eee1028fba8ea312ec3a848ff897617d447f47918ee20eec3c850ed80e643b28fcc4510c0615e60b78578a3ef47dc3fb87ef138d47de4e587fd13e147d62af84530b8a1dd42cf51f38ebe1f428f8cef91e460b247a84e4f8c06393a737c5b30bee220a72ac45108a618fc31b85bb0a9e12b425780910d6134ce7b78f210e1e3dc268dc28f045d20de68d8e6f106e39541338d32a3df114422985c309650fde1fb85e8a3db14bc7df51df8f02477a8edc60908aa157c8ed4db39e1236cc17a8ede9c9f16e472751eb8f5e11542af860923d306f42f44e6f9a36352c73782551d45475e32791d123ae1fcc3ff89cb11be271a82cc29120b1479e1489012a3cb1ebc1b251e38c0615e28f0c5c50abe114c3bc91df8306167a87dd0fb03b9477630491db8f6a070c2f451d9a1fe10128ebc64f23a227ac4e187f511be27ba8eac17f0b3d474e3af85c507b6417a8e8c7fb0ff2270a8e7c9b908b226fa46ec0ad11b947368a886f30d8a1f8a8e5c5f70af115d62ba8466958b1a8c56251c98d061b2c32750358bfa40d28e3c0110036036a807c0470ce2403a8e2cb2516421d0c5934b9781ca2e5a8e1c68904f219b41178011049147063678f9295f7039c57d50ff815a43fa8dfc217042a10128dec73d0c9d1b5636a864e919f082c46751bb80ba025289bc045226d46e6319822ea36f467411051b5815a0aea8d9c045045d46c6035802aa35f049c08151ad872646ae3448246a353202c11b5071837641c28d3c66d052e469601f822ea347215440f8078a34320c440e519f80f6467640f8854a33718ec37b519986e21f4a8cbc29d069546562548098a3271a2412546278c4e0d4a8c8c05d0495463e35e82b49fdf3fbc20a518d8d1e091a8c5cb8901ca28728c4c05d0491461e02e8244a30b01748c1c68904914606028807aa2ff202c8b4517d8cc645ee39a8746a2f3221c3e28414a2ef2c9c3f98b22a2eb014c8b2517380ba1a3c124517188860cf28b7c053047945b60848102a2d704c42aa516980aa0c4c8b2516780ba00aa8b2c68104751ba6374864ea2c72344871c5a321c545864478862896f028c17a84b70679457e3478d50a2bb227c15a515b8b8a1e9a04dc5c10b8a026a8acc0311ef5455e24f901a896f12dc15a51558b3a1f8c3f2868f074a0932600c5311801)))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c87c8a5ca07740ec327535ba6f2299c9bd81ff037a17f450b838d0b16163c2c8935b09414dee3f88a68a5db17f49764f83886a3e0a9bcc5fd0b7a4bb60ff861ca3d305fc0b383db10a13e0e0c58f82a23706f47fb46858fa6104c3d1868520d9366e37891f2942f18243d7911b142e288c9bc8a37055e47a48978a43063a4bb453383470ffe2994843843b0a7e07fc52e8103140603b46cd5379a5da439c53352ed8ff6290a8f4c7af124a249c30492ed1fbd43663d786091fbe1f9c2ca878123d210da435d0d90fd5203e407886a9a8717ec6a153778b7a1dd43cf4f858b2e162c7c252658ec6199c20940d7818a035c01547e98eea1fa2527c6891aa11b562af85610bba177c36a48158cc22052507d265141e01dc0388a4ea4cb499455853758cd6119a9b9c4cf0906116a9b0c49d08c145fe80688cc9c3f0b1437b48158ad2015c40a874c91e71cd40a188f2873316441cc806687db1af471683e307da3812703c2d911951af61f183e71c0d03be35e82b680cf03bc12580670b3d37ee33686b093df47dc4e189ef0fe227aa6c6c4a326c1360e6c18d8d173e1fc45c64d8d8fee1fbc5c74d8397462e843fe8b90944345fc11044f5821e13d45104d7f9afe387c6fd8d8c9aff35fc18083131be935fe6c182fd1afd4dc65ee852517dd4dbe00d801301314db600d801301294dae0d384ab0139055e0a1815686a71cd41a953698cc600d4110519d8066467403d462b870618aa9b3c2530441001611d800505694d962f381f8a6c703b40bd81e0a6c319ac35a4fe98b5e3fa29afc05922494d760fe84a0a533039489592989023050c2b4873502ae20443a5445f82ae4bec22f535b8f5e02d43f15359828605529abd3530c2a15629aac0270032036a9a9c5c10b7a1562262c4c50a2d4d4619c8337143946768ce821ea69f02cc1615135a26a04529a6c2ab05460174126462ba04640b48b7862b06a54d2e10284f6828b07440a253498cae233c22d889910b54d1e14c81a101294d166f682c71c09489e3dd92268b07160c2c3848ca68707243dd8b072382100a0b8c5b902e142a630190a8a68331e42f4533f8bfa186299ec50f0a2611ec07e533b8b8a1e8a99cc05505f608ea368c6d105794cde30493358f6a1f52999d0551fca244a876c53921d94bae29b92eaa6631e043f5532f82ca1e0416186d10fc53e0e0ff8f82a65b1eec3f1532b890a116a994c3f115091b4e36982be83bf06ec20f81dea64f1fcc5c853258fe62eba991c1830ef20f5490952f38d4e1a8459e512ba0aa3f949794581908e44ac45d858109f9205e0728fe520aa426c20c87e90dfe205a990c01f004a03f290ec51f243924362e0890c8adb16942b6520d82364832886c6d32219225629c88949163148c45850958c124252111c1fd0445173629285cc9fab0a547ea43598b4a0d62954c0df255135be2c68d6ea63f1ffc523531d8ffe2fc2965c0e501c62e625bfc423084a2dfa8b1c5292632458a27dc0e5259613ea98dc28506914c66294909aa62f1ffc5fc53158ffe2fca46bc0ed11ad4c4e3bb87a696532b141554a0f941e01cc59453118e061c141f4530381da4c0a987c7f317fd48d691a90e2a61b149c076870122560782973c53525cd4c2e2db8b04922301dc48853098042009c22980fd0a21426e82a8fe501ca07840ef858721354c1e0ba81e0a60b19cc11286f68653038c19452b1808a4ac2981c42503c14c062158ba4a1cb157c87252ff8a522f6a97ec68d0e0d3ba67ae8ee905963c4a912c21724492a4637887d687830f0454852fb90462272531c0ed14c54be627484e10a1d4bde44c88e4a5eb074c2f452f381ca205a0c3c161030d205e40b858709f94bc607190eca19f06ec86752ef89821c147de52ed8ef61dfc7c687d4a5d701cc08b5235a46a2342974c1df062e21bc42348d78fc61f9437f84192256077c2e585d10c16235c27d4fbd8c9e3ebc7de491381ca244a25cc4b920d144ae4238fe51176234489550cf81c6433a6b8cd711d22095475d52e78a4e2f6a7c0c59703023e02972c6870d6146fe0e191bea5c70b3c7024fe188723f8254bc3b507822a5a2bac04b0ae94b86120806aa573108c95c4dbf860a36fa96fcf8d0fad4b760bd842303c14b6e1c6858f1ff94b6612d9174a443031c91052d79a3e27fa96ac3930fc94b4e0b28bc4a5a3018c12552cf8a3e2fba966c6710cde220a965c8bd1096076a962c52308da03b496252c98c761bd2963c6470de94b16215870120b5428e23690a29117019444552c380b200aa960c17502f62a6a95fc32b067628a25aec4e516b946e602280ad05c246e415f52bd9fce045a5cdcb9b01ca28a2948d29103bd4aee29b8118a57310945bd52b78cca40f295acf7f09914ace03180fc8b4f11642d38b578a362d5a281c5030b3d49d623e859e8b4f49d42d385f30ad5489e91385e898a33354658810f18a113e607284bb09f14ac61708b549aeb1e042188d74a55f08cc5d052ad8ed21d5c327529d88721aba26cc533253a1362944c5bb251113e60f08fab09f1489e3dd922708064aae36984c886530ca408a52a981c22002953c32d151513e629084f8a54b16543f1438f871e167a951c6310e0d35662d98d58a54316ec2398543095d3df62298f7ca53f14bc08c529d822a22ce41688b2a537209c08b5299904e) (ReplayFast.packedGroup 6 0x404c16b87c9045e38346ff86310f1a194c6e683691c021cd43a388fd120a408c816802d200237cc36f845b000600cc1a98d1107024642329d0131c1a00dc3a5462b858a3fc2275c1711c12055c23f92e31bd2093c70282d71bfe0a3c13c8d111be600cc029917b25c637a470282d71bfe0a4470682791be619fc0b88e09051e344412788c71c21015e01b805682e34b8c6f482c50cf205c468891a71a3613aa0b8c62b1c064b8c6f482c51fea093c0ab847f02e238441ba836b1b9a3814700802f03260b5c0a18dff04f237cc02988e48c574b8c6f482c51fea0a349dc4171a5c637a41628ff502e237cc13c827f09d74edc6ff41718cb64b8c6f482c51fea093c0ab847f00a605c46e6802f032601f4410888f1c0a0b5c6ff82911c1a1e3427545ff828618aa0b8c65b25c637a41628ff5049e055c23f83691c0a380416b83831bfe0a44706878d0cfe45847e34157a5c637a49da8d1127724eec127829104f20a347068df31c06194c33f93bd1c1219e402684670aca055c708878d02e20da47028e010f920e0c3a6916f0aeb408c47e4171809a19e40ab8e110f1a119c80d85ff02e237349858193268a2ad20abc04d0cf2119c2b2857506d63734700802f0326050c0ab862b105d4ef69dc92e31bd24eec1488e0d04f237cc33f93b51a22014c1468e03049e00cc2428e05118e38448bdc37506d6373470081930286239603e862b1035231e24286530f1a1f24501869f1b9a23941b488c722f638029ddd2e31bd20b149dd90131c194eee9da8d1125c637a41628ff51c121b5c24293bb06ea38441b78e051c061f2413b87d116594eee9da8d1125c637a41628ff51c12121401993b91b9a1d2e7fa8e090cba4044708856900ae22740898e050f921d343a5878d0e6a380c1b18e00a77337fc16b8e04a76f1c8470653b5a5c637a416291a71c1a4ed43908dfea76b4b8c6f482c5007e346c14786770cf23844704812f26de027406d819102ce132c6e692fb8fb200dc2b492fa833b016c0ce8094a767127c90180969f5b0a147d6534589ca4d129d8cde91be20b446f64ffb808e11947fd89fe9c1f383c971c2d925c5383e70782cd1c69346e01f8d1aa75f16643cf5345890e382a88cc69f223201f28b0d1610d3d4c3e146841296131e2450141c183822c2498782c926894bee97d815aa75b11fc04b53ab858a1be2584c1c11bfe37a41698e048383070416293a9008a19cc06d8c710f671be437b86090f663dfa0e0c2c5008a036c9d49137038207549d582c918e62c229d5c2c5226e31d4584cf7f0d8a4c120e0c2c5008a036c0e093a916121be29d4d3a72752383c1648e34a7530b5c1658e04a74f37fc70e82d11c294e962b4803711e54e8e102843aa407480c23153a18b821de41e990b8a73f00ec04b539d9aaa167a9cdc53921ba038c41388291fca229c2c181e089271de42e28f9709261e8a9ccc46d0a4a13f29cbc5df168d4e566588caf0706322a9c9ccb30f9233029c8c7b106b54e3e041907ca71b1dd4446538b8eca4c2a995c6ad26554e263ba9040a70f1dd48604b5b8b8a0f6c0d741a983522d6c254915aa4471a1c359444d8baa167a194c44d1fce0ca2226c42524450d56226835511b1405630481c3202a4cda9c2c0731fd2112c08b52bb80e64aea8f4c1fb23d143863af87d1200a49948708412a23718243d789f722361f5271fc16f1ff1214636684c8835711643708e3e82bb05d41de83fe8117170483d407f8b8a02ec06381ab00fe022c0ae817d10a106ae0d581b0a657170425a52e58cda4b927e2c65726551afe0e487bb0866100a002c6810d7e0c1c002462985d60b9c74943bfa04640347e28629077d4e0e14d86b2a7033b8c75883051b6d4dfe9bf8e5304c635c29bfc21904de35c29becdc31a1212146e04d3d9de2121469e537b890a3a2a987cdff1c2a0b346f552b98cce1bca90bc7f9261d43be8f9926521dd2ea6211841f17512b5e523832d171d2b361968b9094170ce451f432fa42e0004197833514152b2e95c8acd15ae10745654acd88361084566535b837a256c4ac8fa28303060448752b9883e4ae2988d2b50bd1092e125819d05714b2631892c896fb2e04567842916f94bf62cf8fa725f94bde92f84a1086d497e0c1817f086d3e060be8f8096873e9c27f84c896832d0c5a04b4583860fe47e84b4396862d14910c7f500012d0e8828b43235f1d7c46451058ff6000282dd05b21f33e1c7a787091ea1416e7a98f590e3e3d6a5afcb5f220e44147624b5f9cd63a041658e5c87ff01c42d483ff20e129a600a836094cf09ac12f8e5094cb1a0c36191d690af00e442b845a94bb1ebc92f4a5785221aca521c5df0fc928b6297835988b20d62511c46d0a4a039482d46b18c9e1ac47d7875306be2d7a50bc1eb235d280e0178655090a15a422e92f70d3d066e0d2819b0b3d27de3d78609037a07fc1c6858b0b1e16443f180b50941249e0fe86b9244124964928a42828b05b40a24925924a1ffc532492594d21fec53390870a3216f49ad8a03145a107c81a89f720e2211c47c8175142e295c2fd81bb124e24943d78775168e1bfc511832b24f641cc9888a5c946f0f641128ac5054528b651b8a2d14d31fd45344a2da6b6280c0b28a2d02f61ed449389250ff6299c8438b470eea14645119337187e285c337874f14ae)) (q (ReplayFast.packedGroup 6 0x1cfc3c087911335251e4a389c692a316cc8fc49478fda272a4a2c4fd23a2271a4a1c1bb02ea48624a0c435020a062c9b24937820207e249ac95100e6274a35ece2d0d7a388a1d0c1bb0741245e04986ad23dd13f627e8b6e8f57114400c8029004e00844b0875d240913f681a891709fa4de44ad44fd922e26f427e8935210e146449f87ab2746248a3d5c4510eba26fc2f98175097606ec2c284fb0f561bfc5a34935939606ec49f87ad0bea16146e789228b0b05d42c244fd8376245c4de893501ca26e449f81750a56419442388bb10561a6c27e4935937216f42fc8e09124513f64d8846d00e613f438c8116922f26f4228896b128e24d420f81bb16de16f43fa8e0d1c06254449b875d210e1de44f189450a3205cc371884311e2245c0728a231282250a511c1bb0c1a12ec85d920892831a6c4a08a230dfe2d32706c94716de40d41c085bd120b1dd44824e098a9a1862701d03516dd251e3ff896b23d24de44a34df38fea254249ac7ff12c625ac81a893492eb05fc8fa46258ebe18924b5c96b26f22dba21dc775087634424b5c7f50c8a1924326863f0c6e475c4b588d9108e20ac4228d0f137a06442de90b311e2146446f89330eea03946f9890513a64e844ba921f21e925ae46f896a9be705d40729384887722d40f4843a9b8f17f40e190e493c71de468849df83fa075a4dec9bd13c61fec4ef49e3937a237c3fa89e28afb1d942be4d13839243922bec5b90af934462de921496e7383c9d84b6f8c92193431b86450c7e475a5b6c5df0b3d2dae3888dc68c1744d4305486782ea219a5b4c5fb0c312d9680c890296c71954242805691ff11b422c88fe96a307ac9334b4989ca480a5a0c3710f3d2b266888d1307ce3452470c20b0d022382563cd2104b63942544c7af1fc123a62f484dd167d20163ab93908afb05ac2be45cf82d64e2a2e6c0f926b915de03985ad02ea15dc3c788048b1317342c485cf20c91d2e2d78f3887ff0ffc3a588e8950f10d4920480581ca05d429c88051fd128b60ba80e3145a078a50cc6c3254623d2433c5af00e615da3a5c0010f5e219c2fd874b11e208142c7910f20123f7a3a5c8670e9623ae976858b22351d2e1ff87fb14322b1c475874b16c523ae1ff88eb16da03944339035150e05d43d7869b16d212ec290833b20d216543c0909517522d4450dc1bb252123ae43385fb07fe1d2c9448b628e970cec1ff8867206a2a1c30885390e962d4446c884710564bc45a0474b87fe219c81a8a8702ea18440b28b49076623ac0718b4087ff1d2c43383ff0ebe47f23a5c00110ce16f4976874b0fea2b223a5c3ff10ce47f42de87750f4e1a5c39f8001206a42cc4788b6f2266150c5b587f51512286c5b280730e961d945b94b6f90ce40d42de88f1216614641ff87750f4e1fd45448a1b16de05d419d80e5102e209c41c8117270a01c48498b649b9b07ac0814b6b8fea2daa5bcc0730e952dde7ff8e6f0cd612743594b7596ea3c1475482511ce92dd65ba8e6d04b2394a5bac25304ca3a825a5d05906f1136e3d8903709b528b67f390ec90cf00043ff88668913122445c497fa4f6147c2c38fb290cf219c5bb88df220a2dd2482c0210052063c90a48fd80e611b40738525022e418c27e48778eea170497987a690cf1f0447e481194ce34b23a3c42d26c510863ba87e921b61f921ffc97f07fe21dc1d78a2d0b7a20441ed922125da16f4122886706862b243088b4100022d2c210823315120c8c3ba8e9f086e4cb437f85bd216623c428c874714362dbc038890496e33a746d083051d8909168c69397048928b64bf88fd91fa000250ac68d0a1a1c1a4bfc8df07fd23961c9918c8097012c2314811879e0ffe1ff8810848f091c8c6877f1fbd0ffe1ff8877206a0f7a3a5c5f314590ffe88283ff079a2a1a1ffc8e910ee000443383af23ca2dc42d4897f158e05d44728b51083e23641ff88451432343c0cc807716c63eec3a548e586ae1ed4472933692ff420c474490581ca44ac94d48e980021fd43fd8b7890ef0f64882887700021fd45bc487780021fec43b85fb11d23ff43d787e70faa1b0c3bf897f13024ab480248fd8fea1ffc5bb48e987b221dc1e580010ff623a2475c07320ae3fa2474c5fd00021fd45bc87af11921f541b9836711ca10dc4fb81ff224523960e191d8918f081484f48a3a0c6045a43bc3d910232044000474782ee150c2a38b6514363fa441c8fe521aa1d1a408c7fb0e971ffc5ba4747a5da2b22370c6c320ed196e99e81028ca713948104003a5c6000c36b93b082af19ac45140ab80f214e403e400382ae000c16582d1058a38bc70a8ff5052238cc055871f1c6118ae0c9802f00f902ae022813709ca285406d88eb0c0602ac0eb419588c606546ac85588737167c1cd927289d7011c43b8b3e88bf0834051805110010d4e2b4865d02862044370845e82af197400182cb05a24b8c36b82c5276238540228157049e0a34147829104f2389468a8e331bee00cc24280530cfe05c41828d870152047c06d84cb1f8a225c0168885204623a4410916f0d3e0eec03e4171890a00cc36f934882af1b5c97193b100060b4416290130e3a38ca001d2e3058a37a40ab847f02e238240018e031c0a0b5c6ff828d0ca60dbc6e64003a5c637a40ab847f02e2382432e84eb0c5638441628e05008a) (ReplayFast.packedGroup 6 0x64c61d43cd98c2064c61a43a784aa00c40c991a326cd0e962ff881a83473f9c86e408583d6021409383cd207e10dc99685950f76285c28081c325e9065e2ae9230810b049c0f583cd207e4a340938349142e0f3428281eb024e40fc1cb8085032e068c108822916790e5e010802701f9068e50b83cd0a0a02140d183d1072e0a9c1d283a716d90f460d1808503d6049c1e68617040e0f4451482a683470f340f581272436285c02c8b9b034607ac0938a1724360f3402c8b9b0bbe14148ef4b9b840e150c04b4a638b4a40e21cbc395072e2db24cbc9970a6614c45284997949614ec60147dd8b321f8428743d78ff62bc21e6c12703d6021450b8a63040e0f342f187df0fb90f361e683d706910f361e6816502ce265c1a38349044a2d4c5cd49978fc6163c2ce899697372e6c1a443cd82ce10dc1e68347069208941bb839d1737268c1534a63810a285c09381eb0bfa0d1c1a48619044a162c16f850b0fbe3f342f492672566070c94a82a6945302a49594997a4d606ba4c5cc1918361fc45f347dd81524cf22cdcbe108b22fe2042c1d1024e0d2414d829d03d602142c585d50b2e177c0d782070b3628a421b459b83d6049c042858b06920a6c14e8597035e081c2ca85d5132e4cb2042c7dd0b36049c1a481eb040e021492b459b83d6049c3ee820706920a6c14e859b1f4a018492b459b94c61eec093834701b2070c3ee898b024e0d1c06c855903d6486c10387bb24e249bc1a4829b053a166c50b850f0bae3e040d7858f2659298e53181eb024e1f748338a1701520d1c06c855921a64cf25bec1bb0651298e09383470fbe03640e6898b83a602d23eec12703d6285c2fe80a90fba185c16f850b13151f760f581270bfa02a407e806100ca285c2cf906703861f74280861894534a344cbd03f0c31262e0e6898a93274a3421b498d909e00c410d4749846e1d24466498ba67a1f7c2f443f9943a1fd43ff8a290bf628921fbc3f907ed26261419172930f261c794871d1e55261e38587111e4d254e0e490bc8ebb2e6c0718a6288773f3c5a640b1820e2dbc21d898b0a7e17e430f810716de10ec4c584550bf2114c7db855f0042047405885e9130e1ebc3fa8996887710ec4cb87f5130d10ee5b7810708a217ec3d790e5036a264c3ba8b4d210e16f421d875d116a344437f85190a8e150c4a9898d083205cc4c485f30b4a077422c8843108e3e8447c856b0e7e246c839499396fa264a0e5c1cb23952df63fd898696a301cc6b54b07890a35ca48dc91b130e0cb4491491b86560cec48d4a23890a11724fad02b207927c605481210a0e018c0804815806e20521ccc59d073127ae5658b7c89eb0c0427a49e388664d0a4eac033269122c623688b0923b00e448e49d381662d424e1c661274926f632e9372935304e49a34981804e2602482c2cb120921d61718874934b1b0c48149a3823649aa4cfc29f26d5015e3308056933b0a248d6497188aa25c24cdc2e723cd26661769136817302e495546d381721b4a4c8c70325dd136619a84d89307004492948b18b4a22c24c0c02520fd25c6984810692d705bc92149638546068415249578eee1a248ad493b832601f249bc6070c0627fa48ec6652132087a482c2f50146463a435c86b120a39b412e8e90920b095c1288f2090d73aec75082691ca5205e4fa89f90a662ada2f5c65f22b1076e7c4859d160d041e5b785eb020d05fe2c78fde820f041c0ed87fb1345041e43581db020e258c4ab4107926e17ac08381db1345041e49b817f03b626f4083890523c224ec2de881711e2247240bc77901ca14ac19d8817104e045c038807312e24e844d2490582ca041e49b81db020e17ac4cc4107820e076c4b18982820f008431f824d004e21ac083842302fe24dc2de81db137a192401480ed12c60d8421b8dad1b2a0e0c1198daf12e20f7448249638bd624de435896b03b626f44d48937086226444b1899d02f6270c2f889d52606211c45d927c926f25ac0ed89a9271a05fa435c96b02fe076c4359379135121ae9c3817e83571704259417f8356033c0bf45f18f7611542af81c3205106ae0ed89ad02fe06ac4f581db135a476c8fb41ab93b21144322863723b603341028fbb13e225444c086fb139e06ac4f3417f82fe076c4d685eb8f76371a0bfc92d137a05fc073899282ff009c01081010bd6259c496817f129627ac4de852903b626b48ed89f10be2184c468905510d61bfc88a89d90c0e1eec689486b83921eec219886a8bd705fc4de81db135a27ac496894b038614a43dd90e50bd6184c468912b26321bfc6ba899f085a264a0bfc92d03b626b44de845102fe259c072903513d614a472789e721c623447f2912b126e267c96e89c6926f1bfc6ba417f83b626b40bf81c9004e0084219893692d71914324864d0c7e18dc30891d692c3034437a494784660c6c74c49459dc23b2c1698e6288df17f423744fd8b86477a0edc1db09fa0f8422a86450c7e1c1c86c87f50aef1fec4f841db83b6248c27e84510c8a1924326863f0c6e15dc8eb8e5524de26c4102934b221e473c71e48af83764b122bbc1db124613f44e38699136239548e841db89fa271c4de8945206a24fc4a384550bf6157c3d785e9036a14ac00c802126b603940ba857703b626c442288470d3622bc45d89b90976445446490690e22))) (q (q (ReplayFast.packedGroup 6 0xec093814b193a0a7c2079246867b08c416280230aba453c65180390cca40f442a802d029e049c0a58c9d067a01642f085d5007626a40eb433d8a32328c2ee85930baa14441758ca909e2133c22d847f1735049e6018022822711fc04e4023867a32946198127189604340288031022611fc011919f1c11008e011814b193a30cc2ef85950789044e118833d194a30cc0938c4b021a01440a58c9d00460b142ef85950226328c241919d078b0954644899d0fc9044e0a58c9d0046044c64c829b0d6e1e646568663024e312c61980310cd63eb49c18c890d0609545108caa824f044c64c81270046044c64c814b0252327219ec023022632640a58c9d05360d240898daf193104a614d8348804730cc6538b2b194e04a465280230e2232aa094c113193208c41758dac8047329c0948109186609bc0898c99004608c40a58c9d0abe15742b185930b2e162c19e891d0ab2034c06084b3069227fc140863923610cf66538129021230cc1378023123a445a094cc33006209bc7048855103e044c64c814b193a1c44655812900f601440298c4b19120a048af4129965630ca089c113194a04a417fc71b195504a60898ca502521cb465341299866044c65281110062099c7048855103e15743418129078a084c00b8c8900a601ec23f848326ea328a094cc330226329401882671c12215401682310aba164c2c58ca9137a328c335804708ce03649074113986600c41338e09109e21cc4298113142e11fc5958ca71b2a04a4625810b067a0bfc644433d84620b1417d833d1caa329c341814b193a4a141e287850f32085c3fa8cad22fa326a094ca171b2a11fc01185070252155a6cacc33142e2cac653847f0062099c704884d2046052c64e8e3d1955285e61982670062382442a881f142e312c0118121123a445c711491d84620b1448e4023986636540118ca719431cac64c4129825231c2011cc990062099c7048855103e2134811814b193a328450b8c4b004632ac7168c890512293a011c2670062382442a881f142e312c706802d10a61ccc11882c50296327434185071d323224029807b021231c40e88c5f0046393c5cd891d8996139448e8ca29c9f08c416285610aba1aac356849d1946015c656876d0f82327c2248416804700c41338e0910aa00b40a58c9d1c9e12746518057004632b2727c2670062382442a881f142e393a74cc28922bd328623f8ca09c9f312c7278e558e4a32a2727c4e90aa6141c7114ca19932052c64e8e4f19561a0c650889107b24a12650c23104320bba17fc231058a052c64e828913e223946258ca105fe45c2727c03104ce382442690230296327471ece2d19120a2434488910e1e32a2716c2fd25b138362ea858b0c3136560a58c9d1b2a0a6c65382310e3a0bac6544d959b2a0d22704c231058a086a6e3c683078936562ea858b1b8d2cae2ae8b2a824f049c63849d5890a2752118c231148636526e3c61d027e18626cac3470461290e0998c70881f068463842319932327c16983fe829708641188c890426327c6ca8c99088a0b4c1328a430d123824429884f106a21cc207833d0296312c1808cab1c1a0f162b0855f0cce42fa0a5c689193e3264222814b1aa20e0414583c51b8e30ca207cc71193238446258063193e11142074e238e3232aa708c1090216043c6198ca5007601741459194881f1a24124824d05160e0461983c50326103a704cd951932099464f82d304360874704865f1951290e6ca8c99193e0b4c10c8a431c1b0bbc1ff4a43948631c2704c55d00723822521c55d201e290c6198ca7194608c4644805d1b2a32641328c9f05a6196410e8853106a00ec09681d118be383423f8097074f06441d34e0d9b2a32641328c9f05a6196410e8855005a08c464482130ac2157c38a8057195632b434790c69487329c6ca8c99193e0b4c1d782190aba01b41558a43090a38268078ca29b2b327c223823119123654655898918661a3c10983af0ac2157c2c985950b163824361864f0cce19bc3388ca7195a1e9465184b30f1a12145ef4e09846232246ca8cab131230cc1358ca9193e177c2ea87d50f8e2c9c142871d194d380e36187069b8f064c6b94daf827e31c26cac6ff1aeb177c9524b2b88fe12142438ca316ba3292521c03104ca086c42a881f0462322438a8a171956457c6254a1780a2042c03d440f83a2317a1e4c48516550e9e3c7844b079108c62ae8d95148608c41d3808518e10e9e6ba8a170706326c2b083810ac60d8464f83e110a61ccc207423184620e9c601c12d18e10e9e6ba8a170706326c2b083810ac60d8464f83e110a61ccc1d3840f99321114169840e874f35d450b8383193615841c0856306c2327c1f088530e66300a118cd751896015450b8383193615841c0856306c2327c1f0821710a61ccc11885930b2e30cc0358daf074e042c64c8c03868e0b141758c0319510e9e1d38d729b5f157c2b1907c942f327c6388d7510a620d4426902304a6111c1e281d118be285c0c98c33025a344c62580551f8e08dc65382fb19320a741a44dad8e3e32a26bacd750aba3656332865f1946403c6544d75a6ce00d46b9cc5f1ad707446384a438b2a290a689c03b0abe158c05492c29807111c8234b9b8aa629346524a17875e4892282c505190e0b4463f450585b20b3465443d198ce) (ReplayFast.packedGroup 6 0x295e3368a5683df167c030c06103dd2cae3fc87ff171d2b863fa8ba094f729ec3fd87ed172129ee5c787f51745290e2e084ae942f1ffc9934a0f87da388240bc193102d247648e8d2c91071fb45f447618b6e220c3b0879e922314d448848838cd619a44414015802a0262249d32323c2124a48ec91d1d61280e212841d15c1270e182830d1d6907de33981f6937b0bbc5af83fe89271edc3dc85df03060f542e28f9710ee2b143438492927735141318f0c923b09bc72848e38b8a4182387c8e30e1e1c9c67a48e399fa1c6c679489f87b24522439c1a1013908e617e823890bf19ac9b0405580aa4a0a3ecc7d919f1213e6368cff0ad233ba3ecccff0f1a336219ec2fd06791d3617183fe8cc71f2467d4655842a15842af86c90ce6193a1e2c25d078917fe13d88e48aeb15842af90d6881f227c8c743c9873a42421d3c5610abe431a1d2c27d23110cf612c838304731a0411c422b845a0ffa093c22b07fd008e3e48c3a800335ac64f81271932008c63f85e10bbe157462f833d000211142068409193a0d8c1b88405195a1f2465482ed201e2d3c2b48ca280030cf462f8c9f024e32640118c7f0bc2177c2ae83a5044a000416b840b1952403c65183a706c60dc42028cad0ad22f0a1d3cc9f067a008c63f83a5044a00042058c5f0bc2177c2cb858b193a0e9c65391a7186606bc0c983c90aea2a721d3cc9d0aba049c64c8c9f004631fc1d2822500020b5c654900f067a1f042c9858b0d2e103c1d384ad09d249121d3c3a5049e049c64c802318fe08446898c4b04fa32241e2885f106a216c44c855d193e089400082d71952403c65185ff0902329409884e9074e42ba2ffc55d024e326464f802318fe0e94112800105ae32a48078ca3067a102c62f85e10bbe2ef402b8575880a0dac656440f8d2e327462f802318fe165c2c58c33035e052c0c98b2b15450e961d2833d993e049c64c802318fe177c2ea840f19520b5c19e8c9d088a000411287d5024e32640118c7f0422157c2b18b2704e609641388ca7191230cc02e8d13017a312c7088a48867b317c2078ca9024e326464f82d7004631fc1b18c9b06e232b41ff8023067a31fa207cc5f004631fc2ae900f1946103c1b183711936270c656440f804631fc4cc82ed193e049c64c85950b2e3274222840f06d6326c2ba91a704fa329c64483ab07062ebc3af878f175915d662f802318fe103c1b58c9b0286327c0938c99193a11142ae900f194600dc4cc824f0b2e162c61981af03262abc3af8155155a20bc3c785ff194e09fc644440f993e049c64c8c9d088a15748078ca3004631fc4cc82ed18be165c2c58cad081e15a43308aa9035e093c0938c99004631fc1088d13234e09f46258ca719121e341e285750e99103e6568c9d024e32640118c7f0422177c2ae85950baa162c0c98c3318e2344c0968c4b081e328c805900f229e127c3eb8ca70f4a32943c6810f14dd103e6388193186604b40c88cad004631fc0228c9f024e32642ef855d0baa15a42078ca90fae0b5c1ff8225012a2cd402e82591911103e0938c99004631fc10881931866344c6258c71025a15742b48925021e32940c882ed09d2469c8578ca708fe1e3440a43c98f8a327a1d2cc9f004631fc4cc87c719510cf62ae89c3194603649314277844a0ffa11ec25907062c4a0d8c5970b1606bc0e881b0829715742c9858b096612d42729262824f008c63f82e7004631fc0a59011024e30cc0118c7f02960dd462f802f049e09e414682911912327465380530cfe09dc65184851276206c811823d07060dac64d427780a6008c63f837518be00bc2ae900b08fe0dac49d83a51935052e093802318fe15742c9858b195a052c13b824f04f20a341488c89193a329c32a878d067a498c80584e509690cf6653867f1866014c0118c7f1946121434f88e3204608f41c18369193509de0118c7f009232b461985930b2a162c7fa836f045e328c64e866d194e1e94259878d04ee0f220a5c02318fe052c64e828d067a404c653433d98be008c63f814b193a0a347fa8ca30ad2049c619802f0aba164c2c58697090a12cc5b0833d03222664654836306a6326a19ec5930b16049c34b84b3186615745218a0e8297049c6198c5f005e008c63f855d0b2e162c1d78193035e052c12782790522322465380530cfe19543c68a031946402c23f91188297049c6198193004631fc2ae8ff5194615a453d825f04ee32248e18ca6824f052c64e802318fe0a3c2ef85950baa162c2078375195a049c68d91a70c6219cc65387a5193e1f5c654878d0f920cf459d440f804631fc1738c5f029632740118c7f051e15742ca858b1a36469c7fa86310cee329c6518cad0f4a15a43c68b33067b09848c48c888297008c63f828f06e232b41b78c5f024e346c7fa867306c6328c6548c9f19361f244e1412780460b9c63f40239ae631c4011814b193a049c14c81390691049e0a58c9d0046068419e8c4b006a049c6538c9904d200ec0968e09109a408c1e28c89050e46ea1e2c67f26710cf60938ca71942052c64e802305ff046c118c2990691049e6b5812718bd08663ec852f00ad049e09380230296327414f8219194a12a4207809c8433049c011855d229e328c0a58c9d053e08c410c833d19320bbc1e28c4b021e24942b48cad0f32480417f43c58046)) (q (ReplayFast.packedGroup 6 0x25ac9315153a4c612747ff4181813202742e28180a29309d412d8eb091e715a43e188f2a28f0444718513f83d6081a89bcce919be15a46335135a01a0012895c10b1a291fde3fb8a6f14db1ff453647f78fe21fda3f7ca49148e1fbc5224c9d83863ec2033c6890f3a019a17bcc9d05ee0bd46dd439b80ba00ec098839aa237446c69082751cfd446e13482671abd2b1e563826704a234b288cc47f0aa5274e7a289d31c691a0633e86811d6144363f191078d220932882c0d907fd43d630381b2a1db288475950e988fe1192870c111021636d286dc10901f9436670a90d783a607342f450d3842a3ebc91e50c1a1823c3c3858f10a18f064c9ac50c18e4a1c647ad50bf9bc6074471a50bd843e3d32857c99f215d42ee36790b185ba43a2857c4a92116496404e87950301428e2e289a30eea475284cc28b149d424e02e828b21152d8e1b292628b7f127480d44a7a6d216fc5b1439b833a026424b84a70735422e01d81312329292e29d8a4aa0ff19cc1748d1aa0ef095c839c3bf109a087a525c5310a6a292a033c79500cd41961919350a0c328041968ace8fcf1eec3f3888d09fe163c30c505997562e341198b22a0af141c7da4b1196222c8c1938b8ca0a72f9c5fa845917b92846508833b06722c8a508ca111489413616280daa08f00ec923434b858a0d2a81ec5fb01d540ee8a98c070a5a304281cc52d14b140de81b918b01c603b4520503794022b9c0738ace956701dc52849f993f201d4559502f8d92443405082c2a05717146b94d6b8eea4d4c6b54a0b94162c7a7c4cae50db62bba6cac1bb2515306e886902e96cf2d9c6ca8c1a96cf1b7436d8b66969318d432186f4922701cc2d788a71a1e2d223a1cbc3178e1d0c5e448b78c1e202442188b712253cc60018e3480df00ec0374b618dba1b7c5f54b5786063b125a4d0b10e95169e71b83071c0915067f5913e81ef0dac64d40bf8982150407b80be86a700dc1a944898b4e12245ab43c1876a0f02470c8e110c515f62be88469687011c5a44ad79e622b5a565c5dd1685131e62f84c6913f1d8c44f4a238cae288a1ccc59707311ef60188b608ee71ef4565474f8ee61d3a4e9c12313a5194e0238652825704ac81f47b381821eca594cf89165140a61ec90e080ff080403f4a658cce29925a1c5d71685250e290894289b7136c3e8501580da4dfa3dfc7bf2029057620f815ca0430394948457d917615f2569d2cb15a6039c57c457d897615f2804cac307662eea802c33f07fd328e2298455194540060c6824107552d6e1ca92228b9f16dc3cf457d8a36422a0b5c3db0eca414c3b285cf02d615f41ed8b5b228e104a7f8cfaf20753f862ae92cd20393f363ff87f5183530a665087f518513f1e28881069f8b406437a4fad898a154a7c4c21304220a825dbc165176d3e063fa8bd692ff1f9420c897e985b1ffc61646ef8fea29ba374c6ef0dd13ce63ab91fa8fef1fdc5354f3186560cec5134ec395a6107456f4ca78a46329a61ec58f0b2230f274cc7b9269d39c63fa8c2c9cd33f7c3739016961b36845868ec49ccf10cc7cc459da18210cc2ce904c9cb304d42574e5589ba139c2f44e259caa3892625c37505df0bbc6254e5588963852727d14b137937fe31e8dfe8927124c5a34e3d967a2d1a711cfcf020538863fa8a6c94230cec19b8a109c231fd45ea4e0d9d621c747594e098872177c3434e018b821e7a6ffc6430e0d37a63ff8de892ff03b44bf4de98fea2c026d7c7ff0fea2ee23e7c5fb169a1ebc3af91fd26ee1f3c1ec88929b5b0a948cc82a89b2b1b7c1ff46418c82191c3834d738eea35ae8a691cc99eb48a42aa48678bae178c3e9448d8a7216bc03980e510ce1c4429c846d273222e445e88a7105a1234395811699e71a0c3d34cad8e263c32655c3e90fa532a630286f101d5329e07690a2994b19b433b87a49947145c08340cb801e21a407740bf817e032a650c7f3262d305e1758344982b17f40ff861e97cb2f9460b87fb1829305e3fa88df182d326605c83f69913095c7534945928a32641668c889933326473e4c9f9b1e39ac17a8e5c993b3b9c1808d9c99371ed42024c99928a0b247364c899dc20b1c7854c7f98e231fc16682d31bfd31fe6f582c91bd131c66f68e05058e385262fc45308aa143c0834c4b87fe2d7e5af8c4b18be0b2416b8e6698bf39c41688e5898972d7c88382d91e6130ce14a901298070c3c91e87d4975316349d74a638be6298a548c8250da21f52509c6651441283e5078e731dae0b1c7804a0f941e3b0c1698e5a941f0b341648e688f6318043d887550fa50bee17d8e9a941b14b422c84d68d6b1a1c35a417f82fe0e3215cc2b923111af650686db14250fb63028a9087cb1af41f68a0f07ca380256dc5e30fbe145a565c35f0e79106e5d48adb08362b7a4f5cacb13d6300c213842d15b9300e9808ad894eb2c4c53a83bd07622a623c1c1bd1aaa1e0c1794ba3a55a2c568369004891716547d38c40871316bc4538d0f0712122a4a9c43312a50406059810096272c4c53c8a7514f92c4e58a8b1307762c9258ac3b314ea2c525cdc67305d2346c27182e920163fd414884b496c319641378f7a969f18c48cd474f8e9e1cf259ac047126d2b8650b8ae117192cce10a932923792cae47c8730931f2cac5c687fb173d26164c787ff1309) (q (ReplayFast.packedGroup 6 0x3342199cc3b21ad040e7ab870b1eb102be05780d9019e0d1c08140af82060ccc17380af04f20d0a057c3330206266c3fe810306660d14146828f05ce01144cd821125624d548e380db1f4602a4057913b1d5a33d4450935326ae122c33c8936914338346c193810e3a3b941828db8868b0ccc08182e713360d143fec1371d591e2e388871d1eb50cce19981030f161ff409b935314ce4c6c14090968ffb0ccc0818a67050a3ab23f7ced71e6e0b3c73947c3944e1fe451243338206299c19981370ab21e2c356935321011e2e89d86ab91421aac7388bfa8d571fec7da43339d5a040c1998133019a0ffc6b78ded2176383a199d13b06661aa635487f50ffe27b2354c9c10fe62722199c3330206299c35186a91ade0a6c1a380c101a60b743c587030eea475c2b086490f6e1aac210478b8d5a1a8c3838851149a354a355c6ab12f21cf2355c7970e72241c64e8437037a35549ce850d0a12435c0f843338206263c6b790bb0d56047c06683ff066611f44798723060a3b92355cd6f0d06040c85d913b13de299c14d83470fde030406987fd0e061e2c35587c306f2085c59e90cb202e1f944bcc561042e0dfc1ad835f03aa073c0e88ea7086d1f0e35589790c961f0a4bcc6830d5630b438185752196405c39c87e5120e327421b81bd1aaa21ec4bc81d503a23a9e05a91a2985b1edc59e87c3914a48923c5c7ef1ade1a0c7c789971ea23cd47aa878b0f8630b45ff49978a72265a3fecd6f0d061c1c3fe88511aa71ee43594a67868603341a4481194ce20447534a679aa609545338e729aa734841298d529d5b3ab47a8871d1e9d3ab63918e9b8e523d5a73cc19f03ad35be6b78f530e163d423fec5330ff935be38b87231eb504060318100982735bc99546318c6209224c5ce791e96121c6ad47fd931614a45f187fd182539e624084831abd37a68c68249003605945424b6796ce3d5a6ddc12f0139364e6f68df704ae38ca48ecd211ac20b3c69c447d88fa3d42186cf591dc60c346db43119dba39e41678f448617129418580850621169e2d3891c86670ccc7594b679cfe0b3c77145a78b4e095c1318d2095ab1d7456a48f391e636e24e1c08503ad23ce6c782cf1b39027e04f91248b4f39fc6af82551d610c462d38df686170c441858eb506063b9a188cedd1e8e0c1c756430b86220c2c74d481988b23032359cce121ae38c2252c4a51d6a3a6c1868d92894b12944e183071b75129677383131b3911f677082cf1cf90cce72882cf1d3509a60e68fa72321040e081826910323c3a134c47d094a430408182690eea3c3c19986830cda1acc809917111e6170406687a30ea6285c2aa8de8942f1c0c8eb447d894a43040818269227611f478749bd9f9a2fac3f98be688fb1dd440c919b04fe11f406680cf07fe2d9c3ff8b6088fb3a743568ec51966415c06c80c307fe26f41818b711e0e11f4030859f0b8a44fc70a49bd942e1b745d04269937a3c3c13481c30f760be406c80ad19661c8c7858acb21b1415e35685591bd31c8c7854b11a32a4e848b944a58206129486048198e3a3c322cec2551a891296787871d0e4644ec7868f0b0d06167440c866d04fe1abc24a84a51d3a27bc6598333131e466c7628b7106060114588903f01523c1c3f0939c8b3b3c3c38e8f0d0d061c8c78589bd20ae36844de913b04d2263c17c859d019a03643f780e31bd23e22727c143001d2c468cd812116e123ce8b8866d11e5260e0868da08667084410a89bc84d326f43678e4e820744ec081425184d2094412e8e7e84d339441348eb08207040c06783328fcf0dc43d3433381b20ffc197c33506664a1a116ca470fda2922081d0c10206260c3f38dcf065e17f4697891b0e4a46c46728683162226f41168211039a23b459e8fa72512462a588cdcf216617f469786cf256202b40e68e4f15964e348dd83f69307040c86087e71622285c3ff87f3064e2c9a3f3c7e7130626f46e7891b07b217f469781cd0b7a1dd48fe87a70ea646f24c1c7e72166373c2fe8d2f206a246c3678215256202b40e682f91c9e2b2c069938d07ee158c2b0802b158a0f644c147e78fce03341ff83330642285c5c647e78e4a1cbc8d890eb1ea1040e08190c0857b0b1415e410382061f9c40c91b0a24f18c489347e7a3861f9c8d851c3937a4a040818a1111431ffc90b4103a3621a0c450866d052a09fc35791c30bfa3eec2dd928925624bb408182fb14f5470e3928f370896485c5fd8fb58fda2ff2450c9bd23861f9e2fe89bd015a1b3c3418fb51c9e4a240e18f8f0fce1f84994837d03a2427c30e858b01d11f9e3dd87e7114222328e1d2810fde0cb453d448b8422104c24587a696832d043d351bd84222b147d391bb8e4a339240cc66d103146c6392872b1ead122e33b848aa35b0f6c99d51a39aaa12828cfc3cf0825466e17082f8a33335540fc519580de3e5c8b9519183a6462a3fbc0cd07fd1fbe3fb87eea3174ad486b517d9c6609746fb517b9136015a17dc2fb1b3a0bc46c942fb85ea0bea683cd0705ea34e28a3d1471a2943868708d5d021e341a8b9c2a30d1e4d32895d12b1b0d01be03782aa9ff700fc8dd48f386de23cc1b88ffb1e11241e48383aa91e70dbc4798ddca2e3036480948f38cba00dc1b883631e2623cc77f4361840a443a0a4c14906c145be2ca90d6a2c3) (ReplayFast.packedGroup 6 0x29744bc82510246069446f8a5d12f20794057867304a200fc11782e310cf0bec4c743f9a06223d20d2c0af01921b0c0d286ab10ce0bac1fc4867834a02bc35588670d0a2d8c05781a5019221ee36192b901b22692433c1a5015e1be606786f881a31b0c95c80d11349212642487ff1c4121266c98a44889b1aa43828a1687f31bd41ec9264834b02bc0d282eb1fda02bc0d282eb07f204bc1a343f9815e06941758347015e03240d290bb0266212426584ed089a1ebc0d288490c0a1f4c05780c90d060fe47014849815e032442482eb217623d450c88e70cde219c89e858d0b3245344c793810e52243a424c2eb0a1b04dc1a3444d9b0e38cc7028df71a2a38bc18289d483db175c70641a58f5e02bc06486c3034a1a0c38290ff03da0bec0f782a51b5a4c120f7c11b26bd07b64c783d918bd06964248b63034a18143d780af0de20ffc06486c31d6a43fc2ce8f7f1fee212438387d3089a143443d81ef250a263c73c832d1d3a3b141818f070fc201840f6907b24ce170c6b541ef8eea22d43cb81ee90f704741a0444d815e032436187070f5e18143e983f99f3a1d7c94242a1825a0d020d2c84916c602bc06486c30e0e43fc70787af1d6a21241fc850d089a4a144c781a5134618240de80b5191e32cc1788000834b02bc87f850b054226140d2916f0fc9069628680a90fc2018489f887b034a403c89649859bee38541788e04889b02a43d78775116a1ab4030844d054200ec4d190c303f631d4851444d8f321e7422687d287f302bc33390ff1c1e032436187af1d6a21244b182fb131e1dd435683f9053e31c499d898507d10fe605790ff05f6263c3d782a11a5a1e641fc87d28fbb38c43ee8e149c1f21245b180c91c1e02ba75ac2110ce64c1430287d30eae475a424c0af01921b0c274930510921a0c382916b0549212605784e901921b0c75a91170ab243fc17d898f01621dd49a986ad229a26144244eb5815e032436184e9260a04c470782a49d6318240df85e89b5b18146d64ead8dda475a753c64923ad39e673c87f9263d39e652287fb14d539c655583bb175539a670088f4921f243c7574225844a1bd2707c0cd11cd383628887cd0b1a417a700c66f219137a627485589b5f1dd47004d2d854a43ac4c14c718076025c00f862498bf0c2c15144dba55a136a600cf4f1aba12147a44b6396c61cbc3948f0c8e7b41b439e8f8a96c73c2c3958f4e962b300481d4123824645f470a496388a611547e340c9815e032417280af019202b447747dd821e361a3bdc01b21ed0cce28080b883ef13a40e6833312c604446708ff68193032405781f70ce61dec3ee409b807e026a49dc2ed015242d23eecd75168e17642f382ed1f89094649d82511d391dee5a680c88c4b0fa458a430b8c4a2662064c30b01921dec3ee40c9819207dc0578a89852e2662064c0c906161f7412886ab12f21ebc3048dac8fbb3c443888f0c8ef71c643958f5884a324ec3ee40c983ee0c2c0648a89015e094435589790f5e0a5421c8fd302421dea544c0af049e02dc52e863b24960344481477b9fbe1dec2cc858f0f5e084462f84af1f1a2d8a064c0af03ee0bb4022830b04a21aac0548fdf0192036c304858f0b3213a42578a8892c732cc7fb47dda29234b2287c999015d11e628787dd08f243420fbc30b03ee258c12846f9819a1be21a0c0d10681258e08e80cd068331c41ff41f792c62d1c3db80af0d8a2d34185834104a21aa40fb84e918be2b1415182a507ba00ec86180d9121a1bd20fbc7751ae640ac8e685c1222607da4b1cd75061602bc12886ab015241743d78fdf0b32258c37286eb1fee4be489c81ed01fd258e35587af20ba0c2c12883411b5e18243e98963039a38cc71b87151c29258e15282a307de258c73c43efa27e0fba6d7c6ab1fbe1dfc82e830b04a20d0405792851b5e024c89f8de89b5f02bc35587af061609446ba8daf0aaa140486b8de99c6e1c6470a4daf9fbe1dfc94285990b1e1ebc2578365201d35ae89f91471c290c2e1858b36958f1fa482e86aa835f165c0d746f78e521c5c7ac423f89d233d437b86090bc608fa37bc6f70d8e33d2064d00f09da011c06480da8d0b13a46b5459d990632cc163800089570fa43424341868222845a6897886830d0412880a9015e16740f2866700762b1c8458c5f0236483492384ab1b5e1aa4689802b02fa1a1c71e80b69b5f07945a68a5c958f0164128c2fb166d07961288e9d03ca3c322cec59d158e3a72252c6ed1cd10d0605784a505d6047c1a04d9d87d2429a252c4a5166f263c5a68ae092f325e43fd87ff166d364e3f98a489aa704746a94d6f85c246d2586c68922610bde17b8b0c9aa7018c0f59256993b446c7358d4504de3c32616ce6b1a8a3c248ce8b719e1212147864983a1c2260c6a2409b81362d0259cc781048d06060c088e296473e5c4ab824c8bd70b3c2f54a4d9b720b2c6ce498393063c2a512d12b1c2927be18180851e8927b623f85588bd70efc42685ea921f36d41828ee080b7016c4874793933e067434342fb85f62dc20c0c7930f2e060224cc7950f3a06740c0c499030124ee49d825d04b6357a2cecac70b3a39aa2d3c5a70272364a4bccb230ff22c92479cdaf264a2eaa450d1770fea1ffc59c47fd8d1e37a2245c66d08250f4633688ec82071e2c081434587a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89655687ed155d017e02f8fb6834b0e847f381a483ef484c8b3890683db3c0c79e87211e75079606d8b3f0152165c2504011802200849cf4011a73e1dec008801f00b2468a0d2c52b085d060e299853917b106062fa81bb0b0905360c883b9076e2eb208dd1c1224103463b89084819314e403983471a9102fe1dc8b12815f17f40ff87a10c35026e6858d0504ae340a03cc0850fc901be03c80af00de0bac7f6406f813601e403780c9017e1aac08d90470426344c01d80d1030606047cb40d18236411c1098d1325a2092c4ab40c9813601e40378063230602fc0648c9d11410326037850e817f026c03c806f22be0c22037c09b00f201bc06480630d561ebc4d1810516a602fa064c06f013601e403180c924ae1aac3d781050299032603786ab013601e403187af019203440a6cb53221903463c092d48193026c3d78079015e03240318213055649b4344928d0d861c1c6e3850b034a0792064c045015e01e405482ed013609fc03780630426032492b912501b613843558e7923d61e0c3d781f6819301e40908b62817f441c7ef40b793163002037c09b00f2018c05b828b04fa0a1c59180bf0ede01ba05fc0b7023601e205bc3d9013601e403180af24ca02fc05b926d0192449492b8a87020a1edc22640c9916a01e405b926d017e026c057839d169a1ebc21a86c30e9e0e5c59440b7815e026c03c80bf00c609fc20980b701921dd412687a706d60ea421a9256817f02bc93280790136084c05f926d0556090c3bc81651a9e04741a091cd116a2d341ce86c311ce3a9c12840bf816e02fa064d2650c76089205fc775015e499406791cc816f026c13f830b015d01e604d8079016e02fc1418348817f02fc05b8079013603248c491870d1e1a4c0688d8305ee35d4997936d09fa4dba068c09b016e032402e9183230e01e406840cd81823e8c0e89074819302dc04d80bf00f202bc06480cd0542360a066c0af013601e405b80bf01920a1c145805d16462b843ba8b470ede0bdc99686c50ef60b0a064c28704fa0a2c58886aa817f026c05b80bf0506262418440bf813602dc05f81ed231102fe064809b042602bc0668ca3017d033605b809b050e09f414580c900ba01e410980af0d1e45cc3c087af22aa1f940b289411cf2263c1e490ff019a05341ff832d141e3684762878f01c60abc56f414d80761b0c0d28e790de21bb4756873d0ac21f347bf802b1f463ac40a68acb03a21f72064c09b016e017403c80c9230e460c068cf972111032604d80b705160a1c86240b7816e1aac068807906920322068c0d1016e1aaa068c09b01a20a040579265048e328c05b821304f618ec11f4247816e091c35542498386100a123c0af0d86026c0688281016e499411fc2eb0de9034605b86ab0193034405bc079015e032460b80af016e032404d8b0d047e25e2064c079015e3f2c05790ff016e01e404d821301921b0c34787071cf21ebc51289831d6a13fc12383ff0b3a435a123c7af1d5a158486b40c9815e43fc05b80790136084c65182f701921f0a066c0cd1e1907b63478308816f026c05780b7042622d418482470f5e1b0c347870711ca0e7412492650e9e008421d40b7816e258c04d8213015e2d343d786090d861a3c65540b7816e01e404d8213015e13a49ab855508a219c480787b1087502de03c809b042602bc344866705121ab405b8de90d861c1c0f689631b3908fe4cc8c9c81a301e405788490d0a260a064c983094a08fa05bcca3013602bc3338689042638f203cc0af00f202dc1758342816f02bc87f80b705ee2cda05bc0af00f2266404d86c30d1e1c1c8c48249004202dc64e89790d86228434782130192239445a40b78d86199c068868f0426480444982f5073202da184cb391fbd092e02e85c504950bd62a2896d0b82258c2eb84aa816f02dc4498dc70f2a1e7483d4079813602bc03c8285026e43fc17a8b37061a1bdc3888f5285eb01e419f80cf015e39a491f42e38066288a066cdb705ea3b8a03cc0cd00f202bc57082a1a1fe0bda13dd2651c79033603c8ca30136084c0578b4d017f1ebc7ef84a5251a1a444c7824d05ee006c4774079815e01e405f83d90d5502fe36186ab24ca25848a84079815e43fc04d80cd050e09ec14480af0d861a3c38387af049e084c1ec898f034a01e43f29031202d01e604d8213015e1b0c34781a50f5e455408487e10726424400e804f00d202fc1848c9f01361a3c05786c304260b1475685610f62167c8078db3185a00e410f8d0710aa467440f847f00f206442e340cd815e1b0c04d868f0426069487f80cc834b18dc75340cd819a0b8c05786c301361a3c38387af034a0fe43028f9d0fa60a8492841a58d1e1b0c10981a485c702bc93286c301361a3c1098ea7015e4994361809b0d1e084c312425198820fa439e41e59d6241f20d2c67309b6193a091c58d0b324532064c3e90825026e0d281e501920d2404d40c98192048c43d80ae83cb0b8c04d81a502462284057834305d2169a04dc1230d561dd40d288a1015e079412888750136016417d8ae085c7032405780d1024706940918349015e069409182e311be29742d3897885c70ba41a141238f5e069405780c90d86048c46f8a5d12f207941288673007e08bc1b286f105c6498c433911700b2491c04c85c3142a12b2091c1a511be) (ReplayFast.packedGroup 6 0x4db406d4957a04644d24a8c0ad21ea471a4a5cf511cfa0b54785426b832609ac4a0d1b700f91a463488e351bda0b5470a44118d9e18fa00cc019082116b600c85ac8bd700642f540d78032035a26dc01909b513f600c84fc87d300641f4439d80320e720fbc01903ed033600c80cc88f3006423c493f803244a249dc01921a5241e00c8906926b00649ce49338032468a496c0192331249e00c8e3c924700647f846e980321ba2252c0190949246e00c8ba2885f00642174877803221da210c0190841246600c902881e70064079491780324ab2489c019271d243e00c8d5480ff006403f48f78032249a473c019146d1ac600c86b091af006497948c580322642459c01920f922b600c8b2890fb00647de41458032051205ec01901790bce00c82f290f700648e4486780322b12111c0190445061600c818490cb0064865483d80323f3a414c01920d91f7600c886482c700640b147cd8032405a3e1c01916791eae00c8fa28d5f00647d7464f80323e42326c0191f61192600c8f8c8c8b00647c5463f8032193a015c019005518de31c92c68be33474726825f1cb515de16c85771aae094c69a457784d60954755455f8abe3a5c1668efa8abf0b641688e648a47148c1368c888a4739441308e7288ab4b9c5ee852317dd114e65a907918c111463478e02875b0b9c13c91b2872f006496486f50c8e1b0c71e428b806a056a126ca5f049a149c2958a58849b297c52a853b182107760018e4283531e041098217086a062c1d6418f8f7646fa057c11f026e02ba083cfc30c3503a63da91be80370064126801b00c6468a060c0c107fd03660ba93070b8e2114225906e816317f40ff911e8053006410a90f2804f1ed4368401980321914324864d0c7e18dc4a891d6803300a43fa80290032009c2bb4029805200644e54029804e1fb44e340218bf64a2200cc0190c7e193432486370c8a475c08384531f92008429f8fb7182a0e5a010c02713b21fec4dc4019804e041c32286490c9a18fc31b91d70bf64a243578fc9206a00a431f864d0c9218dc32291d7020e17ec9449035003200847e4809723b6009c22887fb139e24b44d6894b13ce14b422c807323d6356c4b3844705162362014c0190042025c0138451138e26fc4d8893f12461a6422c8b50804f2dbc01381070a8e258c08e90a0804f009c06c893f11be37ca013c0d9020e114422a802908a600845b785bd0bfa06a495087751a5e34440ff90b3226605cc0c7851912360e5c28b86ff004e1f0446480eb116a1ebc39f86d708320e548729097036a1a5c39888f71fca077448c895d12be2de43d5402796de17f469781ff020e03643ba8397123602c485985190abe03a42de913308a206a49508d73004e248c4d8895b139626e403980e30db63432013c0190052009c01085f10fea24d450192050f67038c2e345f18fea24ca2c2c4811acd06a62de80d9020e00640108095012e150c356858481fb112403740d9820e114c22a8021004e25d407e891b12e20f6c8f0855f02ce40d42f880d90ab2245c3d98adb21ae06a23d9ca670eea223431f8021049a02c43228027058627ac7638e9f060a368a2f8c9751236008401380fd23a618fc8f0824d0162191431b83ff057e1bd49aa85f1068e10dc4f582fb1d8e0b4478c47a189d23e523cac4c3203213c23c7c763194a0dfa3c1c7bb038643f45a284048823180c2088ff88ef706f44ef4779837a07ec58547778ebe43ba1f4c3d907d1046e0ff843302351bde18c86f70e791dbe19d89248ea3149c46b46018c0249fa3a7c55316d1076e0ed8f211e4e1c3479441db83b61c7c3898f2a83b7076c791473d9a661c6c3938f788def1c543968f748de31c643928f788d2740546b88fc112291a4634882d305b23872348cdeb05ae37c2342c0b30da634942f444ab8956292c81c8a508c4b1ddc67945f581c62e5a2f5c60124f1172e99083971c45171e95e93068b5b034c94b41a3834643520a8c15302a2003a2d3cc1b058516763078d9520e1166638f8f0c8b131a8c989458588a61144256457f811248e21bcc37f028e0de22b7c765069a104c3bb8b768a8b2f545d084271771143e2968c0a8a170dbc2bf424781ca091a27ed017111900762d4856e802b007400a44db8c0a4b7a26cc339065a2c3a26bc0e70c15045e19680e7022d0e6e10b821106f1076e3848f248237076c08d86be86b317cc1ac430b8a360c2a1a0c51f06810a2654b8e70850f0a1c1cd40678512019a1dec041276509ee28d827a829b0ef40a644d384aa17aa255c109132d1286090893a8913158c758444da2a6406a0c6c18d25c110ee13e8ffa885f1b3c599440381861eca1fccb9b24c50fa63b98ac50f490f263568c12877305d487d43a987b21d8c86f43a19bc23c7c2b48f2c873b1d8c210439999422fd21c9c7f317910e26303904b21190d561198ea086830cd407284bb022a136441385cb26650a6614c87a681370394038809a867f1fb4523430d883e0d52185c4590b4a11b4244427b88b217cc13d42fd84663a92068c0e70a420eec84e8839107a21f482a882b01a2445417e811686130cb45c542f5897611b428d88c5115a134a155c02f218d0a8636f81151166135a145c389108909ee236875084a3244c414824b80e64a7a123c46d0b5a183c0bd87710b1242da11fc7f5181d)) (q (ReplayFast.packedGroup 6 0x204c436813518e921b610885630b26162c25784ad132202f2409c55d124a204c198831f1715204e2ae827715111cf64898001008a216410885df0baa0b24176827716421f5c42785690f922c645a68d131892241443688130e7a133c3908c69095231aa5a6c563185e0cdc0858c490c1a317412d921f164d0cde35e833714912c662b185930b1602f425781351631244e42c82110bc2158c2c985d50b164ac40eb89131cb12c8613b8b20817b020c05e4b218aba2a243fb892495130ce419d8b2090b3441454485490bbe13a45a6898b0d5a21643554b4d951213a402291050a9608442b185930b1612cc5a88afb015a2d340154b51851e0d2a5a7ccef19fe1f6463687c510292d3692491b8951317742c985d50b1613c42578a8909592d2e14887a6969325143949142968b349c1668d3e967f4abc5dc4b33a03200041648cb887eb102c51943f387ea0fcc7fb4ad181aa2b4257bcb1508f92b46061802a8beb17d456880e715ed2c8e6bc8d5f05a234fa58ccc7718b615a463e46639c1638c41668dee8be3271c2f445778b2e164c2b18b188a4716342c8806a84c3198c2bb809d0952157c291826116650c4659183108aef198c4088577167a17c412f82d11cad11f623e8b3f05a20b647314b3f9df20b347494b3d9a3a0b446944b398ce601241174787a26e0b4442746d18cde23d20a2c1450161159e33788c88abf157c5b342f58ace1e1c17a42bb8bf63f0c5b440a18da61b4405082ba966709b472b82d11c992cb65ab8f0696472c8c16882cd1d112c8e72f82d91ddd283630480270fa913562b684d51419192e223806e869f192c1a745258f722c8a08bc52b022d0a8619a82a0848f14941234b13a2960bba49fc039256d18361098b388823085420844a1808a1282297c2170e7218fa17ac60d05e90946297825084d3074c1344793826242ba150c5330541033606980cc853f0a7c3c94499853e126223cc479127d273e1cd89ce8afb15f498346fb95a6298450280ed144d053631c82110c8e1bec5af40bf817e29d40a68b1295f7000456acad505920b4465e4ad599660b2c672414d829a2ab23aec10915aa1d7457d4b1d83a20df258cc06b005524ee24084871a760b3469147ef96322cb42048b1c8cc71fbc3318e5b05b23b6a331c2cd05a239da16ac2d51902321c16b8c8285ab0b5416982d919790b5667282d519651416282800119ca0b3c641462d927613aa263cc95192e1f2464743518bbe1774599866319c500567cd8015098d0d3e3ee8772856f386470e84cf1c2d05b615b8f2282c305b40b0802a856f0b647364125853a04941a4400ba01a40b41a78351001618b415b4b398152018c0154b378e1632fa599ccf90bd12ca665d85e8835f162c0d744118d061042428c4ff10a1017e19a847f0212064429f80c9273e016402f4b239f4e2d1a588c925147a116451f48a98f9a4cb2374d2a713e50e562968bdc87170e2c1ca88a91c121ba209dc1a10276081a586c5c10aa12c2e29885331489066e0cd820695972b2c5f7852b14892b2e29d852714812b1675287231d41281e3fb8a06952f1b3c1604a918ce61bd24aeca9112ba3c641648eee92bb0b5c4ae4a919e8a3b741658f06921f243c548871f1d463b341818f1695233c5475083031d95243e78c8ea506063b3a43fc67301491cf632e887e8def0f64433841283e3243c0f841db83b61bdc390873c950f0dd41b581c49503292c4fb4a5f89d230524b6c25f1d390196032802a858b0b144b64963858a258a4a8c2c51805036e16280da8f070b144a84027858a009a286c2c50a19079616281e4814b0b140524397858a0e5a31bc2c50c6d1a1616287828c030b1434243ff8c020ffa2d6c5ad07fd17ae2f583fe82370b1408d4777858a1dda06bc0d707fd1df6162877c94bb0b1496440c9858a0322066c0cd07fd296616291c694ab0b148d24a51858a46ca525cca907fd28de1628b4894470b1487a493b858a24ea374c6e907fd28661628fc4942f366c1ff44a5894a0ffa477c2c511dd285688e83fe941f0b146194a03858a2a424f3c2c5169d240e162890293c70b148da49df858a2d92474c2c511d10036162800c934b0b144d248f5858a23d24ecc2c51a351b8616286e089d70b1427549cf858a2d2a314c62907fd239e47383fe93970b144f149c7858a48f2368c2c50da126fe16291fe8da70b1436949b9858a2a024d8c2c51fa120961628824935b0b1492a4997858a2d52420c2c5108102f605e83fe93230b148d3413d858a04f24c5c2c520252616162912e92f30b147c942f9858a0be24bac2c51fe925c61628d248c8b19141ff46e78dce0ffa176c2ed07fd0ba617483fe85c30b841ff42e785ce0ffa175c2eb07fd0b9617283fe81a7034c1ff42db85b60ffa16ec2dd07fd031606283fe845f0b141174343858a0d0a15dc2c505750d1e16283468df70b1437d42c1858a0b0215fc2c5057d1bb637683fe8deb0b1437a41b3858a06ca1f6c3ed07fd1d9e68f87671cdd03ce07984c686ef085c108816707b60dda03fc3db00fd1ea620f87a90dc525b661f93370cde23d46ba909492cf4e1c35542c78002259c16482c71905259e65982cd1901258e02181cf1fee2cfa4b0c6891bf5257e79b878d1ead25761688ec692b725744ad8f2692bb0b2416b8efa92b70b4476640db8262) (ReplayFast.packedGroup 6 0x8f2115c859000e0dbc1ba8369009209dc0778159024e08f4170800104560c04593422b84e609c41808beb045608ec6638ccb186e133c2548cc88457337c1158c3b099e12a46704301888a0ac60e88c74847b33446588cdd19861f2411d82e1000108ee2f085df055a0f9c2028bc916361054191917f110d0566024800706ea177c2ea82ed0fad049e077804902b200043a68cbd000e0dbc66c8ce5088a0dd467f85950b2e0da409383ab04ee15743fe8cfd04764714139896119f108ee077804902b200043a68cbd000e0dbc66c8ce5088a0da409385950b2e0eac13b83750b161e943508a4f074a315c622830104e22c3a0acc00706de0da4093838101de01241ba823b02b20bb466c423b998232cc65783e7001645e20acc00706d2049c024815905da3392115cce90aba16542c587a50456338a0acc38102b20bb4666422b84e647120acc44507ce002c7f9412781de01241158277000e0da41ba836f042217842ef855d024e000420282ed19ca33fc65e8cd9199a11141f3823b0e862f245d28cf90d420e0c36a918d098d049e077804904ee001c1b4836f0e9a339465e8cd9199a1114093823d1929049e2c9858b2356461c25940ef80920b9a05ec5950b2e0eac2c587a519e2334c6638c9119da1f241c1878d1775015633689ce8093001c02488590422164c2c58055017a2bec95880ad10da048409885770966036e13f898a817b001c02488590b26162c4cd84b3095a0a3c0b380da80ab001c2c9858b16720154148907f096501560038b3906d20dd4108856100aa337c6748cb3198a113c3308735017a26446e3886504fe30ec67386bb191e238471640bd800e0dbc02a8cd106ea33a42ca8b39208219cc02488590422177c2ee85930baa162c25984ad19c60744689813111ea1e340f28c530a2e1bea02ac00710b2164c2c58055096612b40e881312562070202ac00716720da41b78859042217842ef85930b2a165c2c589911faa371c13f84af228a12840008405059232bc65f8c8b272a31341f3831316f5001e2f085df0b2616542cb858b000e19dc1b5837100aa03bc2598fa5017a049c489899b14a200042028cb1195e09fc35683cd07ce0eac55083c11539049e00380ef0b16164c259805519660a4480840bd80aa02f413b800706e2165c0778fa500aa0dac2f085df122640440008405196231846578c35079a0f9c54e8a770762049c15540ef81de0bb4003836b00aa03bc83f8caf19660dc433b8859042217842c985950b2e29544c8827d19160eac9ca88f5197e1a5432a864d00020f9c1838b7a81df001c33b80ef13b2244c57d40ef81de244c00040ef800e015413b80bd007e0dac1088563041a40446898c61196a32bc65e8c4d028600dc22783e7014603bc434800f009e0bda093c00b105d02f61738cb280ab001c1b8836b08fe08442f085df0ac60c64093891300021014689805515aa09dc05e815909520ac46338cdf18a6339467080370cba24142678fe310d10ac6000837106d6216415883e7198e33346278cc91986133c0878445147d0ac6000831915aa09dc2ef85e106d610141b88859056211146698cd518a233642678a3485632c5c51983251701056618c805515aa05641588c6b18ca318c1f3823a856308446898305041e332c3908ccc841f164c2ca85970b160f9c1078c550476482a107c3e7056221a443c885d041e0cdc11d83c519190cde66b838319250c16108803f0ac6017417bc0c1005508ee2228273162d0566671872119c901561088d13041a0bb44cc82c9132209f46338cdf19c633146298c8f006e113c0a180a300aa0f12093c913000e0dc42cb8fa50b16164c25784b306320844093834502b22bec6e384a105ee26e4545415998760dc46688271068a165c7d28277089629e2093c0010592049c13b85df0bc2001c1b5840506e2165c7d288590422158c2ca82ed0fee0564054860d0056241c027823b060a09c4222833714f2064c6364305991a330c12d83e7060a282219bc445017e282c3af86db066d08ee1648c37188a30e461883e705e209641c1874882b3001c2c5859309660dc400082c9042219dc17681270ac203042bb86890c7e1aec0ac872518890566164872518ae33640858271088a12da02bc5e10baa075a003c057000e0564436813518f9056602b8007122600046608ce905920bb467f85df0baa1f5c13b8cf1089e31bc01b804510b2165c0ac8c4704760d8c7d28cdd04e2064c2228a788477000467485e10bbe158c2028ccf07ce050c11d8c590c1a325c12d86bd060b0cec58b423b841a028c4828051101d056602b800719e2244c0008cc119d20b241768cff0cba31bc01b847f0422344c62c890510d2226c22d84cf19ee12a43908cfa80af244c000804510b211fc2f085930baa162c4cd82e7096612b483f828f01b6075c40181a100de0b445a740079226216423f833908a6318465a8057006e225c44e88852046208c410873d15f6001c4cc810910da093c0488121186a4604626400798c200040228afb0efa2664626824f02b605640038143195e0d8c65883cd132209f465d8c8b0cfe0c1411d473d98c232cc2ef855d0baa0bb43eb8cbd0f922fe43fd88148673244c00088590422177c2ea873d19be0b2417682770fae33bc3e48b2116320cde90f833706722c9a39ec73d226e))) (q (q (ReplayFast.packedGroup 6 0x63c237928903a248941ec801712b2268449e891f137625cc03881a4802f16f48d780d70d3608541088d7308de074491287990eca23ec00f82ef002e26a40d5846b07b24de401285fd251203fc0c790350426049c0a58955127225bc04d89a682971fd44b489db129a250c4f04127a35e1fd449740d7842a08442de87cf01ae0bbc3d08d7281af16f42fe88f11a5e074491280c587b20d22044c409061901e64f980790fea27f203cc8df13f61fec4f9406b80b200aa02bc75f07362462011c0231256015c46f893080af1fd449040238ff62482001c2e700060a3c005c12f0695000e03c81b100060b9c4cd80450422177c2ca81d10016008c1688001107602b485d8577010a1faa011c00303a2266c035802300f21574003900b19de336467c8c4518da12140c98ab08017008c03c855d000e402c66f8c3b068a338c2428ab080070b9c035805706ea0da400580d70112000a05ec279069101ae83f82e90ce608442b08d75107a23d422883470686047c11380c30aed008e03585e10baa075c01182e9010f04cc1a3406b80460dd42ca82e90bbe17543e9887f0fc5008e01183690aba001c805802306d644dc2ef806b0b2a0b9c1688001217602241f887ea80d7008c2ae800720160da41b5884e804701e410885e10bbe17540228087001603142028401107602b44e1857680170b9c4cd804500f2001c10885e10bbe158c2c985970baa0dd43eb84050802002c41d80ad217618cc01589d900d6047c0428167029631ec2ca858b0f4a1574003900b024e008c05e414b8b2a165c1d585df0baa1f5c2f083511886332c19b8a311535008e01187091a021e3466d40238b2a165c1d5814b187230dc618802302b1052e24286dd181d049e671870919cd021e17380890002021c1ba80d705a20ac206bc5950b1601e44cd87a50bbe17543eb8089000233343ec8ce519fe0f9c3e28bd6810f0224000899b00f21574003900b018a06bc06b8cef19b231b46668cf9188a12140c9808707ce2a7a06bc2e705a2021a062d26906f502261738045042220ec05688dd137e18cc4ec8576810f266c03c855d000e402c2ca859719a244dc66f8cc519c619dc8089269075a3e1461d83450756323c2428383152901e62ae800720160a34022899905ce4044117836f06c618cc00582bd00021e1c2ea85e106de075c2ef859500f2001c2ea828d0bc20b9c1b781d7026621cc022822f0c660d8c00582bd0002266c4cc855d2016021c6778c6d199a33e462b8c4502860152043c2e7051a0114117863306c6002c15e800106de40444cd855d000e402c168913719d233146338ce318a6050c66f835300aa06446dd8c3a80ab113c01b82e308be225a005c5e10bbe42c42024007800e002c11e897505260a540a54049924a1dbc184400b8016001c4ba823a8017001c2ae926300160a44189834704ed002e0438007009a08442b1823d0672002c1548089015a00aa005c00b00921b7402a8cbc810f09fc13e814a80bb4afc5668a4880171574003926300164414003897500920a4402a81271979002e0058371000e01342ae9263042217842ef85630b2616542cb858b060a12d4191823505ce344c17080d7018a000402e857f010e0dd41b5875f080a07dc05f8cd118ca330c1078cb08647162c0058371000e157433c85610b2a0c8a182c00b06e2157400386790ac216542c5830506471e9c3b643058aba001c93184e30bbe413a005c0070aba498c0058325052a25d4882423b8aba08ea005c00b064908d6003804d0aba498c108830480171574003900f001501262c9855d0b16001c1fc897506721a9432a400b801601241ab8d6f000e266c2ae926315f64412024c23d00160da42cb80070aba0c948a78fa5093a1584931867908fe08442ef859512ea093c820827f10ca1a9414886bb09b60c8c11a83390caa012219cc55d201e2bea11ac55d18c233046458c35079a082c029802f00fa2b0c54d894f157e206c3a287410c5e08d45474323864632c2192c007009a15749318211047a0c161828974864733442ae82d7201e3362189c5930b16152c93b43058ac6162c06184e50afe00aa180cbaf07762aba11ec55d000e08ee8829262801715740039263220a002c02a8007045715748074055800e25d418c804d0aba498c33c82110ac2158c2c58afb09ca02b4015857f00931044387400b800e177c2ae85930b2a165c2ea858b0092002c4ba904104560fe402a82790fae336466687d90756056464a422b800e01242ae900f1979002e2ae92630bc2177c1f682e7196232cc6578cbd0e9a000420283e71792105413b888716360ec40054049809232c417380070cf208aa024c0070cf20124093822b80aa27640a5415987062eea093c00712ea1b5c026855d24c619e410885610ac6162c57d84e5015a32e4015857f082203be3868cbe80931b5c02485df0baa1f5c2f082e7196632bc1708001080a0f9c5e4404985ce111c65940078bc2177c003836f06ea0da4024827701de0564093823d045632cc657939305c2000420283e717922c6c20a83b10016221a115c00706de0dd41b4804904ee03bc0ac8127047a1b5c2f085d5045608ec139827104b20d442638689074a008e0118c46847708ac0ac8127009209dc42c823b0db62c7a11dc00706de0dd41b4804904ee03bc0ac81270602) (ReplayFast.packedGroup 6 0xf641ed8873114228440388a671a91019682885e70bbe005c3ba88771b5e17041ed836700ca081a0ccc017116a1aa409190510fd2088c151819910ee0dc46d74199916a005c091806f271a414411d85d90bce075c2ef88410fd21aa411182a3061e212419a80450f6e066411487c3107a0d1c570868f0aae243a0ccc7e920a2005c45a86a90246088c1518775271a22841178b410cee17148cf8198861f04cc09a895b023a1ca48f8419986960274038895d03321512151c7b70d96235c43383d08477005c45a86a9024641443db87e90d9608ec111837506de1bdc209887707a108ee00b88b500de1aa4091877520a244143fb81d1137a2124299823b26a6156446b81d48477390c71c87c7087a2ff2091c30f05d6005c187806f0246112411d864b1e061fa482887b7116a1aa41518f17271a0c4420487750ffe0f64450869d181a36bc882910886231ffc7084123861e0bb418782eb02450a8e333887a8247005c45a830f20a2178c3f486cb05461be406986f3257235cc4de924b26a64994091890d0b8a2c2c383851121860c446a883d316a50c4634982a511410c3e82887e90d9622d4548830e84471fa49c68985002e01bc45a938d05de0c4421e832504460cdc1c98bc4866f22d42058aef08562e42111c223068d0c964d0840b13910c3e9d582a3a20a4e3418784e90fd21b0c37a89a5019e0ea41a58b48844f080c6b28f5f090a3d8a101c2031ac6121c7b04203890616120a6c215029908061fb85f083d70b5451141dd9d960b4478540f985ae0b446ea40f581f203d20c5c2c91a8106166ed82c91bc1047608e895b05ae0b4438f8eca823b04743938598823b3d3c3908f0a81eb3ba407a8f2c81f33ba416b82c91df903d61688ed081e318c4528409f9b5636942b48d7c80e327e40388ab281171704045809e811b080410140818a620e52015c01707b20204108822704ee1ddc0468985066e03d407880f9005604740f58a87019e4e249d58551162a077208ec211023a0612046c27704221dd421981c91396254c35f81f906d61b3c2c883e881031fdc04083d90eee005c354811f064902061ec8777004a020417c82ee810328dc52e89030c6e22b470182a30102023407c818a866f0844192418ba12210d40c5864e864b07f435c908f11650c8e28492fc838b070c303892280cb071449680651269023e084805d17222ff429d89c90af62fe42d185ed246a2bbc8f48aaf0c263f7446988db164e3e84416832301ba039c5f9808f25762f82047c3d90eea170482086ad1f3a11cc44f873f0ea620f42b58f9b19ea3e7c22b85dd0c2a023c49a432397fa14ec2f685a30c150c4e4b886d321ad0c363f98bc4810f409404382ea861318f4358430588324cc44f542e984220854177416d929605b4169c2d705a63a4a161c52b0a722f6a15ec6c30f99080e52382030ff229120e3c1d7038e1eaa158c0450ef90a660e990191fee464214ac91d167a0b641668d4085272f8c0728ae4847b2f642908bda847710f4037423583a623a2107ce5305b23af20d7c20f035e0fd4524420f880e103451d8bd10a522f520fbc7cd0fc507563d383730f3d06c6304933712a106be9b8853725fd007e00f841b15da10a45d641ab9eae27547a640498a1a427c1028346803f106c5e340178bfa34bc85985bd25da01246e7801f002e1d8c0d587dd018a16f40248dcf0b120d220d5c7750c761ee4493834902561b341a380d707b21e9c06080d321ae4c6c2bb41a1851a2d2a093c3d92171035e14e8298809317f4093801f002e16f430c804901ae068401282ef0ea61d8c41e8b13271a326426e83f68343049c06b82ef015a1dd49968b470f720b0a0acc9870e561bc206bc5bd003e1dd43f3801f002e19dc3a985bd024e34bc02481590c7e10e43dd84210d06035c343886714a216b421b41999a9a1f1c6a241598f7214942f290d68093049c00f80170ac235d402486690aea10440128afb04ee001c1e84049803e1dd42de87a706e2177c2f085dd024e0124594871d197901262de8d75024e0bbc01280ad058605943ba87a700920f648c640498b7a18646ba812705de373c2ef9051004a02b41618433207e0afc3ba87a7002e012406985768093373c2ef90511aea049c1778025015a0b0c21982bf075e1584697801700da068402488e702b101262ae8dcf0092177c82884191aea158400f801720c21ba40ba85a9033220e47f29307206e1d8c41e4127803e16f43d0812682b34194195833b140d052e6a2896d1e01049e3af8d7281ff0094589401f9b9e007a04dc4bb01da147c834401fa3fa0f6400f40258d9e1b0c177401f804a007c9bb809b20a22d1c093889307a20bbc1f8837d03aa0744697409b804a007c9bb87bb0f72026c2de85d91a5e1ee43dd85e70bbe009400f91fd26ee232400b87df0296035c07f414b9ae6199c50c889107161a1c0f48436824f2d1c476889307a218cc58940ff962610dc3368b5a81af07a458986870cda249a04dc7e911260f445894025a3fa04a49bb401f88de4ddc00b88d70d5a47f4353842106921a8449385bd11921a6c6b98775003e0bbc2268045000e12649508268803f02b421740178b7a085c108821501ae1a6c8d78d7305de007c00b8b1d08dd007e0999110802f4de410a82110b7a035c34d91af1ae60bbc18c90350bfa)) (q (ReplayFast.packedGroup 6 0x378c7a8803100a23d5c32c831b05023cdc0c9822104d6214c23f848510463d34145856516b90c6e7408f570cb2093c6b0803121da36e2179cdb91d020a5c1a4829700de40d403c8031049e38d40e88de303263cdc14d82811eae3acc32c8a20858f188403742bba2d23aca14bce35049b0814037424184ea099c7ab898b1d01079623f848508ca3d320e7c2af06423b144128f0e8383443c2fd88c10da203aa0a9c5fb21fe03aa098c561058e0854364863e820f0b1c86b8c7e81e71b9c03483470d9203cc37386e5038201a636486e701e6004c09b8c7f0c8e041c0df88b30026048409881c3037a03cc37286c30d8a26640a981cf00d20904262843725b615420e7c6e50c12148c0f2847b039d079636186e50c1213140e7c61d0aa1054e2a7831a820f182480c8013020e048409b860901e6075c37286e70d861b242c982c7098a001c1ba88c90aa1041e30480f303ae010c36286c71f86004c37286e70d861df430e8cf481e7004c37286e70d92182409a81cd203203cc28682c681e7164c36184a1000e3eb2009c6c70d8a020c0094091839e074408340838c12187c0e682ba80271b1c36180f315061b9c36486c50c1242b48078013039a0a647e18593000e0b1c25684af02660a741a540138dca1b9c36286470c12020c04888f7037a29640f2801305e5020e07990ad201e1b1436386e509121b0c54186e70d92191c3198a5102a6031c05d88b31efa020c521925b2459054e126834b1289024636386c301e62a0c37286e70d921b1432386090122296412693410cc601143d5409181e642b480786c50d8e12243618647018e02ec0488f7d095e162c8ee831a81e71b9436386c30d8a191c24480f30d66191c36286c30dca054c30486e70d8e12240798297037a070c18dc993158d0a5e364901900062cca0a9c6e50c8e1b0c36286c70dce1b2424480f31aea435c33140f381e6031c25540f3962a03cc255412d826a1a4207aca4d1b41007e355876901ea2bb4096864317f61aac3d7913b0d860d943f1801f17ed03d64e28bfb0d561ebc5c780f5155a1d5c1b288f70b562fdc73c8ad70bda14ec30988db105a182c95d80dd01ce2f7c98e8473107a13140fb412d8d5627143e68153025a1dac5fb415382ea03d4556412d97f6168c35587af0fca10643f189c50eae20f45c7930d263903d65fd86ab138a1ebc30487d3227619bc3bc8fd70eae2bb45fb85a3003e1f8c41e8b8f0ea24c7200fcaed138a1ebc30487d3227619bc2ca877f0f021f343248bad20321efc5f4817b036a007c29890fa81930ce406487d10d561dd419240c98fa21aac3ba87e300de0d0c1778afb01ea01143e2831b066e2ff4096857b1942212419a815307b2104c99d9041052e2abc5f093a90192073411a415385de01144ba898b02a6256c38e83a086370d0c3e886ab0eea1f8c037806515c210c44798345231a22844a3831b04660b4475243458fa21aac1a18afb0eea1f8c35483d90ee6104c37b86830d9a04b486b81c3071207021a1c7d10d561dd43f1812d068d0ce63e886ab00ca1aa42ec85df0bc6179c03887df0f761ee43db88410dee0ce41a580c7019e04cc09b811f03ae144c0a98af686730bbc4c58158866f01bc2038310864b0be43f14153845e0dbc245412d8fa21aac096813314ce054c5b9412d8fa2033c4de80650d561f7c03782ef15f64ea409a812d03a2435c13492370a12498c5218325185211241d082d103ba133c764432596c202048f8431586ee01fa050c5db0bc2070c050430f87b20d2a035c03b015201aa032c0650d550a8e2d38a851ae908ee36784fc84473c2c6568f1083f318e432386f305d1071e2728047132d058e0608163038d069603981a483c71b2437a415385224c3a09cd37b1229048e349813912f501c646b8dae80cb414445a80170fd201943f987ff00e2048c57781530ec632843f987ff03e62abc2d5873f0d521edc41e93150a4e2b842f685d912ee053c3bd884900ba135a0a9c76500e1048e3f490510f6e005c45a86a900e2054c9c680650ffe1fcc5e485e70bbe176437f87750376048c3b085b7107a2b8498a92fd0856149c07681730b02078a0a9c66910f5048e45a80651942005c09181f902a61c8c394853b0e5e3c9c7238133109107e603287f30ffe22d465081f917c2414400b86a907b621da0fcc0650eea14d40a9819987b6456a0a9c5ed271a1ffc45a87f317922abc4038b9080e34e3403287ff116a1fcc5e480170d5241442f38775033232842f68071082636bc3cf83af17c2171429a8aaf02a62bbc0dd817521f60c542148077175e0f4c45041538a6a16442f68c3d03f207f406e90e31092235446d906b00e6229c41685830e564baa038c8b500ca005c3548199194201bc3ff87f3024641443db87e90d964e3434b887b11ae219c15186510cd62f8445082230a6a01c4577910503e626f4557859b00ee19ec0a987f713ea156474540718fe61ffc5f08535002e2f2403891051379066682885d90eea1d8421085ce80e3438c4688fe50bde005c4558baf11c62abc4038ae080cb005c45a86a920a2179c2ec87e90476075c0cc80d3220a03043fb89bd109214cc032839d11ae0a8c1bf855900e1019645a8017109226f403790510bb2179c0eb857b0d5201942ac80710826110439f8bfd17ea2f743e391ec80e3) (ReplayFast.packedGroup 6 0x185c0858d61007640d414b803d09fe4a242f480970fb6016a01ec00b1e1e00a46dc8e3503fe00540028f5b052e339481b8331088644140608f4510a200d63ef90d6805300a40ff8e34805300540028f5b052e40fa00ac00b1e1e3d4408781111b72358471a806f03fe268a005c2971c6a00546b08029068e002c7598f3704be014c0028f5b21763b941738e81006a3d5c01e8db9010a3d141818385046e263442d403da0e604347a686531ea100a614b8129002a358414b80291d0238d40028f5b21763b940058eb31eae0d1c01ac2630f7a213481183bf119e27bc6dc4029851a00d200ac00b1d660a5c1a380151ea20a5c1a4829d1d3500561738e81000a3d6c85d8ee5052e339400a8db9005200f404e8b431e9a04f4839403d8952127c7ab90771e9900a6740824f0c45005602c85072249002e04a800b1c6a00147ad89891ac20a5c05e89f11b720144740931b1eae1ef442a881f06920a0479b824f220a034c0e88de30c5611fc24281951e99002e04a80051eb626246b0868f052e3d440868db91c6a28a46a88d5305023cdc14b910503a207cc0ff88171bc500160058f51007a005414b834b00163d4400282911f0d008e0c980aa802b002c7a8800505ce00f2005c2bb000a002c04a82da8017002c0028ee5002a0a34147829104f23cdc6b08f571d661a04029830722ea2184431881f111e008c0148f4d0cae121434f862b12be378c1ba8f5c8053002c002804d0cf207943158de306ea3ea47ae4023800a3b9400a828f1ac209e475983070522132c27281aa8017002c1278015800a0a5c01a400b801636e41278005052e3c3c0148f37002a3584028810b0482008c170836f1dca0d8c6f1820d01460e8c797802f007d005600280451e1e002c6dc824f04221bfc14b806308760274759825d1eae12a47a8801509e9018e002824f00523cdc1b88f5d052e06440cf8de300c60b84958897509964bec7a6406380523cdc0d3824f052e0014022819d1e1e339477280631eae097415c8eb280c700a479b819f1bc6069c1278297000a01140ce83711eba002c6dc8ce50cda262c14f84990746363435a88691e9a11fc8bd40299e1e093c139827104b23d5c6b091851d65002e002800b0052358201fce4f10d100a6127829700523c3c01ac34b05cd00a6022824f04ea096c7ab8eb300c6464c0c3860c8017093c0028297007e491c81a806e800b3a040058005006a00a46b08059049e33948458f5704ae09b41438eb2805309bc1338255005100d60598eb3006a0bbc005829719ca029c4d192571ac21e0c04c40a781663acc71a800b006a02a417782e9000a33940f381d30366441404c83331ac2016405340b39c6a002c01a80a905de0ba4002829719ca018c514810103ce1404053d0d712e23a641fd80cc813300d478780051d0238b4405828a806b00d46b0800500163a0437f809505160b744268ee512ae3acc279878b1ead025614b834680831394023877c806b002c0928f57052e0d1c7408659001600d479b8297043a2134811834905063acc4ab82b313a63b9201ac2970461001600586ff039235840028041006a416a020cf51007b1c6c7874035852e01644cf803b13520b1a002c00b1d023cdc002826504da094c014cf0f1eae13cc7594005801607246b08f3700b23a0414b8ce5007a378c01a8005016643e404a9369043608847ae86510cca3d34251914f0082029c2b98571005205f434381ad039a18b204ac1c91ac2002c84c8eb31d02213481182b313a50016740803d1bc600d40e48d610dfe416c1778297000a0a74426834b043500f679b800b0392358402c8e81052e00f41798f570636213404a82ef053a02641a584a3217902560e48d61007a002c02c86ff213200a47598141028e3cbc1c180951e1e08e442d826b200e189a04ac059007a00a414b829d02be025218dc2f31eae07246b0803d001601648118005213200a4759803d1e6e002c14b831b06da3cbc0af833d248e0a747874005a01a408c00582971dca0bbc279829d1d660d2c002431b87360de403542f38e263d42135c03d1d020a5c10e822100723d34054904d02ce137c8898a8303dd086e10d8e80839343e40e4826b1e1e002c74084f31d660bcc16e8ee485e709540188957109a086a0e4cf5104d63c3c87c8325001633944df86ff052e02cc369865b039218044bc863309e63acc0298e8104aa00c459a8f4d0cca120c18d8f3705e6250218dc29706350c96740800b09e63acc12a8031052e3b9405582f31e6e0c6e14d834a81570c1c8ba8861103e014c05542f3832642fa005c00b05771c64787428b8f7a087c7ab86531e990a1e1438f3684d71c6c7a8400b9b723a0414b8ce504d6358401d800b05ba3b941d188691fd6217438b8f5105760a2c759909324560a1c7ab849f1e6e19647a6826d00723dea15dc24f05060aea145cce522d204f612982571e6e1e4c7ab400b8dfe09ac6b0800b027a0a7482d413d84d635846dc8e81052e04f40058f57049e0a0c32c8eb305e629641de828a85e7093c6dc8eb31d021394145cf4d00722882135c06d1b723a046b082f3021a3d4413582dd1dca0e8c4348feb0f7a3d5c329893f1e9909ae6b08db905e604347a88e8100620a5c1a5826b049e0a143298eb314263d32135ce811b723584179810d1c6a0a5c1a5824f03a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee03287df0d56012c6b987750d520684091919b008a04ec0bf813f15c105fe0e98f231972077486b82691efe1fdc2848935040d04ee355804b1ae604ea09fc6ab009635cc17887251df104ee72187251c31048e355801907ba03f43258f0480971aac3ba80650b16012c3dd8433265a048c89391cd027e09a409d413f8d5616342c587750f3601740bf819a82771aac2e08123162a154409f864b1c51048e355877500964cb40b285c10d521c0c382834f0fba18fc37b88a1231a069c091926508260644336855906922dd2091c1a700ca012c0b286ab0eea4cb438186a90e0a1f741a786f7231a228431f84330b1a162c3ce805d0336064409d8673024621aa0d3c6ab0b8212ac37c8190833f021428841918d56012c3548775265a1c0c38281858fba05fa025c6ab0b821aa40c2804b09562c540c8817f033b1d8c3a9883d168e178c23c41918d5617040258b15095616443ba8065239a199c3b1919f0b9a10da025c6ab0b8216dc02581850eea26f4037819d033e473433986670ec60ea48cf88a1034e06443e28e951ee6095c1378ebf230e35da0d3ce8b1ece095c1378eb9230e35a20cec6ab0b8216dc0258185137a01bc3e38191033a192c79f879d0e3a3d9a0cec6ab0b8216dc0258185137a01bc3e381911c7617142d0819d0731067e35585c10b6e012c0c289bd00de3da40c887c51eee1e6c7a084470329064635585b70b82166c61484590321012e9318df908c2012c004846306fa18d48cf8a68833b019420c871d0db62ff45e48aaf17c2438c46888d51fca229c838848f15de01cc0fe8848827f1aac2db85c1137a04fc72181950e3a39020cad0530fe6166a0c2c6ab26a6061409041918ffe30320c5c7ff158104fe3558775239a19bc02e926482771aac2e085510eea4cb4382870300ca10cc0b293530d520d3c3ee883d0dee22848c6817f24ca4ae4339805d027604fc41b41858d5617042a886a90e061c143ee93530b2201943ef85cd086e0d6c8cf883d0cce05fe06487f682431aac0328b4702fe1634586812115b505fe3558b470bce17646b980bb0fee04dc09a80c912e2312c0eb417d8d56019435485550ab205f40bf8b4682fb1aac3ba86a90e061c140be87dd235905fe23985d90bce01c443b8adb07b60fba0b5c6ab1ae61aa400c816b0aaa15640be8b4711ae0d240ac417d8d561dd403286a90e061c143ee879f0f461a9c02e863f040e07a42b0850282d722843558d73026e1fdc09a8b6124b9059e0b387f702ca23cc3558775265a2b846b986a901922d8419087630ea620f42a881271142463417e41678d561dd49968ae11ae61aa40a383d90fee0ea482f87a716c20c843a986ad1e4620f422a414782ca23cc3558775265a2b84450918d064e08cc562412b80de1f1c3f98aeb018a1f1435586a902563ddc3b18753107a2fbc076811f1b8904ae03787c70fe62bac06287c50d561aa4095813f028d057e59588c2828f392c6c587630ea603b441e8bee818b212410380e3065a390c70e812b1b1501de3558d730fe601bc3e387c50dfe1dd43548bc50af6102c1cc8b8d0fee212419680770e061c143ee87a3018a3cb203bc7f3171a212419686ab1ae601bc3e38775137a15545f78f2311fe0d245ee83d901ae0f2200cc6ab0eea26f4354806f0b8a35cc0af80190f8e1fcc8f4807f02ce0f6c4248b0b0f1e417c3a9883d0bea051a00cc01902be01dc1cc86ab137a2ff4298816b23d22bba0b5cbc903762ff437f85f30d56171403284190d52438c87d880d11a205ec82a88f30a3a0f544718bf30c4a1c0c3ee416980ca10645fe931522c62bba0afc6ab003201940b38b470bb2124c855843680ef05ac35540198d5617143ba86a90f764cb40e180770aba065c30181690d9a0064382931080ef26f403b8b0b109205944798ae100ca10cc1cc815f17fa48d4577415f95c226f403b884916161aac3ba932d00ca10cc2e28d730d5201bc3e387f315d6038c0a3c5c50eea059c1ed878f20be1d4c41e85cb0aaa371203bc3150d55019e2d58aef02ea4c3202ec05d0d5601dc33383970f3a44146b9405d8192019c03b86ab079e23cc1ec88a100ca2b844ce82330fee299c02e8df480cf1aac03b806f0f8a31f41ec83cf114223cc0338dfd04662b8203bc6ab0eea36bc2e7879f0b8a0f641e788f3114201dc1cc81470fe617b45f08911155d051e0378bdd17fa1a743e28e4880ef03f43fa87ff1582303403b869d1c3636ec68c413d866a4a6207cc0f9000a375c1658ddc82533b5c1658f00824b04940c58d4c824b0b4416b8d3681f303e40c2410f855646843154107839a0bbc0228afb02b2256c3ef872b0e521c7411a8f2281ef30fc0e180f682033d3c77b82cd1d21033606780bd817a441427087af068e041a048c0b109d2138404840bd8c0a03aa059c0b31dea0b3474740b385b20b44730408389d2138404140a789d20bba04ec7af010502663d781c102fd025e2959020812b10641fe89ea80c7134c6d8403f8426090c48b403d83864064454403b8a3612ec236855b0be6116417a4029965a3a7200ac76d114a478a005cfab2605001603785fd002a03ac0058005052e2922005c00b000a0a5c19f40158fea01bc00585fd000a0a5c3fd80eb14dd002e00b806e800b01bc0028f5b19ca17f40058f0f005236e471a81cd002a) (ReplayFast.packedGroup 6 0x73427084e9040e44fc18782010a22259c0d7894480af012c004860700321dd40cc802b00ca01bc3b183970186033c0e6820712ce0d1c151810680970064015805d0ec60e5c00486070eea019435480c3019e012c03180570f72130c0de91231f86075202bc763072e018c31d8927152e015a031c2c1068e4ea202ec01900ba104a02bc437068e467c37093a88097006400480cf1092181c015877515c21eec996910b063e0be41a393a718e6258a01ec0c5179100ae8828008803f033c00440198012285c00491f321ce0064375860501aa08bc50180cc8013012c00f803d0ff6002460c87af0c1244ec3e9866f00562bfc031875700ad018e00f803d0ff6002403782c5080e2f4a02bc7af13d21294373883d0f9a2e7c610851f12fe12ec07681bb20d22f4c0bd8bb68057007c01e800922761ebc30487d30cde1fec4f48c1901fa00ac0de8061173e23d43fb8a6b23ca1d5c0698533107a299496b8c210aaa12c4073806d1146487201ec7ff003f0024304803d0f5e1f4c02587f9003d00f65f389c10012182401587af22761f4c337804b00ae2bac01e8bef0a3e12ec03186c311ea1f347fe80670b8601c48218757204e1fdc2e592f680e3023407290690b0e05ec7d98bab03764b4a033c6090f5e1f4c89d866f13821b0c3e684bb0a3e2bac555817520d203b45c64063801218243d787d3227619bc4e087e301e61f3201ec057001218243d787d3227619bc4e08063158e35d401e899280c718243d787d3227619bc4e0806280af002430487af0fa644ec33789c1037a015c03080638d860092030cd750fc640643e640579382002430487af0fa644ec3378b8d020a2eac02b8bc5084e012c5fd877117ce01bc5f787010ef223dc55582891cf205dc19680e7243a22e445e888110e20e1a02bce67086608ec35f402b809600ac00487af0c121f4c00f87f9005600243d7805706ca2fd202bd13b0f5e18243e9873f0dae2f745f380811f7d00ae3ff80090f5e1fec02b83650055015e00488df0a1e3062015c7fb00121ebc015913b0c121b5c3e9873f11be30647df8c268097237c004402b8ff6002446f8c0a804b1c1448d401987b2015a004c0090a32012c4de86ab0d520064012802b033a14c4967402b8d56012c00c80250ec626f40048533109214646b980fd0c9615ec063806113fe2c5415b802b1c56133c713402b8f3204bc25840258d561dd402e87a2803326f40048531003226f40048533109207f402586ab0eea0194354851f0a5a1fd46118c0d00c239143cf87a300e21a9c1e78b47107a10dc3818308803326f400486ab009635cc3ba806500de020428f85310e46049c5f78bfd00c21f143cf87a3133a3b041e7905880131aac025800901fa192c00c83db062a05f401283491e09006600480fd00961aac0328019086610d419b88f315c200ac03087f70aaa0094450824506920d52015c04b0d561dd43cf87a300ba04ec0fe817c8033006400489bd0ffe1fd40c58b0102ea0c443718847117600ac0308c2324fa2b82030c6ab0ec61d4c02586a9033a20f4090817c80571aac025877500ca1e8c1e78436803326f402586ab00121ffc3fa8b010eea1aa4570932d0056211c45d927d18461c0c38287dd00321e7c3d1817d027500ae0b288f315c200243ff87f516021d1c86a8c23109200663558775265a1c14381804b1ae61aa40c2400980ee019c5e48bfd00321aac0258d7300ca1064354857b1942031421a88f3011e21240158121168e018404588770012048a015c6ab00ee019420c801900ce2f245fe857b1942031421a88f3011e21245708aaf009635cc01588a1231a05ac11983b71d5204ec03140c5955e2ff457781bb0771019e03b8bfd00322abc02586ab0eea019420c86a908662b84996806717e61c0c38287dd07d21e7c3d1816b027501de06280d700961aac1ec807702d6022a06bc7f30d56012c6b987750d52417c3d38669018a0d3403b8b47124e21dc351800920a605ac06b40c580de1f1c00c86ab0eea4cb40328433009635cc57087f315d60314095816682771aac3cc804b1ae60094045813f02761aac1e7805d0d56012c03288f3086e07f403b808f109104fe355879900ba019447288a101fa1ffc3fa813b079e10dc0fe8b3f06922b1209dca67028d022e355804b0d522d1c04588d70f32055c86681238d56012c6b989bd01ae06543ff87f5103230a206bcf690e163daa045c6ab009635cc030c0610e3a1c2c7b840619eea1c447b740258d56012c3ba86a9004a2d1c3dc87b710ce25f2012c04b0d561dd40328061004a09fc2ff87a6804b1aac3ba804b00c2022c09f80250245022e14282810f4d018635583a900c1018e75e871d1d75018603287df049e1aac0258d730eea1e1403780611d7a1f1c3928ea10342035c1078e531a62401432f91591092214c41a871d1d761ab421c93831d52111c04783c680c301943ef86ab009635cc3ba86a9027605fc23e82ef200a035c0318191033602a40308c79011649d20cdce431bde345c70584d31b110646103808501a603040e981cd03d215dc49a83230bd1018e02586ab0eea35cc17780d700ca00641ee864b1cea3d047ed8e291db20214031417f827e1b3c85d81238d56012c6b9806502da048c58984330fee081c70c413f8d56012c6b9806f05a62b843fb832d1091)) (q (ReplayFast.packedGroup 6 0xf9c79940bd919240f4337873f02ca28ac3c88f39121220f482a927d14810236464903d0cde1b5c39f88eb083240d403c800b015e1bfc0448a01143a05d405e8a33018a2904010883d011a00443aa8a3f0d322494296815f14c503160dd88af24f6004434d8a3e817b232481e866f001640d403c816514560eec0a980bb01ee02f447a40af8f5e1f8c6ba89930f7e1f32044c7fb0017291c49480c5206a01e40058089147202bc21a8a05144e05d4371884711761fd453788c90f5e20143b4928d107a2984457927d00221a6c52d40af818a24a4523809d0ddd02260b2800b818a40d403c8929148e28bc1d9800b01122b5c0578a6f017740f425286e70dda232452581c30bfa03040a982eb2202018c1b38705196202ea057c7f5148d02265178a39015e2814062903500f2291c1d9892915ae10dc044809d14dd02be523800b018a2a04377400b948e002c51c8a27068e278c057400b818a40d403c81770bfa24a452381c30f76046c50287f514de232481e866f058a1a6c5138061118a00440058a60818b4c7c53540bb8de613248ee40af880e0abc18e8ec4813b40f4464866f1ffa0af482e4099825e0bba049d00917fd02462ae80072015022e3018162810f1cdc39d837a80ef12c4008406781260042032ca830021002e0058ca6809735746b283e3120100f63d790f12539006e0a280088023002401e801100ca005c00d843307ad006e00b803d00ee01940a283d68023004401e8009002e1fec5e54011810e00f41f0808b0132002481a8017016200440338077009602ec1a389e3080e006c7804077813200244758017007a27443f889cc80cf00f41da80768097022c04c800903fe02c402180c11266058407d80671829006e1b782ee8023024404c800911d6022c81a81ff002202c4021801707c2012c01e924d2756492c17582ed03f202ec00d82a5106e0f7c53a87ef1e01024604c800914be0f8404c800903fe44140618091138e00f42038f30812300f404c8009220a101c47585fd002e024400286dd01390266004803d00ca005c1eb408b87c2015c004820500ca005c578804b007a1fc4579843725b5015e02b8009019e02bc3fb89f70299015e02b8008810f002402580870079015e02b80b0810f005c3fd8bb080cb00f40328009002e1fec5298017007a08143fb87fb013208fa032c03d00ca002481a80170ff62ad2032c0650011020621281f480cb05d401e833b0096005c043808b17962ec445583b3108e02243d488bb181e101c3d788c9142a02046028b9324fa0192043c03d0ff6063c0e187bb0bfa005c01e833b021207640258bb10846031460788c901d619bc5c9806101c6435437f86c3108e21bc18b82ad1936018c1b687390e0a075c04385cb189a0a62062c7f50079012e01e87f5009502ee01e833b0656287a025c0bb00121ebc3c090832092059420c928d0dfe012c00b803d07ae232400b87af0116294c56b8b931796020407181bb00ca4ba44bf82af142a301205dc03d0012005c04ec7fb181d023e00b800881171fec01e408182121824040803d0ebe2f2c20380eb0dae0d1c0e78b92810318243af89cd011603aa03dc5930bba31e4675819f197100f6004801700f62b8c81a8aa301022f640478065007a28f411e81750976039404e8be10f5e41a42c7874e813b1fb45ef403d97be08143f6803d17c1023e04085fd135e005c5ef87ed17c244ec46487af0cde023c5de81c3058a0184373870502a6018a047c08100f62b8c7e48a3d170a038c1968183037610ac948408b8dce129438289168103022c040808d8a7e130404e408180f62b8c1b08a3d0bfa26bc03282c3011603ac37586e50f9a3f7c37f80808117005c7ec8bde810304f4882407ba6f201ea03fc40b000901ee5ef85fd0fda2f8407587af012227da03bc3b3156901c606982f680cf44142a9406580ce019460440678ff62f6a032c065002e301a032c6110011018e297864c80bb070c32640578d7202ec0b0404b840a00f604c87f68057064c70a81d11bb9007e6ee921102860dac77f401985de351402880dd00f628940e88ddd242218ac1b88f008013006400486ab005603343d786050fa60dac01e8a4b0d0a006400486ab005603343d786050fa60dac0259141209e1b9400f87cd1ffa06f406a837113321eac8008436809700f400c86ab00121ebc7fb904e807b002400c86ab005603343d79141209e1b9400f87cd1fbe18143e98a4b00de165c2f083a70002000c1b5837119361a3c164898f07564e541578ba68057006435580090f5e43fc827401f8422085406640198056012c00c87630cce032200cc04b005600643ba86a9001201bc1cb80c90ea600f419b801f08160c3201ec60703861eec99684390822248c326836b0a09007e00c804b00560e5c06487970f3201943548009003e00f46ba89270d461a2434388a1019e2d1c43b85e70bc635d42bd860716b22104528925f04c213c201ec019003e2f245fe857b073200ac1cb80c90ea60024303804b00ca10643548683107a104431f8ae117e60abc29380010a4a06f401e816900fe212200fc01917fa15ec1cc80090c0e1dd4354896715c2070c0b2932d003e2bbc46288f310922b2c91a404b8eea0664015804b00ae03246d78ba908261e7c2c5801900560e5c33980090c0e019403780c3019e) (ReplayFast.packedGroup 6 0x9e00185ea803f0e441c7401392b6001478682cb1dc5001e81a8008800326442c980070002344c288801100260cc416482c319c1004e2f085df196a32e42408b288007007c00180ab00261f5401382ee8027002400f80ab0026280c06685670051004e00480ab0f6a1f4c33780128057177404884f0803f44ec4cc8009045202ac3d787d50027020c014400d896200440068013003e3522009c481090e351a006c4b100223c846a584831e39000e00180ad036243fc001c0030a1a0d1c09780cf005603cc0068069002619cc04c402b868e033c097850d000611f4015806f005d026600c81010962004469e82cd027101be0638011203601bc00c403389ca27fa017cef71ede0b447a7402b933611f2001c3470056000c364813313020afa001c00300560314008802f0cce19c40978019006602642418e8d059a3bca04ccb45003100ce49d8018805f00bc0154003805603243398e1f0d8e26b44f3882911ea031452b907f0006406c008805723ba0c144c98202805703240628011141a026480d8033131604bc01540998022026400c82950906121c2af8157016500ce148828f005700640158b230066120c1688ef281af101c00c40c986c20022063c99b020e12c2062c0090a32400a055c5fb001102a60ee91f0814b150c00840a38fee002a043c5c3002101f617786c50d8e18ec31981310bd101be69e82d1008b2c1c7b440339af2120c7b6402b890e12046b682d11a75008e1138076803f3c6c2428f208033007c00c8023133600aa00fc019003e42ec01980451e6204cc1a38018808b199c022401f80320d1c00f801921fe01bc0028133026e1c34718406f803204cc71b401f803e01bc00c8347004602dc333802e80df143400c401f803e008c00c8005052a0b3c037850d021e01560648010803f0064741801f00aa143423e40558e1a0012019c023003200ae28680b6803f008c73d8d210032007c05b8e7f026e13a433e834b0052093c3378e851bda07445848dd0803f007c0158e7c803f199c01980551b1e047c279834b049e0a6c6f68e7303a2007a02ac10d005e002a028c109068d011647a80cd0149008e00c8347008e008c090810508c5008e00c8137049a1bf4037401f9ba239740118e508033006400f867109da00a2020c4b30021007e0378019003e00bc33788c90df100be06780690df1007e00f800b00de17f430c85bb024e004200fc00b0032007c015833501ae3c2400c802b1e1a39ac6a28c9d09d24eac0798e1f0cde3c4c017904d0086129c6ee402f803213a49d580f31c3e19bc78987c100563c3400580a9144a07443c488151bb900ae27486670053387c07993aa803f00642748045209a19cc00583351966100a00cc0f701560474017802901b604ac02080d70022007c00c81112561007e095811d005e00a406d804101ae004405580f702220ac200cc12b00820474017802901b6035c00880ab022204ac76280f50146351402880f7001628941068041023a00bc01480db14b2074407c801f0032093c0784019825635140288ec500823c24019811d005e00a406d80d71e1a006403e80550056050c1b18efe803f35147848033089e3c3440d881d1002226400f82e2808304ac6a2811d015603dc005804109ca071c4ba8a2501ea406c9319161049e0744028847f09363fe41b580fc805f03dc0058335196500a609493a90252047402280ab01ee07440e981cd11d204ac017802909ca25d48b082a880533c3474e80050236047405580f71e12035c0b8801105f600a4158853d1b9900be002811b02563a740298ec501f200bc08e80ab05d2194c507866d018e048c043887b1e220c1c062412b81ee0cba094c11d01ee02b451192b0823b0bbc05682d506261a42088c54900dd02ae07b800b130602a4095813503a602ac16a81b305dd02ae07b800b025604d40e681d303a204a423f800505d2001c096811b01f204440178ec5023a262c507827f018e3c040918e9d00a602ac07e862b1e220dac40e8fa71e2622644328219010e13ac784411d825a047400241359a2a044470a412d825203dc00589830562181c00380a9036504ae07b800b130602a40028f0b19c238c4165812a825303dc094801082570c4c77041298016049e19a85391e1503de07b88c700dd048e002811b01f2064c09441219f7601ba08dcd45059634e207bc06f0236153c00880cf026a03dc096411b819e04d4002913b025a2d845078e24805700ac780410f9dbe120c7704107a15a498a082c36100dd03f66ee8eff021e3c0207dd289002103de80d8d151c66121471740d796e23512069c3710a1503262dd933e818f052c4cd881080d31fdc0348e1e802719c427687f70df2004c70f40c59d3a3c448b2885b10624d640ad8eff06d6484205ec43713d6257205bc4b1016e0042057cc7318ea0b5c63d408d955e102c54e403d9b7e3ada010d01f127d002e057808d001600f401087fb123d02be73c808d91be00f2010c021013900f6047800b007a023c116408988e6004201ec78501121fc401e40898fe229b201ec92f007a02740448a48807b002c3fd803c80f316ec008403d845a008681a807911d602245008175011a232481e866f0f5e10642fe800b015e28741908a4b147e1cac05e8a33018a2904010883d007a15843aa8739205e49845888f4b1de6))) (q (q (ReplayFast.packedGroup 6 0x11a206ac6af0035030e3da801a817b1eec00d40af880a006a053c1c3003502861af801a80ff0f8421b40298052441202dc0e701c62b9a00cc0190006006c06b840b15de02340d28bf280b32fcc577848d155d00d636e807e8053033c0288029014e02b407b40298052033c19a8035015a139c17c897101422cdc65e4035800621d2014c4e9006a00a406b801b03862bec3dd8e54805300d40928afb0032033c02c8009206a00a472a80730386023202cc035024a00640678009206a00a403987bb011900d62748035015e00d40618a2309d24ea201ac17309d20ba401a8ad101fa2bec02c80bd0f02016c30b800880b313743dd90d6806b030c0e8805901fe13a407e8afb039a0ba426e80d5006a040c08287df1ca904161ae83fc8207061c05e4035839a00d4496405981aa181c06781ef00b2268c08290ab021103fe27480c301ee26440ac40fd818603dc4c884e905f2056207bc147014d036e3418e0281a71e747ca40cd8b6616e40af40c98ce219ac0ed4095a66e006a00fc01f045602540048029003e029406d85fd01921872034d05d0f5e07dc0748992803f002404a80db25da01a40528101003e40f4019c10322da00cc01e8b6b1b9500f63ae87ed002e2b4a019d16d0e161c743e3875d1b91007e04a8101001200a405285fd0066036c30e806901ee03f40058641224e37fc13487c30f761f6c5b6868f01fe0584153803d003e052201ec0950012036c97680a5002e44ec00580290bfa1874080803304d21eec06680ff0036449c32087c30d1e1f7c53d806922da0b7476a871d007a3bb2066c01b14f610742158aef0fda04f2019c55d1aea449c01940c9a01e07440e681451ff21f2c7f040bf8386489a05cd00f05dd025604a8008804f009c3828082812b025433a8047808e05fa04ac5b10123011c882810e8117069c111872d0e363d6203ac0b903860fdc913404d814a0022005c009206a00240058277009a498c2fb80d30add013600592630cf2013487480cd012224dc03a808b0b7e029407b861d02de38fc3ac836b12d609dc058821105da0b8417381cd02b20444134859f0b5a02fc3ef809503d9022e03a8679009a24dc005926321d2033430c40758016498c33c804d21d2033471f8759126e01d413b80910422022c0de8a8705da0b9c03880c10312032449a811125ca0562088cfa70d1618fa045c00b24c619e402690e9019a38fc1b580910422057c045919705c20b9c00d812b0302455c0889067111504467098ac9021628946c083e71b0901d600592630cf20134874800900d23ffa005c04d0cf200242fc81a1001606b40d7400b801217e40b580090cf2013413b8111001615bc086400b8cf2013400481a10bf2002c33c804d022206c43b2876b000e09dc0898161036604dc03a807314fa1fb453f4137826e352a0d9c69d0d322cec3fa8b24836319e402681110b620022005c00b0c3106be088816a835b0dc41b78b0480bb017400d41aba2da052a0d4c29102c1069e1118f4f0e2a3d4a0d0c0790b6604420cfc0c701ea0102077ccb901de32f20cecd43003505960b2801a83370cec1968b888333199442b4195853a05820c9c0490011024e18080928323493c00d418b8bfa01e430d4181a13e00220bec6c1001104ae1f283fd0035026e0a58008813317f40a5817c8037002400b80990ff60264004801b15be23ac7c0401b8132006c00489ab03b21fd40c28bd6803704ac5c18181003604ac56f817503222f344d587810012062c5eb87af207a4a3470080f3013600945e74191805e062c0958bd683171fd404c412b8ff6026200dc4350352006a04ccbc7031602643f68bc8813302645e180091f062b742fe87811342060404e802f0f5e3f7c20c8bbf17021bfc0c8812b0c3a187c428858b00f217a418581b5178228b40a6419180122e040178bbf207a232433789a1013a10643c08fdf03023e0c56e81750296038c0f08805108e20f445d927d178102660048f8315ba1e044d084f702961fb45e4802f0f5e3f7c0c187b10ece2efc5c0883d0d1a038c5e084bb0131062e5e3800913421fb45e488eb030b10dc04e417d80f205f20c1c767004d06060038009153a005c3fd8aa082ff44148744089811214520bec0690c3505de03c92ec82e707fc0044171811214420b5c079005218620b4c7ad0301042608493ac82cf042488c4163821227b2089c10902250586084834882bf0424103415782120d2a005c54d001505362a3800a819f033c005414b840a002a02bc057001500ee2d2803a828f23bc0f54145839a0a62050c0a1136104fe9be8076827b3b0c576408d80060232092c125003104ee00184a4805717540154033808e00ca09cc00303c504de19d84d8826b000c43f413380062a42098c003120504be0018644825b000c9d5412b80060302094c0030c6d048e00183fe8243000c52e411f800628da08dc47f08c1044623f8466821f11fc231410d88fe1ada008c4b50021041e2578010820b14f40084101893a004207ec49f002103e624b801081ef124400840f58d4a0042078c495002103ae254801081b7126c00840cd8b6a0042064c4770021031e23a8010818b17f400440b38006277a055c003014502667ff8fb90a3205cc834408380061294075406f90d23fac49f40698022153c005402f8006292a014c5490021) (ReplayFast.packedGroup 6 0x401a803302de2fda000c0190bfa05a400080498b2a039a00ac0410022002481a80150b6601e401d8aed17fe2fc45568bf7091a00ca01dc0410022012400c80090022016403c85b3206a1fb41128bf902ea0c2c385803a80b31fb45f9401580b2005400480410bfa06ac30e4059801200442fe90350b2a177c112861d0c32052c28c8055007a2fcc3f68bf080ab01040088aed00931fb4577403d803212ec0ba8bb28067006401a8099029e22c200ac0090bfa05f40a5805d002a02f403a80ff028a0104008800900ce00f453d80331b3e372c196925b060e36a41428d98802b0024020817d00ba07440e6814b002217f430c812700aa012401981010cd2472c00a923b0e6e047a024c011008205f4004814b00ce01542fe8619024e40d4112805d03a2356402c805b01f203ac024815880b7356430c803301de016a033c0190a661c9436d81070e164a645f9405d8fbe043202dc619024e00cc078804907421c646bd810b1b95012602482e706fa0e7c03f4055801240d4008822502fa07440e6814b008217f480c80b30ce202fc03580f5028a034c3ef8059007a015202cc01915d22fe40b48bec80ab027c38c872b1b91010600481ff00ae17f430f812702ed00460018009206a01640ff814b207a1ebc70080f300d21c1c37f864101b61dfc346809d0832010402a8aa700ce01b4039801080ab0064299903509760154072906902ea05ec5494055803240d45768ad914e22b3c068832d11fa0152008c0790021010600c800900b207fc81e8e0101e601a4320809d08321c1c346877f01b61bfc3d7814b000617f481a816500ba186400f8127008201b4033807d159e016c08b9063243901f600c84bb0a6606ec27d8587245d019e00c853315ce2a9c5c4819b0f6501762c580fe80b3000c004838d214a01e409380a280ab01e4025c06d002100fe04380670023004400f8040805f04a40c0402b829a060200ec0a50315006600c801d015202ac017401d803a0064054802f005323ac004401d80120064003802b00fa02a4017803f002e027400e805908322da40148078803b0064003802b00fa02a4017803f002e027402c8419003a0294014c0730d324e6c014401d803200fc054802f013a182404187e111921cfc20c801700b21ebc003802b00ba022c2d4807d002605d4001804b00aa04740508127213641a441c88bf0ba2172425f83c30ad648bc00e80ad033211c40a88277111245b420b8d8e80bb0064003802b00fa004c0ba80a9005e1824001803f001216cc5b487670f5e060c013877f003e017408e84b90141006600480a900321fec05580a9002e0232054c7f5015100d60a585fd0146075c0878035014d02ee0dd842b145902a60048017024101ae33780cf0aba035202fc28f02c1017627b81cb032d006e08a80dd03e1006600480170032006c3fd806a8037005c475805c8033006400b801b00bb1fec046401b802e40d400d83810676000c3fd805d0176005c02e81d9028d006e1d983b500bd006600c87ff000e02a400b87fb00bd0066004801700310006000801a80eb000403a412d8002242a094c00102c5049e00081668237000408d41218002220a08fc001262104760008292821f0004096410d800209a2084c0010211041e0008f8881ff00048c840f580023f82077c00110bd0356000901c81a7000495c40cf800248ca05fc001247d02d600080b48167000437940ad80022c7a054c001156d02860008be2811b000460e408b80022f9203ec00115c901ae0008af480bf000455c405d8002275a02cc00117d1015600089b6809700044d9403f800226d2017c00117d500ae0008aa4805300045c34019800200243fd8bb502ca000460e908315ea000c4eb801311b2211c822880510562f940ae8b2f04ee0f2c3d7903d119203cc0978b95007e10e486e806d054d004e00485390a320152006c00108da091c211817b09f22ae2000d105019e014401480190002033c19a800d00261ca4054400d800200a400c82f903b5000687f802900322d2401480cf066a0064276800d09c213bc08f8129024200bc0998135133219cc0008795011609f441f813d037e102c203806b1afe2e4200cc0cf00324414025802b141e0472025c29b02ad00ae88281210012199c30380190052034c695816a8033002402c860702d600a4859810d053a18642c680cf182a40d430f83190056012c0428fb700324412025c0cf0a7200bc014804b088201cc11240598c0e00ac0178029019e00240b59035182a4414093840b080e023402f805880574414059805d017e03fc014807d023a19b401584110c0e0284087407d815a03fc0678335005203bc511405d819e14e403e819315f60ba4177866d131603d402e80a1027901f60c986670252048406a813109c213bc27680cf0a7200a4053805d024a01f47e181371322164c08340ff8cce04e2059d1050052033c19a80bf197200242fc8619014e163c05980ff05f202a205fc051019d00661f08018803702fc00d407580ea006a0a3c3e1030902361f0808c827b071400d40bb8176006a031c063003504de1f9801a82570f842d341258492006a089cf99003504460c7801a821f1a1400d40e981d2006a084d227003504161f0906682074cd400d40ffa65a006a07ed1bf003503de43e801a81cf223400d40d787c2)) (q (ReplayFast.packedGroup 6 0x2da4464903d05be1d5c382812e8047305400440218012305401580050012002c00b8b02801f00ac00087fb18550016002809b0301002e3fd8000800b06040e8802d000a0084005819305cd002e0008019005614cc19d8f0b196e3c8c6ef86df00163c6c22784cd09a200dc1708ecb001e3fbc466400f8032000410686df0c1e06ec1f580231012038406f8843231e1b8c4348179001d00b6002810f05d9008e000860f0376077c1f5928a800b0014016819305d5001600080190a6606040168193000a008419d803103a2008c01985e3006a03740429291037200e2019c019000200c40118533030207440168193000a0cec01d803301ba021494881bb024900ce04480330a2900ee00c80010a660604018833b004601ec86b802d02c207340e88193000a0764284803b01fa02bc01f80cd1ff219d439c883c807f074c0968091007e010201dc019000200ac19d8533004200c4011807b005a06040e981d1000a064c0ec81bb2522037c01c810500fe44ec4ca85ad0b3e0334048803a80733d947758f431d0e37942078e06806b05c42888033808e02442c686751ff100c6016819305b900b600c802b00020014299818106763c2c65c8e6d008a00c400c8533008a0b9400c86710a66011405c8603008e00ea002c02b00020064010853303020cec30780051e163c6c7368045089e19941048039006600d476581d11bbe24fc426885310aa40344118733005a105420f81bb07d64a4406f92a9056a05e425e86e31086211c904882b08ba092c0ad4035803214cc02282e48067006401580010a660cec0028e6d008a32e4785818100633c8c17780c103a207340e98ddf1c0e214c399812b082900160c9803105d60012011c0010832107c0c840118bfa03ea002c0190a66064c01080111e9239f46da800501be1b6416e8ee100de0ad2008c0190a6606040c9802100223a2c6e08f6901be006436c81d105ba379c778915d119500460c98021002200ac20a8889110e3fac806893f0045004600080190a660cec20f81bb252200d400c80010a663a4c01c8209089e064c49f884d255205e4371884711f220ac806833b02320b74036803300220e8c398403581ae006400084d1099a037c0dd841f0a6606040c980210c1e0744019918f07d621a47f58833127e32146e985d30b3a00dc425815502f21b8a019c019000214cc0c081d10326008420f8033089e0cec0ec8e631bb2082401c893f109a4aa40a0817902861b8c7698847042e20ac038811908f601b40b0818d00fd00ce00c8533032636f47438f6501be24fc426900d05ba463c77540318002006429980dd067600c420f8a1a8063006400085330302021401080311e9239f47a18423006602dc6ae84f31d5e095402991a9043d00ce00080190a66060404282ff088100c60158019000214cc0c080850042105444488871fd64034011893f087a3d7a011c0190a6618a416e88cd1cc5008600c8001005614cc0c08425006600c401a8023004205840288085049e3a1c7af8f43203e087a010c019000200ac299833b1e163c6c7368021008b043c0b6402380020064212853303020cec0118045021e1b7c7914023810a06a402f8022808b00640008035084a14cc0c0833b03b23c5478d844f065203040e882ed1aa60b840dc81b721b6377c7918ea11d96013c01b820b019500c601980e3008a00d400080190a660cec6d380510061011600c8001067614cc6d381a900be04fa020c0fb02bd00ce00c80010a662df40194035800200642998b7c8067006407184570542002c019803180320004015833b0a66369c0b08d911b6a00c420a8195050622246e185411b2d00ce00c80010a660604212833b00f600cc01a928f001100d62eb860300ca044c08d8085019100ce05e80a7001217f405a4031800200640158533067636d46d38d911a1210540b080311112093c819402b8fea000200ec01d016100060478000803b00640a781d109aa0072008c697008a01da000c033014e000400485fd02220044464903d01063804079870502a6018a008c02b0002004400485fd01f61a640198165206a1fb41128baf006a2e440a5842d00e64e6a019c03322760064019800301461b5c020852d000e004400488c90e7e3efc02a84f70091015600c80410a5a1b5c01980110012232439f8fbf0006380402380a3000e07448e58049955202ec5c5404180661824000803b81f6002201ac0190056004400080090fda08949608093213e13dc0a68bf908b22252019c0070056004400080090bfa1fb411280fb00662e42015c02b002200040048165206a17f407d8b8f155a00ce05d80148057006400080090bfa03ec2969035155a00445d6801500e6068c5c74015829600aa008c0090bfa000400885b325da2bb44ac87ed15de1ebc09180268023006400085fd01f600545768bf7016223ac0a7801117fd00562fe80fb0fda005401a807300662ba44758bf8806b40d453888eb155d00ce00c86990a5a481c1ac814f0e7e02c44648aee802b015c0a5814d214a2bba008c6db09a9000602a8019000200ec004801100b200542fe90350fda089430e8175029600cc5fc855b0be600d40da81bb0092042201ac0190976147c27d88b70dfe4a4a019c0190bfa186430e814b0682007c2bc4001802a00240208011206a2bb45ff8bf1155a) (q (ReplayFast.packedGroup 5 0x40058017207a259470080f301060094062800d0012000c000800b002e259404186ff207a1b5c57c805d15fa13dc7ff81270295000e062800d0012000c000800b002e259404186ff207a004403c809915f2036c5698e03003200fc00988a300910006004800d018a0004001800b000a004403c8099002600fc00380c3014e03a40818e01002a059403092cb01b6014c70185c70033031c0254015801206740064007818a000c004800d0002001404c803b00f2186400f80130022002c00b903d1c0203cc00385a900aa00544ee8b3112364b2c0cf806d00c500560dd803b007e025a003c001001a002481e80f31c02005c3d780050132004c008800b000e00f43e6904513c9001e00680090016411460f4005801a000c00488c9207a1cfc36b8007000a028c0008059108a343c01d85af006e05d403980bb00c61d2c7f4814f075e489400480c5001a40f4700801700164b2c0138b9c800b00240018001002e00dc00580a3000a1234039802b1731001e01b804c800b003400280a701d2182404a80831c0203cc27f870501ed000600780070002002c004801714e5003e014800c8003002400680030bf640d400588c9002e40f439f89491c0203cc09d87cd001e0004051800d0dfe25243d7807d1576009c5468abd219e10fc02d400180060034007903d1c0240d400580171292232439f85fb014605945468a9921aa00044218abb1f42009c02d8abc801f003481e90350016005c4a4813b0dfe03cc70087cd0f5e076404c801100262aec02280e520d201f488181651531000e001800d801201a40068173001a06f48548015001a00643ad800e802b003402b80210032060409380b10086053c00a81bd005a00dc00e804700a200e402f88c301820104415801a8033015c0178020802b015c010903503f600ba006c009206a00840118015001a002c0188017006a00cc07680188047008401b802300e6013a015c02d01c600aa027c04f21ba0032027c8271fca0194006402b8062171a010c009013201e4010800b25da00ac033800d00d2019442388bb009e005c01a4069802e29ea033c009004740d4005801700650036005801700450006006800080cb0204000402b80561d7200cc57d0031018e06c800080bf094400c405d84f6006202dca630031016646c800080ab0574000405396fe0002028c56d0031013e90e8018809b3efc00c4049a22a0062023c4590031011625d8018808300ac4a6403f8676000201dc41f000100e636f8018806f14b400c403580563092019c02b158500c62128000805b0cac000402380562c0a010c04d000b00140048021210e008c0c0800b12ca) (ReplayFast.packedGroup 0 0x3c0628009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31368 : (runProg 6 (evenMask 217) (s31368,get4 s31368 0) p31368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h96 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z814 78),(R Z4774 u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1515 u94 94),Z5789,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2361 109),(R Z7321 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z173,Z3575,Z173,Z173⟩,⟨Z1020,(R Z4952 u87 87),Z1020,Z1020⟩,⟨Z1849,Z6302,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z7457 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3845,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨Z2026,Z6702,Z2026,Z2026⟩,⟨(R u56 Z2797 56),(R Z7643 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4360,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1360,(R (R Z5532 u87 87) u96 96),Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z7055 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u26 26),(R Z4819 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1577,Z5844,Z1577,Z1577⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z7344 u16 16) u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨Z1036,Z5009,Z1036,Z1036⟩,⟨Z1877,Z6418,Z1877,Z1877⟩,⟨Z2662,Z7506,Z2662,Z2662⟩⟩,⟨⟨(R u70 Z383 70),(R Z4011 u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1205 56),(R Z5376 u96 96),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2053,(R Z6784 u94 94),Z2053,Z2053⟩,⟨(R u56 Z2853 56),Z7673,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z608,(R Z4514 u96 96),Z608,Z608⟩,⟨Z1399,(R Z5579 u87 87),Z1399,Z1399⟩,⟨Z2242,(R Z7109 u94 94),Z2242,Z2242⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,(R Z4861 u96 96),Z970,Z970⟩,⟨(R u64 Z1632 64),Z6007,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2514 113),(R Z7383 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3708,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1093,Z5049,Z1093,Z1093⟩,⟨(R u109 Z1918 109),Z6486,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),Z7562,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5426 u87 87),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2079,Z6814,Z2079,Z2079⟩,⟨Z2949,Z7755,Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4570 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,(R Z5710 u96 96),Z1432,Z1432⟩,⟨(R u107 Z2276 107),Z7152,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z4886,Z998,Z998⟩,⟨Z1778,Z6186,Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z7416,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z305,Z3774,Z305,Z305⟩,⟨(R u70 Z1127 70),Z5266,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1979 70),(R Z6578 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2754,(R Z7599 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4232,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1306,Z5475,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,Z7798,Z2986,Z2986⟩⟩,⟨⟨(R Z749 u16 16),Z4666,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R Z5759 u96 96),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z7234,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4788,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1523,Z5799,Z1523,Z1523⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7325 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z177,Z3601,Z177,Z177⟩,⟨Z1024,Z4964,Z1024,Z1024⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z7464,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨Z1162,(R Z5317 u96 96),Z1162,Z1162⟩,⟨Z2034,Z6742,Z2034,Z2034⟩,⟨(R u56 Z2841 56),(R Z7653 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4388 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1385,(R (R Z5544 u87 87) u96 96),Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R Z7062 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3394,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z924 90),(R Z4824 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1584,Z5855,Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R Z7356 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3656,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1040,(R Z5015 u96 96),Z1040,Z1040⟩,⟨Z1882,Z6434,Z1882,Z1882⟩,⟨Z2669,Z7525,Z2669,Z2669⟩⟩,⟨⟨Z388,Z4038,Z388,Z388⟩,⟨Z1209,Z5384,Z1209,Z1209⟩,⟨Z2058,Z6789,Z2058,Z2058⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7679,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z612,Z4536,Z612,Z612⟩,⟨Z1409,Z5660,Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z7114,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u87 87),(R Z4866 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1640 64),Z6102,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2518 113),(R Z7390 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3733,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1097,Z5220,Z1097,Z1097⟩,⟨Z1939,Z6510,Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z7571,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z5451,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2086,Z6823,Z2086,Z2086⟩,⟨(R Z2970 u26 26),(R Z7776 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4582 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1439 u26 26),(R Z5715 u96 96),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2299 45),Z7164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z4892,Z1002,Z1002⟩,⟨Z1782,Z6210,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z7424,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,Z3799,Z315,Z315⟩,⟨Z1134,(R Z5271 u96 96),Z1134,Z1134⟩,⟨(R u70 Z1985 70),(R Z6594 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2770,(R Z7603 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z498 78),Z4246,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1341 90),Z5485,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,Z6863,Z2175,Z2175⟩,⟨(R u90 Z2990 90),Z7819,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z756,Z4698,Z756,Z756⟩,⟨Z1474,(R Z5765 u96 96),Z1474,Z1474⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7294 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4794,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1541 u26 26),Z5818,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2435,(R Z7330 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z186,Z3614,Z186,Z186⟩,⟨Z1028,Z4991,Z1028,Z1028⟩,⟨Z1864,Z6374,Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z7474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z3868,Z372,Z372⟩,⟨Z1166,(R Z5335 u87 87),Z1166,Z1166⟩,⟨(R Z2044 u111 111),(R Z6766 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7657 u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z565,(R Z4404 u87 87),Z565,Z565⟩,⟨Z1390,(R (R Z5549 u87 87) u96 96),Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z7076,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4847,Z936,Z936⟩,⟨(R u127 Z1611 127),Z5974,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2506 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3675,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1063,Z5023,Z1063,Z1063⟩,⟨Z1886,Z6454,Z1886,Z1886⟩,⟨(R Z2676 u120 120),(R Z7534 u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u70 Z392 70),Z4043,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1215,Z5400,Z1215,Z1215⟩,⟨(R u56 Z2063 56),Z6800,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2863 56),Z7708,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z616,(R Z4556 u96 96),Z616,Z616⟩,⟨Z1418,Z5677,Z1418,Z1418⟩,⟨(R u43 Z2252 43),Z7131,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z4871,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6130,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z7402 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u70 Z289 70),Z3758,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1104,(R Z5230 u87 87),Z1104,Z1104⟩,⟨Z1960,(R Z6534 u94 94),Z1960,Z1960⟩,⟨(R u113 Z2725 113),Z7576,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z463,Z4116,Z463,Z463⟩,⟨(R Z1276 u26 26),Z5461,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2096 u120 120),Z6833,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2975,(R Z7783 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4614,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R u45 Z2310 45),(R Z7193 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨Z158,Z3543,Z158,Z158⟩,⟨Z1006,(R Z4927 u96 96),Z1006,Z1006⟩,⟨(R u43 Z1802 43),(R Z6242 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),Z7430,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨Z1149,Z5282,Z1149,Z1149⟩,⟨Z1990,Z6646,Z1990,Z1990⟩,⟨Z2780,Z7612,Z2780,Z2780⟩⟩,⟨⟨(R u90 Z505 90),Z4272,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1348 90),Z5496,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2195,Z6869,Z2195,Z2195⟩,⟨(R u43 Z3009 43),Z7834,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z772 u111 111),Z4724,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1503,(R Z5771 u96 96),Z1503,Z1503⟩,⟨(R u45 Z2332 45),(R Z7303 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4810,Z883,Z883⟩,⟨Z1572,Z5829,Z1572,Z1572⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7337 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨Z1032,Z4999,Z1032,Z1032⟩,⟨Z1873,Z6402,Z1873,Z1873⟩,⟨(R u56 Z2645 56),Z7489,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3984,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1201,Z5364,Z1201,Z1201⟩,⟨Z2049,(R Z6774 u16 16),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7663,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4472,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,(R Z5569 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z7091,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3093⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z4856,Z958,Z958⟩,⟨Z1626,Z5990,Z1626,Z1626⟩,⟨(R u113 Z2510 113),(R Z7371 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1068,Z5033,Z1068,Z1068⟩,⟨Z1890,Z6470,Z1890,Z1890⟩,⟨(R Z2680 u120 120),Z7546,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z396,Z4078,Z396,Z396⟩,⟨(R u56 Z1220 56),Z5410,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2068 56),(R Z6809 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2928 113),Z7742,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4560 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1422,Z5700,Z1422,Z1422⟩,⟨(R u107 Z2272 107),(R Z7141 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,Z4878,Z994,Z994⟩,⟨Z1742,Z6162,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z7411,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3763,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1113,(R Z5248 u96 96),Z1113,Z1113⟩,⟨(R Z1967 u6 6),Z6554,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2737 56),Z7591,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4214 u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),(R Z5467 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2101 u120 120),Z6846,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2982 90),(R Z7788 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z724,Z4640,Z724,Z724⟩,⟨(R u90 Z1454 90),(R Z5753 u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2316 109),Z7221,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨⟨Z162,Z3557,Z162,Z162⟩,⟨Z1016,(R Z4942 u96 96),Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R Z6270 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R Z7453 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨Z1153,Z5295,Z1153,Z1153⟩,⟨Z2018,Z6674,Z2018,Z2018⟩,⟨(R Z2784 u120 120),Z7619,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4330 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5506,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,Z6874,Z2203,Z2203⟩,⟨(R u107 Z3035 107),Z7843,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z776 u111 111),Z4746,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,(R Z5777 u96 96),Z1507,Z1507⟩,⟨(R u109 Z2357 109),(R Z7314 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z816 78),Z4778,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1516 u94 94),Z5791,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7322 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z174,Z3582,Z174,Z174⟩,⟨Z1021,(R Z4956 u96 96),Z1021,Z1021⟩,⟨Z1850,(R Z6314 u94 94),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z7458 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3847,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1159,Z5310,Z1159,Z1159⟩,⟨Z2028,Z6733,Z2028,Z2028⟩,⟨(R u127 Z2827 127),Z7644,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4380 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1362,(R Z5539 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R Z7056 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3363,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z908 u26 26),(R Z4820 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,Z5845,Z1578,Z1578⟩,⟨(R u49 Z2490 49),(R Z7345 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1037,(R Z5012 u96 96),Z1037,Z1037⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,⟨Z2663,Z7507,Z2663,Z2663⟩⟩,⟨⟨Z384,(R Z4012 u96 96),Z384,Z384⟩,⟨Z1206,(R Z5377 u96 96),Z1206,Z1206⟩,⟨(R u56 Z2055 56),Z6786,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7674,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z609,(R Z4516 u96 96),Z609,Z609⟩,⟨Z1400,(R Z5584 u87 87),Z1400,Z1400⟩,⟨(R u43 Z2243 43),Z7110,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3462,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z971,(R Z4862 u96 96),Z971,Z971⟩,⟨(R u64 Z1634 64),Z6010,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2515 113),(R Z7384 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3712,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1094 u87 87),Z5054,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1924 109),Z6494,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z7568,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4092,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z5428 u87 87),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2080,Z6819,Z2080,Z2080⟩,⟨Z2958,(R Z7770 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4572 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1433,(R Z5711 u96 96),Z1433,Z1433⟩,⟨(R u107 Z2277 107),Z7158,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z4887,Z999,Z999⟩,⟨Z1779,Z6190,Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z7417,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3793,Z308,Z308⟩,⟨Z1128,(R Z5268 u96 96),Z1128,Z1128⟩,⟨Z1981,(R Z6582 u94 94),Z1981,Z1981⟩,⟨Z2759,(R Z7600 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z492 78),Z4236,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1335 90),Z5478,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6856,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2987 90),Z7803,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z750,Z4668,Z750,Z750⟩,⟨Z1467,(R Z5761 u96 96),Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R Z7261 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4789 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1528,Z5808,Z1528,Z1528⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7326 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z178,Z3602,Z178,Z178⟩,⟨Z1025,(R (R Z4969 u87 87) u96 96),Z1025,Z1025⟩,⟨Z1859,Z6354,Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z7468,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3860,Z359,Z359⟩,⟨Z1163,Z5324,Z1163,Z1163⟩,⟨Z2038,Z6743,Z2038,Z2038⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7654 u94 94),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4392 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1387,(R (R Z5545 u87 87) u96 96),Z1387,Z1387⟩,⟨(R u107 Z2226 107),(R Z7064 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z926 90),(R Z4839 u96 96),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1586,Z5860,Z1586,Z1586⟩,⟨(R u49 Z2496 49),(R Z7358 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3660,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1041,(R Z5016 u96 96),Z1041,Z1041⟩,⟨Z1883,Z6438,Z1883,Z1883⟩,⟨Z2670,Z7527,Z2670,Z2670⟩⟩,⟨⟨Z389,Z4039,Z389,Z389⟩,⟨(R u56 Z1210 56),Z5387,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2059 56),Z6794,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7682,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z613,Z4542,Z613,Z613⟩,⟨Z1410,(R Z5667 u96 96),Z1410,Z1410⟩,⟨(R u43 Z2249 43),Z7116,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,Z4868,Z986,Z986⟩,⟨(R u64 Z1643 64),Z6118,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2519 113),(R Z7393 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3735,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1099,(R Z5223 u87 87),Z1099,Z1099⟩,⟨Z1943,Z6514,Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z7572,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1253 u96 96) u120 120),Z5452,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2088,Z6824,Z2088,Z2088⟩,⟨(R Z2971 u26 26),(R Z7777 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4584 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 Z1441 90),Z5722,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2301 45),Z7167,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3189⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,⟨Z1003,Z4895,Z1003,Z1003⟩,⟨Z1784,Z6214,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7425 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z318,Z3800,Z318,Z318⟩,⟨(R u70 Z1137 70),(R Z5272 u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1987 70),Z6606,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2777,Z7606,Z2777,Z2777⟩⟩,⟨⟨(R u90 Z501 90),Z4248,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1342 90),Z5486,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,Z6864,Z2176,Z2176⟩,⟨(R u90 Z2991 90),Z7820,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨Z1475,(R Z5766 u96 96),Z1475,Z1475⟩,⟨Z2329,(R Z7295 u16 16),Z2329,Z2329⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4797,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5820,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R Z2457 u16 16),(R Z7332 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3618,Z187,Z187⟩,⟨Z1029,(R Z4992 u96 96),Z1029,Z1029⟩,⟨Z1866,Z6382,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z7475,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3875,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1167,(R Z5353 u96 96),Z1167,Z1167⟩,⟨(R Z2046 u111 111),(R Z6768 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2846 56),(R Z7658 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z579,(R Z4412 u87 87),Z579,Z579⟩,⟨Z1391,(R Z5556 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R Z7086 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4849 u96 96),Z941,Z941⟩,⟨(R u127 Z1614 127),Z5978,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2507 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1064,Z5024,Z1064,Z1064⟩,⟨Z1887,(R Z6458 u94 94),Z1887,Z1887⟩,⟨(R Z2677 u120 120),(R Z7535 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u70 Z393 70),Z4044,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u56 Z1216 56),Z5405,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2065 56),Z6801,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2893,Z7713,Z2893,Z2893⟩⟩,⟨⟨Z617,(R Z4557 u96 96),Z617,Z617⟩,⟨Z1419,Z5678,Z1419,Z1419⟩,⟨(R u107 Z2269 107),(R Z7138 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,Z4873,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6134 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z7405,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3759,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1106,(R Z5232 u87 87),Z1106,Z1106⟩,⟨Z1964,Z6542,Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z7582,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z474,(R Z4200 u87 87),Z474,Z474⟩,⟨(R Z1278 u26 26),(R Z5464 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2098 u120 120),(R Z6839 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u90 Z2976 90),(R Z7784 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4616,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1448,Z5744,Z1448,Z1448⟩,⟨(R u45 Z2312 45),Z7196,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨Z159,Z3546,Z159,Z159⟩,⟨Z1007,Z4934,Z1007,Z1007⟩,⟨(R u107 Z1815 107),(R Z6246 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z7444 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z330,Z3817,Z330,Z330⟩,⟨Z1150,Z5283,Z1150,Z1150⟩,⟨Z1996,Z6658,Z1996,Z1996⟩,⟨(R Z2781 u120 120),Z7613,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z512,(R Z4274 u96 96),Z512,Z512⟩,⟨(R u90 Z1349 90),Z5497,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨(R u107 Z3028 107),Z7835,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4741 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1504,(R Z5772 u96 96),Z1504,Z1504⟩,⟨(R u45 Z2334 45),(R Z7307 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u26 26),Z4811,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1573,Z5830,Z1573,Z1573⟩,⟨(R Z2483 u111 111),(R Z7338 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨Z1033,Z5000,Z1033,Z1033⟩,⟨Z1874,Z6406,Z1874,Z1874⟩,⟨(R u56 Z2646 56),(R Z7492 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u70 Z380 70),(R Z3996 u87 87),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1202,Z5371,Z1202,Z1202⟩,⟨Z2050,Z6779,Z2050,Z2050⟩,⟨(R u56 Z2850 56),Z7667,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z597,(R Z4476 u96 96),Z597,Z597⟩,⟨Z1395,(R Z5570 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2239 107),Z7095,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3094⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z959,Z4857,Z959,Z959⟩,⟨Z1627,(R Z5994 u94 94),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z7377 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3684,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1089 u87 87),Z5039,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1892 45),Z6474,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z7552,Z2681,Z2681⟩⟩,⟨⟨Z397,Z4080,Z397,Z397⟩,⟨(R u56 Z1221 56),Z5415,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2069 56),Z6811,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2937 113),Z7743,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4562 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1423,Z5705,Z1423,Z1423⟩,⟨(R u107 Z2273 107),(R Z7142 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z4880,Z995,Z995⟩,⟨Z1754,(R Z6170 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z7413,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3764,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1122,Z5255,Z1122,Z1122⟩,⟨(R Z1969 u6 6),Z6558,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2748 56),Z7593,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4216 u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1284 90),(R Z5468 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6849 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2983,(R Z7791 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R Z746 u16 16),Z4642,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u90 Z1455 90),(R Z5754 u96 96),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2317 109),Z7223,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨Z164,Z3559,Z164,Z164⟩,⟨Z1017,Z4946,Z1017,Z1017⟩,⟨(R u107 Z1828 107),(R Z6278 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z7454 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,⟨Z1154,Z5296,Z1154,Z1154⟩,⟨Z2020,Z6682,Z2020,Z2020⟩,⟨Z2785,Z7623,Z2785,Z2785⟩⟩,⟨⟨(R u43 Z531 43),(R Z4331 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5521 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,Z6878,Z2204,Z2204⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u78 Z804 78),Z4748,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1510,(R Z5780 u96 96),Z1510,Z1510⟩,⟨(R u109 Z2358 109),(R Z7317 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 (R u56 Z3282 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z818 78),Z4781,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1517 u94 94),Z5793,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2363 109),(R (R Z7323 u16 16) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z175,Z3585,Z175,Z175⟩,⟨Z1022,Z4957,Z1022,Z1022⟩,⟨Z1853,Z6325,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7459 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3848,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1160,(R Z5313 u87 87),Z1160,Z1160⟩,⟨Z2029,Z6734,Z2029,Z2029⟩,⟨(R u127 Z2830 127),Z7646,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4382 u87 87) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1365,(R (R Z5542 u87 87) u96 96),Z1365,Z1365⟩,⟨(R u43 Z2216 43),(R Z7057 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z920 90),(R Z4821 u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1580,Z5850,Z1580,Z1580⟩,⟨(R u49 Z2491 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3653,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1038,(R Z5013 u96 96),Z1038,Z1038⟩,⟨Z1880,Z6426,Z1880,Z1880⟩,⟨Z2664,Z7508,Z2664,Z2664⟩⟩,⟨⟨Z385,Z4026,Z385,Z385⟩,⟨Z1207,(R Z5379 u96 96),Z1207,Z1207⟩,⟨Z2056,Z6787,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7675,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z610,Z4520,Z610,Z610⟩,⟨Z1403,(R Z5653 u96 96),Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z7111,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3102⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3463,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z983 u87 87),(R Z4863 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1636,Z6014,Z1636,Z1636⟩,⟨(R u113 Z2516 113),(R Z7386 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3716,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1095,(R Z5212 u96 96),Z1095,Z1095⟩,⟨(R u109 Z1930 109),(R Z6498 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R Z7569 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5429 u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2082,(R Z6820 u94 94),Z2082,Z2082⟩,⟨Z2960,(R Z7772 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u109 Z657 109),(R Z4578 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1434 u26 26),(R Z5712 u96 96),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2278 107),Z7159,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z4889,Z1000,Z1000⟩,⟨Z1780,Z6194,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z7418,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3794,Z309,Z309⟩,⟨(R u70 Z1131 70),(R Z5269 u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1982 70),(R Z6586 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2768,(R Z7601 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z496 78),Z4242,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1336 90),Z5479,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,Z6857,Z2155,Z2155⟩,⟨(R u90 Z2988 90),Z7804,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z752,Z4682,Z752,Z752⟩,⟨Z1468,(R Z5762 u96 96),Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z7266,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3324,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4791,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1534,Z5809,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7327 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z179,Z3606,Z179,Z179⟩,⟨Z1026,(R Z4976 u87 87),Z1026,Z1026⟩,⟨Z1862,Z6362,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z7469,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,⟨Z1164,Z5325,Z1164,Z1164⟩,⟨Z2041,Z6744,Z2041,Z2041⟩,⟨(R u56 Z2843 56),(R Z7655 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4400 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R (R Z5546 u87 87) u96 96),Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R Z7065 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3067⟩⟩,⟨⟨⟨Z35,Z3399,Z35,Z35⟩,⟨(R u90 Z927 90),Z4843,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1589,Z5866,Z1589,Z1589⟩,⟨(R u49 Z2499 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3671,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1042,(R Z5018 u96 96),Z1042,Z1042⟩,⟨Z1884,Z6442,Z1884,Z1884⟩,⟨Z2674,(R Z7531 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u70 Z390 70),Z4040,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u56 Z1211 56),Z5388,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2061 56),(R Z6797 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),Z7683,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z614,Z4544,Z614,Z614⟩,⟨Z1412,(R Z5669 u96 96),Z1412,Z1412⟩,⟨(R u43 Z2250 43),Z7120,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u87 87),Z4869,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1646 u16 16),Z6122,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2520 113),Z7398,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3741,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1100,(R Z5224 u87 87),Z1100,Z1100⟩,⟨Z1949,Z6518,Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z7573,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨Z1254,(R Z5454 u96 96),Z1254,Z1254⟩,⟨Z2090,Z6825,Z2090,Z2090⟩,⟨(R Z2972 u26 26),(R Z7778 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4610,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1442 90),Z5729,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2306 45),(R Z7175 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3201⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z1004,Z4896,Z1004,Z1004⟩,⟨(R u43 Z1789 43),Z6218,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z7428,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3810,Z320,Z320⟩,⟨(R u70 Z1140 70),(R Z5274 u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1988 70),Z6634,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2778,Z7607,Z2778,Z2778⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4260 u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1343 90),Z5491,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,⟨Z2993,Z7823,Z2993,Z2993⟩⟩,⟨⟨Z764,Z4702,Z764,Z764⟩,⟨Z1477,(R Z5768 u96 96),Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R (R Z7298 u16 16) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4803 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5825,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨Z2476,(R (R Z7334 u16 16) u94 94),Z2476,Z2476⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z1030,Z4993,Z1030,Z1030⟩,⟨Z1869,Z6386,Z1869,Z1869⟩,⟨Z2626,Z7477,Z2626,Z2626⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3881,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1168,Z5360,Z1168,Z1168⟩,⟨(R Z2047 u111 111),(R (R Z6770 u16 16) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u56 Z2847 56),Z7661,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4414 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1392,(R Z5563 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z7087,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3087⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,Z4851,Z954,Z954⟩,⟨(R u127 Z1617 127),Z5982,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2508 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1065,Z5026,Z1065,Z1065⟩,⟨Z1888,Z6466,Z1888,Z1888⟩,⟨Z2678,(R Z7536 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u70 Z394 70),Z4056,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u56 Z1217 56),Z5406,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2066 56),Z6802,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),(R Z7735 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,(R Z4558 u96 96),Z618,Z618⟩,⟨Z1420,Z5684,Z1420,Z1420⟩,⟨(R u107 Z2270 107),(R Z7139 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,Z4876,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6150,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z7406,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3760,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1108,(R Z5233 u87 87),Z1108,Z1108⟩,⟨(R Z1965 u6 6),Z6546,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,Z7584,Z2731,Z2731⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4210,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),(R Z5465 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2099 u120 120),Z6842,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2978,(R Z7785 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4632,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1449,Z5745,Z1449,Z1449⟩,⟨(R u109 Z2314 109),Z7215,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨Z160,Z3553,Z160,Z160⟩,⟨Z1008,Z4940,Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R (R Z6258 u16 16) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7447,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨Z1151,Z5289,Z1151,Z1151⟩,⟨Z2006,Z6662,Z2006,Z2006⟩,⟨(R Z2782 u120 120),Z7614,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4308,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1353 90),Z5500,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,Z6871,Z2201,Z2201⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7837,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z774 u111 111),Z4743,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1505,(R Z5774 u96 96),Z1505,Z1505⟩,⟨(R u45 Z2337 45),(R Z7308 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u26 26),(R (R Z4816 u87 87) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1574,Z5835,Z1574,Z1574⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7339 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z192,Z3637,Z192,Z192⟩,⟨Z1034,(R Z5002 u96 96),Z1034,Z1034⟩,⟨Z1875,Z6410,Z1875,Z1875⟩,⟨(R u56 Z2647 56),(R Z7503 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 Z381 70),Z4008,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1203,(R Z5373 u96 96),Z1203,Z1203⟩,⟨Z2051,Z6780,Z2051,Z2051⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7668,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z599,Z4496,Z599,Z599⟩,⟨Z1397,(R Z5574 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R Z7098 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R Z4859 u96 96),Z960,Z960⟩,⟨(R u64 Z1629 64),Z6005,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2512 113),(R Z7378 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3688,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1090 u87 87),Z5044,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1898 45),Z6478,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),Z7553,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,(R Z4082 u96 96),Z398,Z398⟩,⟨Z1222,(R Z5420 u87 87),Z1222,Z1222⟩,⟨Z2076,Z6812,Z2076,Z2076⟩,⟨Z2942,Z7744,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4564 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1430,(R Z5708 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2274 107),Z7146,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z4883,Z996,Z996⟩,⟨Z1755,Z6178,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z7414 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨(R u70 Z1124 70),(R Z5258 u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1973 70),Z6562,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u56 Z2749 56),(R Z7597 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4220,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1286 90),(R Z5470 u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2984,(R Z7792 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z747 u16 16),Z4662,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1459,(R Z5756 u96 96),Z1459,Z1459⟩,⟨(R u109 Z2322 109),(R Z7229 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨Z165,Z3572,Z165,Z165⟩,⟨Z1018,Z4949,Z1018,Z1018⟩,⟨Z1833,(R Z6286 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z7455 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3842,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1155,Z5300,Z1155,Z1155⟩,⟨Z2021,Z6690,Z2021,Z2021⟩,⟨(R Z2786 u120 120),Z7628,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4332 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5522 u87 87) u96 96),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,Z7041,Z2205,Z2205⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z805 78),Z4749,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1513 u94 94),(R Z5781 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7318 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z828 u96 96),(R Z4785 u87 87),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1521,Z5797,Z1521,Z1521⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7324 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z176,Z3598,Z176,Z176⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨Z1856,Z6334,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7462,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3854,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1161,Z5316,Z1161,Z1161⟩,⟨Z2032,(R Z6739 u94 94),Z2032,Z2032⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7652 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4384 u87 87) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1383,(R (R Z5543 u87 87) u96 96),Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R (R Z7059 u16 16) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z923 90),(R Z4823 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1583,Z5854,Z1583,Z1583⟩,⟨(R u49 Z2492 49),(R Z7355 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3654,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1039,(R Z5014 u96 96),Z1039,Z1039⟩,⟨Z1881,Z6430,Z1881,Z1881⟩,⟨Z2668,(R Z7522 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z387,Z4028,Z387,Z387⟩,⟨(R u56 Z1208 56),(R Z5380 u96 96),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2057 56),Z6788,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2856 56),Z7678,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z611,Z4526,Z611,Z611⟩,⟨Z1404,Z5658,Z1404,Z1404⟩,⟨(R u43 Z2245 43),Z7112,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3464,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z984 u87 87),(R Z4865 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1638 64),Z6022,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2517 113),(R Z7388 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3719,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1096,Z5219,Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z6506,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z7570,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5444 u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2084,Z6822,Z2084,Z2084⟩,⟨(R Z2968 u26 26),(R Z7773 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4580 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1435 u26 26),(R Z5714 u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2294,Z7163,Z2294,Z2294⟩,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,Z4891,Z1001,Z1001⟩,⟨Z1781,(R Z6198 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z7419,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z310,Z3797,Z310,Z310⟩,⟨(R u70 Z1133 70),(R Z5270 u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1984 70),(R Z6590 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2769,(R Z7602 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4244,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1337 90),Z5483,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2174,Z6858,Z2174,Z2174⟩,⟨Z2989,Z7818,Z2989,Z2989⟩⟩,⟨⟨Z755,Z4684,Z755,Z755⟩,⟨Z1471,(R Z5763 u96 96),Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z7272,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4793,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5814,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z183,Z3613,Z183,Z183⟩,⟨Z1027,(R Z4977 u87 87),Z1027,Z1027⟩,⟨Z1863,(R Z6366 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z7470,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,⟨Z1165,(R (R Z5330 u87 87) u96 96),Z1165,Z1165⟩,⟨(R Z2043 u111 111),Z6758,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2844 56),(R Z7656 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z559,(R Z4402 u87 87),Z559,Z559⟩,⟨Z1389,(R (R Z5548 u87 87) u96 96),Z1389,Z1389⟩,⟨(R u107 Z2229 107),(R Z7073 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4846,Z932,Z932⟩,⟨(R Z1594 u63 63),Z5962,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2505 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3672,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1044,(R Z5019 u96 96),Z1044,Z1044⟩,⟨Z1885,Z6450,Z1885,Z1885⟩,⟨(R Z2675 u120 120),(R Z7533 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u70 Z391 70),Z4042,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u56 Z1214 56),Z5394,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2062,Z6799,Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7701 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z615,(R Z4554 u96 96),Z615,Z615⟩,⟨Z1413,(R Z5670 u96 96),Z1413,Z1413⟩,⟨(R u43 Z2251 43),Z7129,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨⟨Z88,Z3489,Z88,Z88⟩,⟨Z989,Z4870,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6126,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z7399,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3756,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1102,(R (R Z5225 u87 87) u96 96),Z1102,Z1102⟩,⟨Z1955,Z6526,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7574,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,⟨(R Z1275 u26 26),Z5458,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2093,Z6826,Z2093,Z2093⟩,⟨Z2973,(R Z7782 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4612,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 Z1443 90),Z5735,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2308 45),(R Z7182 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z152,Z3540,Z152,Z152⟩,⟨Z1005,Z4901,Z1005,Z1005⟩,⟨(R u43 Z1801 43),Z6226,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),Z7429,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z326,Z3811,Z326,Z326⟩,⟨(R Z1143 u94 94),(R Z5275 u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u70 Z1989 70),Z6638,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2779,Z7608,Z2779,Z2779⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4270,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1347 90),Z5492,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,Z6866,Z2178,Z2178⟩,⟨Z2999,Z7833,Z2999,Z2999⟩⟩,⟨⟨Z767,Z4704,Z767,Z767⟩,⟨Z1484,(R Z5769 u96 96),Z1484,Z1484⟩,⟨(R u45 Z2331 45),(R Z7301 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4807,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5826,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨Z2479,(R Z7336 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z1031,Z4997,Z1031,Z1031⟩,⟨Z1870,Z6394,Z1870,Z1870⟩,⟨Z2628,Z7479,Z2628,Z2628⟩⟩,⟨⟨(R Z378 u16 16),Z3976,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1172,(R Z5363 u96 96),Z1172,Z1172⟩,⟨(R Z2048 u111 111),(R Z6773 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7662,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4416 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1393,(R Z5567 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z7089,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z957,Z4853,Z957,Z957⟩,⟨(R (R Z1619 u87 87) u96 96),Z5986,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2509 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1067,Z5031,Z1067,Z1067⟩,⟨Z1889,Z6469,Z1889,Z1889⟩,⟨(R Z2679 u120 120),Z7541,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u70 Z395 70),Z4076,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u56 Z1219 56),Z5409,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2067,Z6806,Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R Z7737 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4559 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1421,Z5699,Z1421,Z1421⟩,⟨(R u107 Z2271 107),(R Z7140 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,Z4877,Z993,Z993⟩,⟨Z1731,Z6154,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z7407,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3761,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1110,Z5247,Z1110,Z1110⟩,⟨(R Z1966 u6 6),Z6550,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,(R Z7588 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z483 u26 26),Z4212,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1281 90),(R Z5466 u96 96),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2100 u120 120),Z6844,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u90 Z2979 90),(R Z7787 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4638,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u90 Z1453 90),Z5750,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2315 109),(R Z7218 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z161,Z3555,Z161,Z161⟩,⟨Z1009,Z4941,Z1009,Z1009⟩,⟨(R u107 Z1819 107),(R Z6266 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z7449,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨Z1152,Z5293,Z1152,Z1152⟩,⟨Z2017,Z6666,Z2017,Z2017⟩,⟨(R Z2783 u120 120),Z7618,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4329 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5501,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,Z6872,Z2202,Z2202⟩,⟨(R u107 Z3033 107),Z7838,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z775 u111 111),Z4745,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1506,(R Z5776 u96 96),Z1506,Z1506⟩,⟨(R u109 Z2356 109),(R (R Z7311 u16 16) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,(R Z4817 u87 87),Z906,Z906⟩,⟨Z1575,Z5840,Z1575,Z1575⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7340 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z193,Z3639,Z193,Z193⟩,⟨Z1035,Z5003,Z1035,Z1035⟩,⟨Z1876,(R Z6414 u94 94),Z1876,Z1876⟩,⟨Z2652,Z7504,Z2652,Z2652⟩⟩,⟨⟨(R u70 Z382 70),(R Z4010 u96 96),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1204,(R Z5374 u96 96),Z1204,Z1204⟩,⟨(R u56 Z2052 56),Z6781,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),Z7669,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z605,Z4504,Z605,Z605⟩,⟨Z1398,(R Z5578 u87 87),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),Z7103,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z962,(R Z4860 u96 96),Z962,Z962⟩,⟨Z1630,Z6006,Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R Z7379 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3707,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1091 u87 87),Z5045,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1905 45),Z6482,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),Z7555,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z399,(R Z4084 u96 96),Z399,Z399⟩,⟨Z1239,(R (R Z5421 u87 87) u96 96),Z1239,Z1239⟩,⟨Z2077,Z6813,Z2077,Z2077⟩,⟨Z2946,Z7748,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4568 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1431,(R Z5709 u96 96),Z1431,Z1431⟩,⟨(R u107 Z2275 107),Z7147,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z4884,Z997,Z997⟩,⟨Z1756,Z6182,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z7415,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z302,Z3771,Z302,Z302⟩,⟨Z1125,Z5265,Z1125,Z1125⟩,⟨(R u70 Z1976 70),(R Z6574 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u56 Z2750 56),(R Z7598 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u90 Z488 90),Z4224,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1287 90),(R Z5471 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2985 90),Z7797,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4664,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1464 u96 96),(R Z5758 u96 96),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 Z2323 109),Z7232,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨Z172,Z3574,Z172,Z172⟩,⟨Z1019,Z4950,Z1019,Z1019⟩,⟨Z1837,Z6298,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7456 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,Z3843,Z348,Z348⟩,⟨Z1156,Z5304,Z1156,Z1156⟩,⟨Z2025,Z6694,Z2025,Z2025⟩,⟨Z2787,(R Z7634 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z545 107),Z4358,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5529 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2206,(R Z7054 u16 16),Z2206,Z2206⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u78 Z807 78),(R Z4770 u87 87),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1514 u94 94),(R Z5786 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2360 109),(R Z7320 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31368 ok31368)
