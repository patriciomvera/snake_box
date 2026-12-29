import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s29070 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 210255) (lf 5637) (lf 5637)) (node (lf 22726658697) (lf 11977609993240) (lf 22726658697) (lf 22726658697)) (node (lf 25684696735) (lf 17477865619500) (lf 25684696735) (lf 25684696735)) (node (lf 119401) (lf 5992631513925640) (lf 119401) (lf 119401))) (node (node (lf 11565309168772) (lf 13423691717656) (lf 11565309168772) (lf 11565309168772)) (node (lf 31855040141) (lf 23110637596) (lf 31855040141) (lf 31855040141)) (node (lf 8177645701663880) (lf 7472855764734010) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773993) (lf 8596275604768780) (lf 62773993) (lf 62773993))) (node (node (lf 13380115) (lf 26217578540) (lf 13380115) (lf 13380115)) (node (lf 6589012521) (lf 6556271619103774) (lf 6589012521) (lf 6589012521)) (node (lf 42567) (lf 15343269451784) (lf 42567) (lf 42567)) (node (lf 32298555) (lf 6626776460582932) (lf 32298555) (lf 32298555))) (node (node (lf 10069198377858062) (lf 14183106911304) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 86681) (lf 14591099699240) (lf 86681) (lf 86681)) (node (lf 113365) (lf 15346766466084) (lf 113365) (lf 113365)) (node (lf 210207) (lf 6626366559638566) (lf 210207) (lf 210207)))) (node (node (node (lf 83591) (lf 213345) (lf 83591) (lf 83591)) (node (lf 61166217) (lf 13764315349016) (lf 61166217) (lf 61166217)) (node (lf 21998972991536) (lf 17478134038574) (lf 21998972991536) (lf 21998972991536)) (node (lf 65393321) (lf 7330049980126216) (lf 65393321) (lf 65393321))) (node (node (lf 53302923) (lf 26216517660) (lf 53302923) (lf 53302923)) (node (lf 6589011471) (lf 24452819996) (lf 6589011471) (lf 6589011471)) (node (lf 14919441935) (lf 8953897938382906) (lf 14919441935) (lf 14919441935)) (node (lf 124531) (lf 6274931663331340) (lf 124531) (lf 124531))) (node (node (lf 8139287) (lf 23396663342) (lf 8139287) (lf 8139287)) (node (lf 7933290003) (lf 21226356766) (lf 7933290003) (lf 7933290003)) (node (lf 126615) (lf 15343538936844) (lf 126615) (lf 126615)) (node (lf 33618507964) (lf 12254925841450) (lf 33618507964) (lf 33618507964))) (node (node (lf 26147) (lf 17070130262094) (lf 26147) (lf 26147)) (node (lf 5660817894048293930) (lf 11980291202092) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 118501) (lf 15972892725286) (lf 118501) (lf 118501)) (node (lf 208167) (lf 8319477040074790) (lf 208167) (lf 208167)))) (node (node (node (lf 18098693) (lf 209257) (lf 18098693) (lf 18098693)) (node (lf 8245123388097674) (lf 8739900922829848) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 15696546595972) (lf 8949636793922614) (lf 15696546595972) (lf 15696546595972)) (node (lf 8812479994762410) (lf 7331836686534664) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 12328459) (lf 33328787484) (lf 12328459) (lf 12328459)) (node (lf 14910508559) (lf 33317486620) (lf 14910508559) (lf 14910508559)) (node (lf 10892384841) (lf 28479367232) (lf 10892384841) (lf 10892384841)) (node (lf 65399509) (lf 8597924872222732) (lf 65399509) (lf 65399509))) (node (node (lf 19253271211016) (lf 17480967322678) (lf 19253271211016) (lf 19253271211016)) (node (lf 47008405) (lf 17475986571294) (lf 47008405) (lf 47008405)) (node (lf 65385161) (lf 16247763818508) (lf 65385161) (lf 65385161)) (node (lf 31769153) (lf 16380510395452) (lf 31769153) (lf 31769153))) (node (node (lf 85543) (lf 11977602119704) (lf 85543) (lf 85543)) (node (lf 11122667829090332) (lf 12804928074796) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 30724709) (lf 14525088692272) (lf 30724709) (lf 30724709)) (node (lf 202035) (lf 6909079831214128) (lf 202035) (lf 202035)))) (node (node (node (lf 37556871) (lf 203659) (lf 37556871) (lf 37556871)) (node (lf 14642600485) (lf 11979749609500) (lf 14642600485) (lf 14642600485)) (node (lf 5912387943877871624) (lf 7473267544726582) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12886153763527726) (lf 13078212148236) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 7259959083209862) (lf 17480961031198) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25681548967) (lf 17488066179100) (lf 25681548967) (lf 25681548967)) (node (lf 108179) (lf 17482429013068) (lf 108179) (lf 108179)) (node (lf 66973415) (lf 6626088460504078) (lf 66973415) (lf 66973415))) (node (node (lf 15482395) (lf 26894700608) (lf 15482395) (lf 15482395)) (node (lf 10915271640894486) (lf 8948810281147432) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 128735) (lf 29972572180) (lf 128735) (lf 128735)) (node (lf 213265) (lf 7330466055086116) (lf 213265) (lf 213265))) (node (node (lf 8104935922943110) (lf 11565293129752) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740691487) (lf 13767005999148) (lf 8740691487) (lf 8740691487)) (node (lf 64342693) (lf 5850244757067784) (lf 64342693) (lf 64342693)) (node (lf 220481) (lf 8317830725410876) (lf 220481) (lf 220481))))) (node (node (node (node (lf 9735) (lf 221519) (lf 9735) (lf 9735)) (node (lf 31319216807) (lf 12527362665496) (lf 31319216807) (lf 31319216807)) (node (lf 34275684015) (lf 12530323844142) (lf 34275684015) (lf 34275684015)) (node (lf 12674634408839208) (lf 8174062599686152) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 13766483841668) (lf 26212341784) (lf 13766483841668) (lf 13766483841668)) (node (lf 31856089741) (lf 12805191785500) (lf 31856089741) (lf 31856089741)) (node (lf 5948486421909898250) (lf 14593515624506) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62771889) (lf 6696456936770572) (lf 62771889) (lf 62771889))) (node (node (lf 11416119827) (lf 14591657289772) (lf 11416119827) (lf 11416119827)) (node (lf 12869161) (lf 8737702704864286) (lf 12869161) (lf 12869161)) (node (lf 111315) (lf 15346759126024) (lf 111315) (lf 111315)) (node (lf 128699) (lf 12116681580580) (lf 128699) (lf 128699))) (node (node (lf 7821947101064334) (lf 27700010060) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 33333792920) (lf 13766469128232) (lf 33333792920) (lf 33333792920)) (node (lf 48671) (lf 14525085546532) (lf 48671) (lf 48671)) (node (lf 218399) (lf 6697147621204006) (lf 218399) (lf 218399)))) (node (node (node (lf 99979) (lf 220075) (lf 99979) (lf 99979)) (node (lf 5370334616419582986) (lf 20426293272) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 102083) (lf 17065815611438) (lf 102083) (lf 102083)) (node (lf 29153899) (lf 7330462296989704) (lf 29153899) (lf 29153899))) (node (node (lf 11811341) (lf 26220194844) (lf 11811341) (lf 11811341)) (node (lf 14911036967) (lf 13768878748700) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853485732878) (lf 26868748352) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64874163) (lf 7330462833860620) (lf 64874163) (lf 64874163))) (node (node (lf 14433815) (lf 17478143769646) (lf 14433815) (lf 14433815)) (node (lf 10774259140674578) (lf 17063668121630) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 23374409) (lf 29972568076) (lf 23374409) (lf 23374409)) (node (lf 130687) (lf 16240655521834) (lf 130687) (lf 130687))) (node (node (lf 91811) (lf 17070935568468) (lf 91811) (lf 91811)) (node (lf 25684698795) (lf 7471067179277356) (lf 25684698795) (lf 25684698795)) (node (lf 117411) (lf 14525087119402) (lf 117411) (lf 117411)) (node (lf 203051) (lf 8315629286219818) (lf 203051) (lf 203051)))) (node (node (node (lf 43324037) (lf 209261) (lf 43324037) (lf 43324037)) (node (lf 6588487205) (lf 17062862831640) (lf 6588487205) (lf 6588487205)) (node (lf 60658375) (lf 14592978747446) (lf 60658375) (lf 60658375)) (node (lf 12814616116631596) (lf 8599298724896776) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 20725263) (lf 13423424854046) (lf 20725263) (lf 20725263)) (node (lf 5444222897855681550) (lf 17069305270300) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 21274185) (lf 34124382272) (lf 21274185) (lf 21274185)) (node (lf 125669) (lf 7331837223405580) (lf 125669) (lf 125669))) (node (node (lf 40185481) (lf 25007265850) (lf 40185481) (lf 40185481)) (node (lf 125629) (lf 6556135522326568) (lf 125629) (lf 125629)) (node (lf 47691) (lf 29972569102) (lf 47691) (lf 47691)) (node (lf 201987) (lf 6626091413294116) (lf 201987) (lf 201987))) (node (node (lf 5298136284355380230) (lf 14588952197144) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 49641133) (lf 8738529217639468) (lf 49641133) (lf 49641133)) (node (lf 28625445) (lf 16247773255728) (lf 28625445) (lf 28625445)) (node (lf 214327) (lf 8386823469955120) (lf 214327) (lf 214327)))) (node (node (node (lf 43851399) (lf 219513) (lf 43851399) (lf 43851399)) (node (lf 8199096845) (lf 22568521756) (lf 8199096845) (lf 8199096845)) (node (lf 31325523593) (lf 8740317266225206) (lf 31325523593) (lf 31325523593)) (node (lf 66969319) (lf 16239308101644) (lf 66969319) (lf 66969319))) (node (node (lf 12852745) (lf 22591340584) (lf 12852745) (lf 12852745)) (node (lf 32128196267) (lf 11566103679006) (lf 32128196267) (lf 32128196267)) (node (lf 6128983214411523140) (lf 33317503052) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 127609) (lf 6626363338413070) (lf 127609) (lf 127609))) (node (node (lf 49100435) (lf 27700010048) (lf 49100435) (lf 49100435)) (node (lf 50163367) (lf 7260510164118568) (lf 50163367) (lf 50163367)) (node (lf 108187) (lf 28364587050) (lf 108187) (lf 108187)) (node (lf 205077) (lf 6626916047021092) (lf 205077) (lf 205077))) (node (node (lf 14103629349) (lf 8948395816800280) (lf 14103629349) (lf 14103629349)) (node (lf 8471211551) (lf 14591636576300) (lf 8471211551) (lf 8471211551)) (node (lf 29151847) (lf 7327988395808776) (lf 29151847) (lf 29151847)) (node (lf 206149) (lf 8390123615475772) (lf 206149) (lf 206149))))) (node (node (node (node (lf 4650039322884967428) (lf 221525) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 46486181) (lf 8949357889481752) (lf 46486181) (lf 46486181)) (node (lf 17480431529134) (lf 8738529486074926) (lf 17480431529134) (lf 17480431529134)) (node (lf 12674634408300584) (lf 6626087655197704) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 19668491) (lf 21917384728) (lf 19668491) (lf 19668491)) (node (lf 6626779844921484) (lf 23379074076) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14651005453) (lf 7473268081597498) (lf 14651005453) (lf 14651005453)) (node (lf 62235313) (lf 6204150601765900) (lf 62235313) (lf 62235313))) (node (node (lf 9716662359303172) (lf 17065558470700) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 17064493) (lf 12528176360478) (lf 17064493) (lf 17064493)) (node (lf 111255) (lf 14525078206472) (lf 111255) (lf 111255)) (node (lf 65922747) (lf 14315704852516) (lf 65922747) (lf 65922747))) (node (node (lf 7824008685366414) (lf 51167308) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16525326907) (lf 17477328738344) (lf 16525326907) (lf 16525326907)) (node (lf 12391577405141072) (lf 16246159497252) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 202021) (lf 6909078489036838) (lf 202021) (lf 202021)))) (node (node (node (lf 68101) (lf 202083) (lf 68101) (lf 68101)) (node (lf 5372024291182003210) (lf 13764321644568) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 13578312261) (lf 17065815621678) (lf 13578312261) (lf 13578312261)) (node (lf 28087851) (lf 6909074462504968) (lf 28087851) (lf 28087851))) (node (node (lf 4830535840238408708) (lf 26886311964) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8468059687) (lf 24989692956) (lf 8468059687) (lf 8468059687)) (node (lf 32132931215) (lf 28476217408) (lf 32132931215) (lf 32132931215)) (node (lf 13096848487663700) (lf 8597100238495756) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 48050839) (lf 14182432414774) (lf 48050839) (lf 48050839)) (node (lf 49112723) (lf 14589757528094) (lf 49112723) (lf 49112723)) (node (lf 31769177) (lf 14523468636172) (lf 31769177) (lf 31769177)) (node (lf 17557085609182) (lf 13080364874800) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10276865685341188) (lf 17483252431956) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8809175004828826) (lf 12530047020076) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 124651) (lf 14526160865322) (lf 124651) (lf 124651)) (node (lf 210223) (lf 7331291494119466) (lf 210223) (lf 210223)))) (node (node (node (lf 51714693) (lf 204143) (lf 51714693) (lf 51714693)) (node (lf 8199099941) (lf 11840967949340) (lf 8199099941) (lf 8199099941)) (node (lf 10890808901) (lf 7472855227863094) (lf 10890808901) (lf 10890808901)) (node (lf 121573) (lf 11015017211916) (lf 121573) (lf 121573))) (node (node (lf 23529856647) (lf 13770109259806) (lf 23529856647) (lf 23529856647)) (node (lf 23802500751) (lf 33317492764) (lf 23802500751) (lf 23802500751)) (node (lf 25469517) (lf 17481623705672) (lf 25469517) (lf 25469517)) (node (lf 31780407) (lf 8319473550413836) (lf 31780407) (lf 31780407))) (node (node (lf 29167530633) (lf 14594750326842) (lf 29167530633) (lf 29167530633)) (node (lf 49629845) (lf 7259822969346088) (lf 49629845) (lf 49629845)) (node (lf 38427) (lf 15348102881294) (lf 38427) (lf 38427)) (node (lf 207763) (lf 6274522567693348) (lf 207763) (lf 207763))) (node (node (lf 5299825684776764422) (lf 6062590089247768) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 97855) (lf 14179318136876) (lf 97855) (lf 97855)) (node (lf 62247653) (lf 16246165788732) (lf 62247653) (lf 62247653)) (node (lf 198973) (lf 8175856285416508) (lf 198973) (lf 198973)))) (node (node (node (lf 70153) (lf 213919) (lf 70153) (lf 70153)) (node (lf 5408123594653062156) (lf 17477328719900) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 31329723081) (lf 8953897401511990) (lf 31329723081) (lf 31329723081)) (node (lf 66969263) (lf 6203738284902412) (lf 66969263) (lf 66969263))) (node (node (lf 21240329) (lf 17065021599784) (lf 21240329) (lf 21240329)) (node (lf 32123997839) (lf 6556134180149278) (lf 32123997839) (lf 32123997839)) (node (lf 8600134121530564) (lf 8951426721556558) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65399529) (lf 7331287736023054) (lf 65399529) (lf 65399529))) (node (node (lf 9998687764228108) (lf 51167296) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33201942183) (lf 12804391203880) (lf 33201942183) (lf 33201942183)) (node (lf 8811378329097370) (lf 29979918396) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 214297) (lf 8175715625236516) (lf 214297) (lf 214297))) (node (node (lf 6587435529) (lf 11840167893016) (lf 6587435529) (lf 6587435529)) (node (lf 17062196767) (lf 7473266202549292) (lf 17062196767) (lf 17062196767)) (node (lf 27037223) (lf 7328125834763272) (lf 27037223) (lf 27037223)) (lf 216393)))) (node (node (node (node (lf 83589) (lf 212315) (lf 83589) (lf 83589)) (node (lf 31317117577) (lf 7260782894543896) (lf 31317117577) (lf 31317117577)) (node (lf 8740698673) (lf 14179586572334) (lf 8740698673) (lf 8740698673)) (node (lf 65393381) (lf 8314937528044552) (lf 65393381) (lf 65393381))) (node (node (lf 44898955) (lf 17476664491032) (lf 44898955) (lf 44898955)) (node (lf 8316454338906252) (lf 24444431388) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 5984585725245949964) (lf 8740317803096122) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 16386971771056) (lf 7330050516997132) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 55913107) (lf 13425308103726) (lf 55913107) (lf 55913107)) (node (lf 46489257) (lf 12803054269470) (lf 46489257) (lf 46489257)) (node (lf 114375) (lf 14527762571272) (lf 114375) (lf 114375)) (node (lf 64346813) (lf 16789606033444) (lf 64346813) (lf 64346813))) (node (node (lf 82584) (lf 34142485580) (lf 82584) (lf 82584)) (node (lf 8202769947) (lf 17065010315304) (lf 8202769947) (lf 8202769947)) (node (lf 54887) (lf 15347303863334) (lf 54887) (lf 54887)) (node (lf 197927) (lf 8386822127777830) (lf 197927) (lf 197927)))) (node (node (node (lf 5511685) (lf 199017) (lf 5511685) (lf 5511685)) (node (lf 25144678027) (lf 20426299416) (lf 25144678027) (lf 25144678027)) (node (lf 15696547384002) (lf 7049680686969910) (lf 15696547384002) (lf 15696547384002)) (node (lf 62248619) (lf 8386818101245960) (lf 62248619) (lf 62248619))) (node (node (lf 45161098) (lf 28496930844) (lf 45161098) (lf 45161098)) (node (lf 14914706987) (lf 19955740) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252632206) (lf 14596199980096) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65399539) (lf 7331287467587596) (lf 65399539) (lf 65399539))) (node (node (lf 78361) (lf 26220216374) (lf 78361) (lf 78361)) (node (lf 96947) (lf 14589760677918) (lf 96947) (lf 96947)) (node (lf 31765017) (lf 14525347691532) (lf 31765017) (lf 31765017)) (node (lf 8989227831901374) (lf 13494292351036) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 10280714512909316) (lf 34142485600) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740173357) (lf 8738254339730476) (lf 8740173357) (lf 8740173357)) (node (lf 100003) (lf 16247771682858) (lf 100003) (lf 100003)) (node (lf 201009) (lf 8175853869497386) (lf 201009) (lf 201009)))) (node (node (node (lf 69127) (lf 199029) (lf 69127) (lf 69127)) (node (lf 14645746219) (lf 21231582236) (lf 14645746219) (lf 14645746219)) (node (lf 14114132489) (lf 14592978753590) (lf 14114132489) (lf 14114132489)) (node (lf 17074789935) (lf 11703822603276) (lf 17074789935) (lf 17074789935))) (node (node (lf 14177456166022) (lf 26213924894) (lf 14177456166022) (lf 14177456166022)) (node (lf 32124526247) (lf 28479367196) (lf 32124526247) (lf 32124526247)) (node (lf 43603) (lf 17069305282632) (lf 43603) (lf 43603)) (node (lf 65400551) (lf 16376747580430) (lf 65400551) (lf 65400551))) (node (node (lf 8141339) (lf 17068651507770) (lf 8141339) (lf 8141339)) (node (lf 8470160935) (lf 8948672842192936) (lf 8470160935) (lf 8470160935)) (node (lf 113363) (lf 15972886433806) (lf 113363) (lf 113363)) (node (lf 222127) (lf 8174478674646052) (lf 222127) (lf 222127))) (node (node (lf 6415535501558918) (lf 8947708622027800) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062723131) (lf 17477865603116) (lf 17062723131) (lf 17062723131)) (node (lf 64346853) (lf 15972899016766) (lf 64346853) (lf 64346853)) (node (lf 213313) (lf 8176268602279996) (lf 213313) (lf 213313)))) (node (node (node (lf 9808654857) (lf 26212317208) (lf 9808654857) (lf 9808654857)) (node (lf 25412589221) (lf 13766999693340) (lf 25412589221) (lf 25412589221)) (node (lf 8177645701663940) (lf 14593515618362) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288291535) (lf 7329638200133644) (lf 34288291535) (lf 34288291535))) (node (node (lf 18702447680524) (lf 13425307579436) (lf 18702447680524) (lf 18702447680524)) (node (lf 8386960926004366) (lf 11840981587998) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8600133718083732) (lf 17070915895380) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 11703824700436) (lf 128635) (lf 128635))) (node (node (lf 9998691925764108) (lf 33337176128) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 127671) (lf 8949634914874408) (lf 127671) (lf 127671)) (node (lf 25475613) (lf 31197053032) (lf 25475613) (lf 25475613)) (node (lf 212253) (lf 8316590553594916) (lf 212253) (lf 212253))) (node (node (lf 10417878186084360) (lf 11840176281624) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 17062190623) (lf 14591639726124) (lf 17062190623) (lf 17062190623)) (node (lf 62770855) (lf 12116138418184) (lf 62770855) (lf 62770855)) (lf 212301))))) (node (node (node (node (node (lf 9733) (lf 213327) (lf 9733) (lf 9733)) (node (lf 31317118629) (lf 11977615236120) (lf 31317118629) (lf 31317118629)) (node (lf 34275686063) (lf 8953896059334700) (lf 34275686063) (lf 34275686063)) (node (lf 16267922985) (lf 6203737748031496) (lf 16267922985) (lf 16267922985))) (node (node (lf 13764332424324) (lf 13424765463576) (lf 13764332424324) (lf 13764332424324)) (node (lf 25413638821) (lf 17065547159580) (lf 25413638821) (lf 25413638821)) (node (lf 8177645701662856) (lf 13768885047354) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773969) (lf 5992769489751052) (lf 62773969) (lf 62773969))) (node (node (lf 13383187) (lf 13767023562796) (lf 13383187) (lf 13383187)) (node (lf 8737021485) (lf 11978412153886) (lf 8737021485) (lf 8737021485)) (node (lf 36375) (lf 15343537888264) (lf 36375) (lf 36375)) (node (lf 130811) (lf 8175713477752852) (lf 130811) (lf 130811))) (node (node (lf 10069198377856014) (lf 26894712904) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 127657) (lf 22573776936) (lf 127657) (lf 127657)) (node (lf 49759) (lf 14522669618212) (lf 49759) (lf 49759)) (node (lf 213279) (lf 8174478943081510) (lf 213279) (lf 213279)))) (node (node (node (lf 99975) (lf 215393) (lf 99975) (lf 99975)) (node (lf 8174891678910600) (lf 20421050392) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 35395) (lf 8950597792862254) (lf 35395) (lf 35395)) (node (lf 61182633) (lf 8174474916549640) (lf 61182633) (lf 61182633))) (node (node (lf 72205) (lf 23128201244) (lf 72205) (lf 72205)) (node (lf 14911036971) (lf 17066889341980) (lf 14911036971) (lf 14911036971)) (node (lf 14918915599) (lf 26863505472) (lf 14918915599) (lf 14918915599)) (node (lf 30729779) (lf 6626775386841100) (lf 30729779) (lf 30729779))) (node (node (lf 14430743) (lf 26218119214) (lf 14430743) (lf 14430743)) (node (lf 15450533427) (lf 14177439088670) (lf 15450533427) (lf 15450533427)) (node (lf 8670640303869078) (lf 15344344246284) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33616410812) (lf 12942120613930) (lf 33616410812) (lf 33616410812))) (node (node (lf 84643) (lf 17482447125582) (lf 84643) (lf 84643)) (node (lf 5660817894048289818) (lf 7048854711065644) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 120549) (lf 14523476500522) (lf 120549) (lf 120549)) (node (lf 214313) (lf 6626779413372970) (lf 214313) (lf 214313)))) (node (node (node (lf 18106885) (lf 199021) (lf 18106885) (lf 18106885)) (node (lf 8245948021818506) (lf 14588955371544) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20746823) (lf 13768341880886) (lf 20746823) (lf 20746823)) (node (lf 121453) (lf 8177086256685064) (lf 121453) (lf 121453))) (node (node (lf 20717067) (lf 33337176092) (lf 20717067) (lf 20717067)) (node (lf 14914706959) (lf 34124365852) (lf 14914706959) (lf 14914706959)) (node (lf 13040393805) (lf 17070915889216) (lf 13040393805) (lf 13040393805)) (node (lf 127733) (lf 7331424906542092) (lf 127733) (lf 127733))) (node (node (lf 19253271209992) (lf 25007259706) (lf 19253271209992) (lf 19253271209992)) (node (lf 64317093) (lf 8953894180286494) (lf 64317093) (lf 64317093)) (node (lf 56988313) (lf 16385202773004) (lf 56988313) (lf 56988313)) (node (lf 197891) (lf 16792827258940) (lf 197891) (lf 197891))) (node (node (lf 7394316839) (lf 12802238986264) (lf 7394316839) (lf 7394316839)) (node (lf 21723960603692) (lf 7260785578898476) (lf 21723960603692) (lf 21723960603692)) (node (lf 27576901) (lf 15349722413104) (lf 27576901) (lf 27576901)) (node (lf 205107) (lf 7331292299425840) (lf 205107) (lf 205107)))) (node (node (node (lf 39654023) (lf 213369) (lf 39654023) (lf 39654023)) (node (lf 8200149517) (lf 12804386476060) (lf 8200149517) (lf 8200149517)) (node (lf 31325523653) (lf 8739904949361718) (lf 31325523653) (lf 31325523653)) (node (lf 66969323) (lf 13490529011724) (lf 66969323) (lf 66969323))) (node (node (lf 3938825) (lf 11842341328936) (lf 3938825) (lf 3938825)) (node (lf 23533014671) (lf 6063278089326622) (lf 23533014671) (lf 23533014671)) (node (lf 109141) (lf 28479367244) (lf 109141) (lf 109141)) (node (lf 66973367) (lf 7329775907523598) (lf 66973367) (lf 66973367))) (node (node (lf 41760403) (lf 42768448) (lf 41760403) (lf 41760403)) (node (lf 10915272581729302) (lf 12529510149160) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 114331) (lf 14522665423892) (lf 114331) (lf 114331)) (node (lf 216337) (lf 8174890991509540) (lf 216337) (lf 216337))) (node (node (lf 86569) (lf 7259545943953432) (lf 86569) (lf 86569)) (node (lf 17062723119) (lf 8739491290320940) (lf 17062723119) (lf 17062723119)) (node (lf 60132005) (lf 6202088480577544) (lf 60132005) (lf 60132005)) (node (lf 222127) (lf 8388199470112828) (lf 222127) (lf 222127))))) (node (node (node (node (lf 34311) (lf 212309) (lf 34311) (lf 34311)) (node (lf 44387977) (lf 12527365811224) (lf 44387977) (lf 44387977)) (node (lf 34275683999) (lf 8738254608165934) (lf 34275683999) (lf 34275683999)) (node (lf 12673603213496360) (lf 8314800089090056) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 71179) (lf 14182424550424) (lf 71179) (lf 71179)) (node (lf 31859235493) (lf 23370685468) (lf 31859235493) (lf 31859235493)) (node (lf 61710027) (lf 24989702202) (lf 61710027) (lf 61710027)) (node (lf 62759601) (lf 7329775639088140) (lf 62759601) (lf 62759601))) (node (node (lf 11416121877) (lf 14594746656812) (lf 11416121877) (lf 11416121877)) (node (lf 17064495) (lf 8948808938970142) (lf 17064495) (lf 17064495)) (node (lf 114393) (lf 14522662278152) (lf 114393) (lf 114393)) (node (lf 66975475) (lf 12941315307556) (lf 66975475) (lf 66975475))) (node (node (lf 7824008820896918) (lf 28496930892) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 95803) (lf 8950596987555880) (lf 95803) (lf 95803)) (node (lf 114383) (lf 15349719267364) (lf 114383) (lf 114383)) (node (lf 220447) (lf 7330466323521574) (lf 220447) (lf 220447)))) (node (node (node (lf 83603) (lf 221537) (lf 83603) (lf 83603)) (node (lf 5372024291182269986) (lf 17062862815256) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 104131) (lf 14591908161582) (lf 104131) (lf 104131)) (node (lf 28628523) (lf 8174887233413128) (lf 28628523) (lf 28628523))) (node (node (lf 20199949) (lf 26221245468) (lf 20199949) (lf 20199949)) (node (lf 8468585999) (lf 24984450076) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485730830) (lf 17069305270336) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8813030826419378) (lf 8174887770284044) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14429703) (lf 17480965225518) (lf 14429703) (lf 14429703)) (node (lf 10774259677545490) (lf 17475986554910) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 31765077) (lf 15346491738124) (lf 31765077) (lf 31765077)) (node (lf 33349183) (lf 16378094476330) (lf 33349183) (lf 33349183))) (node (node (lf 84517) (lf 17483234322467) (lf 84517) (lf 84517)) (node (lf 6697975103968410) (lf 11980299590700) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 120551) (lf 15349720840234) (lf 120551) (lf 120551)) (node (lf 204075) (lf 6626916852327466) (lf 204075) (lf 204075)))) (node (node (node (lf 51712645) (lf 197999) (lf 51712645) (lf 51712645)) (node (lf 8200149547) (lf 17475181264920) (lf 8200149547) (lf 8200149547)) (node (lf 52792967) (lf 24452825142) (lf 52792967) (lf 52792967)) (node (lf 25028545517612) (lf 8319473013542920) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 20733455) (lf 13423693290526) (lf 20733455) (lf 20733455)) (node (lf 5444222897855679502) (lf 17481623703580) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 25469519) (lf 17488066179136) (lf 25469519) (lf 25469519)) (node (lf 125653) (lf 8177086793555980) (lf 125653) (lf 125653))) (node (node (lf 21649238665) (lf 26221254714) (lf 21649238665) (lf 21649238665)) (node (lf 84629) (lf 11842315376680) (lf 84629) (lf 84629)) (node (lf 47643) (lf 15346492262414) (lf 47643) (lf 47643)) (node (lf 203659) (lf 7329778860313636) (lf 203659) (lf 203659))) (node (node (lf 5299825684777029154) (lf 20426274840) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 96955) (lf 8949635451745324) (lf 96955) (lf 96955)) (node (lf 30722629) (lf 16385212210224) (lf 30722629) (lf 30722629)) (node (lf 219447) (lf 8597929704060976) (lf 219447) (lf 219447)))) (node (node (node (lf 52240007) (lf 221561) (lf 52240007) (lf 52240007)) (node (lf 14645746213) (lf 14178781253660) (lf 14645746213) (lf 14645746213)) (node (lf 31327621829) (lf 8951423500331062) (lf 31327621829) (lf 31327621829)) (node (lf 62770895) (lf 16789063919628) (lf 62770895) (lf 62770895))) (node (node (lf 21241353) (lf 26216529960) (lf 21241353) (lf 21241353)) (node (lf 32123999887) (lf 8948396622106654) (lf 32123999887) (lf 32123999887)) (node (lf 6128138514200037396) (lf 34124382284) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779433) (lf 6626775655276558) (lf 31779433) (lf 31779433))) (node (node (lf 49100427) (lf 28496930880) (lf 49100427) (lf 49100427)) (node (lf 48058007) (lf 12529518537768) (lf 48058007) (lf 48058007)) (node (lf 128715) (lf 29975199786) (lf 128715) (lf 128715)) (node (lf 206101) (lf 6697971986495524) (lf 206101) (lf 206101))) (node (node (lf 6587436553) (lf 6133920906631192) (lf 6587436553) (lf 6587436553)) (node (lf 17062196791) (lf 23110653996) (lf 17062196791) (lf 17062196791)) (node (lf 27577895) (lf 8172413332232200) (lf 27577895) (lf 27577895)) (lf 209221)))) (node (node (node (node (lf 69253) (lf 210263) (lf 69253) (lf 69253)) (node (lf 23800924809) (lf 12802240574488) (lf 23800924809) (lf 23800924809)) (node (lf 17480431529118) (lf 8949635720180782) (lf 17480431529118) (lf 17480431529118)) (node (lf 65393383) (lf 6696456399899656) (lf 65393383) (lf 65393383))) (node (node (lf 4794436536768141323) (lf 26212352024) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 8316454742348964) (lf 17065815596060) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14649952781) (lf 14181201910842) (lf 14649952781) (lf 14649952781)) (node (lf 61186737) (lf 6274519346467852) (lf 61186737) (lf 61186737))) (node (node (lf 9716662896174084) (lf 17068647837740) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 17064489) (lf 8738252460682270) (lf 17064489) (lf 17064489)) (node (lf 108231) (lf 15349711927304) (lf 108231) (lf 108231)) (node (lf 65918651) (lf 15964972306468) (lf 65918651) (lf 65918651))) (node (node (lf 42286232) (lf 33328787532) (lf 42286232) (lf 42286232)) (node (lf 8202774059) (lf 14178785991720) (lf 8202774059) (lf 8202774059)) (node (lf 52837) (lf 16247770109988) (lf 52837) (lf 52837)) (node (lf 204069) (lf 7331290957248550) (lf 204069) (lf 204069)))) (node (node (node (lf 3412485) (lf 204131) (lf 3412485) (lf 3412485)) (node (lf 25144679083) (lf 8739488605966360) (lf 25144679083) (lf 25144679083)) (node (lf 5840188786643076100) (lf 17478134054958) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62773995) (lf 7331286930716680) (lf 62773995) (lf 62773995))) (node (node (lf 23122482308) (lf 26894700572) (lf 23122482308) (lf 23122482308)) (node (lf 6319525391) (lf 17067426214940) (lf 6319525391) (lf 6319525391)) (node (lf 32132402831) (lf 25204800) (lf 32132402831) (lf 32132402831)) (node (lf 25579378755668) (lf 6626912825795596) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 41758355) (lf 14592999467062) (lf 41758355) (lf 41758355)) (node (lf 63796915) (lf 21231605790) (lf 63796915) (lf 63796915)) (node (lf 25473561) (lf 15348102357004) (lf 25473561) (lf 25473561)) (node (lf 17557085600958) (lf 16241460828208) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 10280714513697314) (lf 33328787552) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8809037429298330) (lf 7049404466883628) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 120515) (lf 14527771484202) (lf 120515) (lf 120515)) (node (lf 215343) (lf 8175716430542890) (lf 215343) (lf 215343)))) (node (node (node (lf 43330181) (lf 205711) (lf 43330181) (lf 43330181)) (node (lf 6051088909) (lf 21223193628) (lf 6051088909) (lf 6051088909)) (node (lf 14114132549) (lf 13768348176438) (lf 14114132549) (lf 14114132549)) (node (lf 121517) (lf 6202638773266444) (lf 121517) (lf 121517))) (node (node (lf 27824823943) (lf 26213914654) (lf 27824823943) (lf 27824823943)) (node (lf 32124526251) (lf 34124371996) (lf 32124526251) (lf 32124526251)) (node (lf 25469513) (lf 14595397822536) (lf 25469513) (lf 25469513)) (node (lf 33353271) (lf 11291506264078) (lf 33353271) (lf 33353271))) (node (node (lf 56967833) (lf 25007276090) (lf 56967833) (lf 56967833)) (node (lf 64322213) (lf 7470929203451944) (lf 64322213) (lf 64322213)) (node (lf 63003) (lf 15348371317774) (lf 63003) (lf 63003)) (node (lf 208131) (lf 6626366291203108) (lf 208131) (lf 208131))) (node (node (lf 31052354215) (lf 10878095211544) (lf 31052354215) (lf 31052354215)) (node (lf 8740697655) (lf 14591636570156) (lf 8740697655) (lf 8740697655)) (node (lf 64344805) (lf 16247776401468) (lf 64344805) (lf 64344805)) (node (lf 203069) (lf 8316593774820412) (lf 203069) (lf 203069)))) (node (node (node (lf 10760713) (lf 210303) (lf 10760713) (lf 10760713)) (node (lf 23801976485) (lf 11980286482460) (lf 23801976485) (lf 23801976485)) (node (lf 29180138121) (lf 13768878751802) (lf 29180138121) (lf 29180138121)) (node (lf 62758575) (lf 6274107029604364) (lf 62758575) (lf 62758575))) (node (node (lf 21258765) (lf 11980317154348) (lf 21258765) (lf 21258765)) (node (lf 32128196239) (lf 11840973199390) (lf 32128196239) (lf 32128196239)) (node (lf 7755433910044820) (lf 17070110589006) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65399513) (lf 8175712672446478) (lf 65399513) (lf 65399513))) (node (node (lf 9998691925767188) (lf 33317486627) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8668436843023510) (lf 7260785042027560) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113245) (lf 29980442686) (lf 113245) (lf 113245)) (node (lf 218393) (lf 8316453114640420) (lf 218393) (lf 218393))) (node (node (lf 14105727525) (lf 7048714587756568) (lf 14105727525) (lf 14105727525)) (node (lf 8470158879) (lf 14179322862636) (lf 8470158879) (lf 8470158879)) (node (lf 62771943) (lf 7328538151626760) (lf 62771943) (lf 62771943)) (lf 221513)))) (node (node (node (node (lf 99973) (lf 215387) (lf 99973) (lf 99973)) (node (lf 46486153) (lf 12802248963096) (lf 46486153) (lf 46486153)) (node (lf 17071677) (lf 14591905005614) (lf 17071677) (lf 17071677)) (node (lf 61197001) (lf 6204150064894984) (lf 61197001) (lf 61197001))) (node (node (lf 53287563) (lf 17480959458328) (lf 53287563) (lf 53287563)) (node (lf 8316454742345868) (lf 13768341875740) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 5984586550283113484) (lf 8951424037201978) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32005791920) (lf 8174475453420556) (lf 32005791920) (lf 32005791920))) (node (node (lf 55915157) (lf 23370685475) (lf 55915157) (lf 55915157)) (node (lf 46488233) (lf 8738527338591262) (lf 46488233) (lf 46488233)) (node (lf 126687) (lf 14311929716744) (lf 126687) (lf 126687)) (node (lf 62241469) (lf 12116950016038) (lf 62241469) (lf 62241469))) (node (node (lf 18979) (lf 14596229081166) (lf 18979) (lf 18979)) (node (lf 16524801579) (lf 17477328748584) (lf 16524801579) (lf 16524801579)) (node (lf 58983) (lf 15348109172774) (lf 58983) (lf 58983)) (node (lf 200999) (lf 8175853332626470) (lf 200999) (lf 200999)))) (node (node (node (lf 9705989) (lf 201065) (lf 9705989) (lf 9705989)) (node (lf 31590276779) (lf 17062862821400) (lf 31590276779) (lf 31590276779)) (node (lf 14595424355460) (lf 12806270252086) (lf 14595424355460) (lf 14595424355460)) (node (lf 62772907) (lf 7331424369671176) (lf 62772907) (lf 62772907))) (node (node (lf 23122482308) (lf 28505319452) (lf 23122482308) (lf 23122482308)) (node (lf 14910510607) (lf 27669331996) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252630158) (lf 27674057792) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349909) (lf 8175712404011020) (lf 64349909) (lf 64349909))) (node (node (lf 19244814706696) (lf 17066900647990) (lf 19244814706696) (lf 19244814706696)) (node (lf 91813) (lf 8740314044999710) (lf 91813) (lf 91813)) (node (lf 56994505) (lf 15349981412364) (lf 56994505) (lf 56994505)) (node (lf 33354337) (lf 14318926078012) (lf 33354337) (lf 33354337))) (node (node (lf 45437605) (lf 17488084270200) (lf 45437605) (lf 45437605)) (node (lf 8740173341) (lf 8949360573836332) (lf 8740173341) (lf 8740173341)) (node (lf 8530729332999330) (lf 16383600024618) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203057) (lf 8316591358901290) (lf 203057) (lf 203057)))) (node (node (node (lf 10228231) (lf 200053) (lf 10228231) (lf 10228231)) (node (lf 14641550861) (lf 17063668104220) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877872708) (lf 24452831286) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12886153764588590) (lf 12116139466764) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 14179603649670) (lf 17064349200414) (lf 14179603649670) (lf 14179603649670)) (node (lf 25682075279) (lf 17070915889180) (lf 25682075279) (lf 25682075279)) (node (lf 109267) (lf 17481623715912) (lf 109267) (lf 109267)) (node (lf 65400503) (lf 5851894829828110) (lf 65400503) (lf 65400503))) (node (node (lf 7616019) (lf 17479754382394) (lf 7616019) (lf 7616019)) (node (lf 10911423350197270) (lf 11979754331176) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 113355) (lf 16247764342798) (lf 113355) (lf 113355)) (node (lf 210187) (lf 8315216164049956) (lf 210187) (lf 210187))) (node (node (lf 8104935923207842) (lf 6063277284020248) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740695599) (lf 13767000756268) (lf 8740695599) (lf 8740695599)) (node (lf 62245573) (lf 16247776925758) (lf 62245573) (lf 62245573)) (node (lf 215361) (lf 8317006091683900) (lf 215361) (lf 215361)))) (node (node (node (lf 27017941637) (lf 13421544225816) (lf 27017941637) (lf 27017941637)) (node (lf 23264578189) (lf 23105394716) (lf 23264578189) (lf 23264578189)) (node (lf 7614145052117128) (lf 24989696058) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288291503) (lf 8174063136557068) (lf 34288291503) (lf 34288291503))) (node (node (lf 18702447680520) (lf 23102248995) (lf 18702447680520) (lf 18702447680520)) (node (lf 8386960926002318) (lf 8737565265909790) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 45639) (lf 17483234328660) (lf 45639) (lf 45639)) (node (lf 33355371) (lf 12940775290900) (lf 33355371) (lf 33355371))) (node (node (lf 81439) (lf 34134096960) (lf 81439) (lf 81439)) (node (lf 48059033) (lf 13766462832680) (lf 48059033) (lf 48059033)) (node (lf 24422989) (lf 31733923948) (lf 24422989) (lf 24422989)) (node (lf 215325) (lf 8177090014781476) (lf 215325) (lf 215325))) (node (node (lf 10421727417093128) (lf 8737564460603416) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 25684700847) (lf 8740315924047916) (lf 25684700847) (lf 25684700847)) (node (lf 64868007) (lf 12940772145160) (lf 64868007) (lf 64868007)) (lf 215373))))) (node (node (node (node (node (lf 34309) (lf 216399) (lf 34309) (lf 34309)) (node (lf 46486183) (lf 8737701899557912) (lf 46486183) (lf 46486183)) (node (lf 34275686047) (lf 6556823522405422) (lf 34275686047) (lf 34275686047)) (node (lf 16267907625) (lf 6625950216243208) (lf 16267907625) (lf 16267907625))) (node (node (lf 13766479907972) (lf 21917368344) (lf 13766479907972) (lf 13766479907972)) (node (lf 23801973389) (lf 17477865592860) (lf 23801973389) (lf 23801973389)) (node (lf 104011) (lf 8739493169369146) (lf 104011) (lf 104011)) (node (lf 62773937) (lf 6203875723856908) (lf 62773937) (lf 62773937))) (node (node (lf 7400970914441363) (lf 13770112929836) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 12869165) (lf 7048852832017438) (lf 12869165) (lf 12869165)) (node (lf 60951) (lf 29972566024) (lf 60951) (lf 60951)) (node (lf 128755) (lf 8175850916707348) (lf 128755) (lf 128755))) (node (node (lf 21650812559) (lf 17069324955720) (lf 21650812559) (lf 21650812559)) (node (lf 127641) (lf 17065010298920) (lf 127641) (lf 127641)) (node (lf 48719) (lf 15347303339044) (lf 48719) (lf 48719)) (node (lf 215327) (lf 8315216432485414) (lf 215327) (lf 215327)))) (node (node (node (lf 75403) (lf 217441) (lf 75403) (lf 75403)) (node (lf 87595) (lf 14176633782296) (lf 87595) (lf 87595)) (node (lf 38467) (lf 14591905011758) (lf 38467) (lf 38467)) (node (lf 8741766846058664) (lf 8315212405953544) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7608843) (lf 26217568284) (lf 7608843) (lf 7608843)) (node (lf 8468586023) (lf 17479207775260) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853485732934) (lf 14183076237376) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64875251) (lf 6697144131543052) (lf 64875251) (lf 64875251))) (node (node (lf 8138259) (lf 17065826906158) (lf 8138259) (lf 8138259)) (node (lf 10770410849977362) (lf 14589757521950) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 111193) (lf 21511579148) (lf 111193) (lf 111193)) (node (lf 17212680288444) (lf 13491876431914) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 85667) (lf 28496937044) (lf 85667) (lf 85667)) (node (lf 25685227179) (lf 11980294347820) (lf 25685227179) (lf 25685227179)) (node (lf 124645) (lf 15348110221354) (lf 124645) (lf 124645)) (node (lf 197931) (lf 7330466860392490) (lf 197931) (lf 197931)))) (node (node (node (lf 37032581) (lf 200045) (lf 37032581) (lf 37032581)) (node (lf 8245948290253962) (lf 8740313239693336) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 20745735) (lf 24447582262) (lf 20745735) (lf 20745735)) (node (lf 25028547102764) (lf 8317823746088968) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 12328455) (lf 34142485532) (lf 12328455) (lf 12328455)) (node (lf 5442533085787212814) (lf 14183076237340) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 21274189) (lf 17483234322496) (lf 21274189) (lf 21274189)) (node (lf 65399509) (lf 8175849842965516) (lf 65399509) (lf 65399509))) (node (node (lf 21649239689) (lf 26221248570) (lf 21649239689) (lf 21649239689)) (node (lf 96933) (lf 6133923054114856) (lf 96933) (lf 96933)) (node (lf 65385113) (lf 16797519636492) (lf 65385113) (lf 65385113)) (node (lf 199555) (lf 16383194750032) (lf 199555) (lf 199555))) (node (node (lf 7392742919) (lf 20417886232) (lf 7392742919) (lf 7392742919)) (node (lf 21723557156892) (lf 7471891813004332) (lf 21723557156892) (lf 21723557156892)) (node (lf 27576869) (lf 15349990849584) (lf 27576869) (lf 27576869)) (node (lf 210231) (lf 8175717235849264) (lf 210231) (lf 210231)))) (node (node (node (lf 43848327) (lf 214393) (lf 43848327) (lf 43848327)) (node (lf 14645748269) (lf 22565376028) (lf 14645748269) (lf 14645748269)) (node (lf 31327621831) (lf 8951011183467574) (lf 31327621831) (lf 31327621831)) (node (lf 62772943) (lf 14315162738700) (lf 62772943) (lf 62772943))) (node (node (lf 12852749) (lf 13423427475496) (lf 12852749) (lf 12852749)) (node (lf 32123999911) (lf 6555859302240286) (lf 32123999911) (lf 32123999911)) (node (lf 15727897109) (lf 17070915889228) (lf 15727897109) (lf 15727897109)) (node (lf 64868023) (lf 8314938333350926) (lf 64868023) (lf 64868023))) (node (node (lf 41760395) (lf 51157056) (lf 41760395) (lf 41760395)) (node (lf 50163379) (lf 7049403930012712) (lf 50163379) (lf 50163379)) (node (lf 108235) (lf 29973626916) (lf 108235) (lf 108235)) (node (lf 220433) (lf 8315628480913444) (lf 220433) (lf 220433))) (node (node (lf 6587436581) (lf 11565298372632) (lf 6587436581) (lf 6587436581)) (node (lf 17062723103) (lf 8950597524426796) (lf 17062723103) (lf 17062723103)) (node (lf 8601235784829092) (lf 6624300948789256) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 202053) (lf 8319479992864828) (lf 202053) (lf 202053))))) (node (node (node (node (lf 9739) (lf 214357) (lf 9739) (lf 9739)) (node (lf 61166247) (lf 12527371054104) (lf 61166247) (lf 61166247)) (node (lf 34275679903) (lf 12805193364526) (lf 34275679903) (lf 34275679903)) (node (lf 6489412817325690920) (lf 5992768952880136) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 11278859) (lf 14590446446616) (lf 11278859) (lf 11278859)) (node (lf 31855037069) (lf 13767268129820) (lf 31855037069) (lf 31855037069)) (node (lf 14651005509) (lf 17067426224186) (lf 14651005509) (lf 14651005509)) (node (lf 62247633) (lf 8174200575511564) (lf 62247633) (lf 62247633))) (node (node (lf 11416119813) (lf 23128227884) (lf 11416119813) (lf 11416119813)) (node (lf 8737020457) (lf 6556821374921758) (lf 8737020457) (lf 8737020457)) (node (lf 111303) (lf 15347295998984) (lf 111303) (lf 111303)) (node (lf 66975467) (lf 13078754262052) (lf 66975467) (lf 66975467))) (node (node (lf 7824008820896910) (lf 28505319500) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8471737907) (lf 22573783080) (lf 8471737907) (lf 8471737907)) (node (lf 130783) (lf 15349987703844) (lf 130783) (lf 130783)) (node (lf 198949) (lf 8174891259944998) (lf 198949) (lf 198949)))) (node (node (node (lf 99987) (lf 197987) (lf 99987) (lf 99987)) (node (lf 5372023466279846922) (lf 17475181248536) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 100933) (lf 8740316192483374) (lf 100933) (lf 100933)) (node (lf 29152843) (lf 7330599735944200) (lf 29152843) (lf 29152843))) (node (node (lf 20208141) (lf 42762268) (lf 20208141) (lf 20208141)) (node (lf 14914708015) (lf 14181197181980) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853350202382) (lf 17481623703616) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 125557) (lf 8315625259687948) (lf 125557) (lf 125557))) (node (node (lf 40185491) (lf 24470388790) (lf 40185491) (lf 40185491)) (node (lf 49114803) (lf 8739489411272734) (lf 49114803) (lf 49114803)) (node (lf 23374361) (lf 14522663326732) (lf 23374361) (lf 23374361)) (node (lf 6885977045520137278) (lf 16790411339818) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 6050564613) (lf 17483244043348) (lf 6050564613) (lf 6050564613)) (node (lf 8809175004832938) (lf 8737704583912492) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 124647) (lf 14525355555882) (lf 124647) (lf 124647)) (node (lf 208171) (lf 6697972791801898) (lf 208171) (lf 208171)))) (node (node (node (lf 39131781) (lf 201071) (lf 39131781) (lf 39131781)) (node (lf 6588487181) (lf 8953893374980120) (lf 6588487181) (lf 6588487181)) (node (lf 60661447) (lf 17066889347126) (lf 60661447) (lf 60661447)) (node (lf 121579) (lf 11014211902476) (lf 121579) (lf 121579))) (node (node (lf 10615537167) (lf 13425303909406) (lf 10615537167) (lf 10615537167)) (node (lf 23802500775) (lf 28476217372) (lf 23802500775) (lf 23802500775)) (node (lf 13040392777) (lf 14595394672712) (lf 13040392777) (lf 13040392777)) (node (lf 126583) (lf 8388193027661836) (lf 126583) (lf 126583))) (node (node (lf 42283669) (lf 14182433463354) (lf 42283669) (lf 42283669)) (node (lf 125605) (lf 7048716735240232) (lf 125605) (lf 125605)) (node (lf 63059) (lf 15346760698894) (lf 63059) (lf 63059)) (node (lf 205711) (lf 8174203796737060) (lf 205711) (lf 205711))) (node (node (lf 5299825134215644166) (lf 17062862796824) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 49641133) (lf 13766999703596) (lf 49641133) (lf 49641133)) (node (lf 30722597) (lf 15349993995324) (lf 30722597) (lf 30722597)) (node (lf 210235) (lf 8388197859500080) (lf 210235) (lf 210235)))) (node (node (node (lf 43855495) (lf 199555) (lf 43855495) (lf 43855495)) (node (lf 14641547789) (lf 22573764636) (lf 14641547789) (lf 14641547789)) (node (lf 31329718981) (lf 17066889363510) (lf 31329718981) (lf 31329718981)) (node (lf 62770863) (lf 5851894561392652) (lf 62770863) (lf 62770863))) (node (node (lf 21258767) (lf 22591356968) (lf 21258767) (lf 21258767)) (node (lf 25681546895) (lf 6133921711937566) (lf 25681546895) (lf 25681546895)) (node (lf 6128983214411523092) (lf 17488066179148) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13237654830239832) (lf 6697969033705486) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 8194894349) (lf 28505319488) (lf 8194894349) (lf 8194894349)) (node (lf 64843431) (lf 12804388058152) (lf 64843431) (lf 64843431)) (node (lf 104091) (lf 29976772656) (lf 104091) (lf 104091)) (node (lf 211225) (lf 6909078220601380) (lf 211225) (lf 211225))) (node (node (lf 14105727527) (lf 6415395885439000) (lf 14105727527) (lf 14105727527)) (node (lf 8471207455) (lf 17065547175980) (lf 8471207455) (lf 8471207455)) (node (lf 29150791) (lf 8383519566338056) (lf 29150791) (lf 29150791)) (lf 213321)))) (node (node (node (node (lf 71301) (lf 214359) (lf 71301) (lf 71301)) (node (lf 44386953) (lf 7049676660438040) (lf 44386953) (lf 44386953)) (node (lf 17480431525022) (lf 13767268139054) (lf 17480431525022) (lf 17480431525022)) (node (lf 61198025) (lf 7329775102217224) (lf 61198025) (lf 61198025))) (node (node (lf 37558923) (lf 17064347627544) (lf 37558923) (lf 37558923)) (node (lf 8315629705185420) (lf 17478134029340) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 5984586550283113540) (lf 8739905486232634) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32005804240) (lf 6626363069977612) (lf 32005804240) (lf 32005804240))) (node (node (lf 9716662896962052) (lf 17477875334188) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 10700453750265896) (lf 8949358694788126) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 126675) (lf 15349980363784) (lf 126675) (lf 126675)) (node (lf 65919677) (lf 16239850215460) (lf 65919677) (lf 65919677))) (node (node (lf 82590) (lf 33337176140) (lf 82590) (lf 82590)) (node (lf 8202774043) (lf 14591102855208) (lf 8202774043) (lf 8202774043)) (node (lf 54885) (lf 16385209064484) (lf 54885) (lf 54885)) (node (lf 207141) (lf 8175715893671974) (lf 207141) (lf 207141)))) (node (node (node (lf 9703941) (lf 207203) (lf 9703941) (lf 9703941)) (node (lf 31587130027) (lf 8950594840072216) (lf 31587130027) (lf 31587130027)) (node (lf 5840189336398889988) (lf 8953896327770158) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65919723) (lf 8175711867140104) (lf 65919723) (lf 65919723))) (node (node (lf 37033092) (lf 51157020) (lf 37033092) (lf 37033092)) (node (lf 14910510631) (lf 17479744648220) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252632262) (lf 33317492800) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 25579782195284) (lf 6697968765270028) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 41758343) (lf 14594749278262) (lf 41758343) (lf 41758343)) (node (lf 32664022707) (lf 17063668127774) (lf 32664022707) (lf 32664022707)) (node (lf 31765065) (lf 14525079255052) (lf 31765065) (lf 31765065)) (node (lf 17557083503806) (lf 12943194355762) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 5263725831013024772) (lf 33337176160) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8809174868251802) (lf 7471616935095340) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 120483) (lf 15971283161130) (lf 120483) (lf 120483)) (node (lf 216367) (lf 8316453919946794) (lf 216367) (lf 216367)))) (node (node (node (lf 51718789) (lf 209263) (lf 51718789) (lf 51718789)) (node (lf 14641550885) (lf 13765120637980) (lf 14641550885) (lf 14641550885)) (node (lf 10890807817) (lf 8739492632498230) (lf 10890807817) (lf 10890807817)) (node (lf 62245549) (lf 11291505739788) (lf 62245549) (lf 62245549))) (node (node (lf 27829026447) (lf 14594742986782) (lf 27829026447) (lf 27829026447)) (node (lf 25682075303) (lf 27674057756) (lf 25682075303) (lf 25682075303)) (node (lf 54894281) (lf 8740319682144328) (lf 54894281) (lf 54894281)) (node (lf 65400563) (lf 12940773718030) (lf 65400563) (lf 65400563))) (node (node (lf 7610840062175368) (lf 26221264954) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16792832002196) (lf 11842323765288) (lf 16792832002196) (lf 16792832002196)) (node (lf 6237280849675981850) (lf 15349713500174) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 209815) (lf 6696735035905060) (lf 209815) (lf 209815))) (node (node (lf 31052357287) (lf 10878103600152) (lf 31052357287) (lf 31052357287)) (node (lf 8740697647) (lf 23110647852) (lf 8740697647) (lf 8740697647)) (node (lf 61196997) (lf 16385215355964) (lf 61196997) (lf 61196997)) (node (lf 209815) (lf 8386962519522364) (lf 209815) (lf 209815)))) (node (node (node (lf 19149321) (lf 211867) (lf 19149321) (lf 19149321)) (node (lf 23801976461) (lf 12530044393500) (lf 23801976461) (lf 23801976461)) (node (lf 31327621769) (lf 24984453178) (lf 31327621769) (lf 31327621769)) (node (lf 34288293583) (lf 6625950753114124) (lf 34288293583) (lf 34288293583))) (node (node (lf 21258761) (lf 13423696960556) (lf 21258761) (lf 21258761)) (node (lf 8386960926004390) (lf 7048715393062942) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8600134121530516) (lf 17482429022286) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65393369) (lf 8316450161850382) (lf 65393369) (lf 65393369))) (node (node (lf 9998691925767180) (lf 33328787520) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 93865) (lf 12804396446760) (lf 93865) (lf 93865)) (node (lf 25475669) (lf 29982015556) (lf 25475669) (lf 25475669)) (node (lf 220441) (lf 8386821859342372) (lf 220441) (lf 220441))) (node (node (lf 14103628297) (lf 7259820821862424) (lf 14103628297) (lf 14103628297)) (node (lf 17062194735) (lf 8739903607184428) (lf 17062194735) (lf 17062194735)) (node (lf 64869095) (lf 11291504691208) (lf 64869095) (lf 64869095)) (lf 203083)))) (node (node (node (node (lf 71303) (lf 207763) (lf 71303) (lf 71303)) (node (lf 61170345) (lf 8738526533284888) (lf 61170345) (lf 61170345)) (node (lf 17071665) (lf 23379083310) (lf 17071665) (lf 17071665)) (node (lf 61196969) (lf 6626362533106696) (lf 61196969) (lf 61196969))) (node (node (lf 44899979) (lf 26213891100) (lf 44899979) (lf 44899979)) (node (lf 89647) (lf 24447577116) (lf 89647) (lf 89647)) (node (lf 5984586550283110412) (lf 17067426234426) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32004743344) (lf 8315212942824460) (lf 32004743344) (lf 32004743344))) (node (node (lf 14588969297028) (lf 23396646958) (lf 14588969297028) (lf 14588969297028)) (node (lf 23802239144) (lf 8949633572697118) (lf 23802239144) (lf 23802239144)) (node (lf 114327) (lf 15352396292104) (lf 114327) (lf 114327)) (node (lf 33618516188) (lf 12941583743014) (lf 33618516188) (lf 33618516188))) (node (node (lf 20003) (lf 27700019278) (lf 20003) (lf 20003)) (node (lf 8471209515) (lf 8953895522463784) (lf 8471209515) (lf 8471209515)) (node (lf 58987) (lf 15349719791654) (lf 58987) (lf 58987)) (node (lf 202023) (lf 8316590822030374) (lf 202023) (lf 202023)))) (node (node (node (lf 18094597) (lf 202089) (lf 18094597) (lf 18094597)) (node (lf 6556273527833738) (lf 17475181254680) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 15694935983236) (lf 12806275494966) (lf 15694935983236) (lf 15694935983236)) (node (lf 65918635) (lf 8175849306094600) (lf 65918635) (lf 65918635))) (node (node (lf 45161092) (lf 42778652) (lf 45161092) (lf 45161092)) (node (lf 8468057615) (lf 28476211228) (lf 8468057615) (lf 8468057615)) (node (lf 8389164117101710) (lf 17070110579776) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125683) (lf 8316449893414924) (lf 125683) (lf 125683))) (node (node (lf 9857674860046344) (lf 17068650459190) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 91797) (lf 8951420279105566) (lf 91797) (lf 91797)) (node (lf 65385173) (lf 15350786721804) (lf 65385173) (lf 65385173)) (node (lf 33354305) (lf 15968193531964) (lf 33354305) (lf 33354305))) (node (node (lf 45435525) (lf 11565283686424) (lf 45435525) (lf 45435525)) (node (lf 8202770973) (lf 12804924929068) (lf 8202770973) (lf 8202770973)) (node (lf 117349) (lf 16385210637354) (lf 117349) (lf 117349)) (node (lf 197939) (lf 8319477576945706) (lf 197939) (lf 197939)))) (node (node (node (lf 10231303) (lf 205173) (lf 10231303) (lf 10231303)) (node (lf 8200149541) (lf 17475986537500) (lf 8200149541) (lf 8200149541)) (node (lf 5911824443228325896) (lf 17066889353270) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12885122300288046) (lf 12253578421260) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14179607584394) (lf 17068644167710) (lf 14179607584394) (lf 14179607584394)) (node (lf 32128197295) (lf 33317503004) (lf 32128197295) (lf 32128197295)) (node (lf 108227) (lf 8953899817431112) (lf 108227) (lf 108227)) (node (lf 66973427) (lf 6625951021549582) (lf 66973427) (lf 66973427))) (node (node (lf 7616011) (lf 17480968371258) (lf 7616011) (lf 7616011)) (node (lf 10915272581735462) (lf 11979762719784) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 128733) (lf 16385203297294) (lf 128733) (lf 128733)) (node (lf 203021) (lf 8385584908751908) (lf 203021) (lf 203021))) (node (node (lf 8104385361822854) (lf 11565289984024) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8740695583) (lf 7261747651579948) (lf 8740695583) (lf 8740695583)) (node (lf 62245541) (lf 11013942417416) (lf 62245541) (lf 62245541)) (node (lf 217409) (lf 8387374836385852) (lf 217409) (lf 217409)))) (node (node (node (lf 27022135941) (lf 11841667356696) (lf 27022135941) (lf 27022135941)) (node (lf 31855040165) (lf 14179318126620) (lf 31855040165) (lf 31855040165)) (node (lf 8177095005538440) (lf 17067426218042) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288279215) (lf 8314800625960972) (lf 34288279215) (lf 34288279215))) (node (node (lf 18702447679496) (lf 23128211500) (lf 18702447679496) (lf 18702447679496)) (node (lf 8386960790473870) (lf 8948671500015646) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 61017) (lf 8953901428043860) (lf 61017) (lf 61017)) (node (lf 33355323) (lf 16789066016788) (lf 33355323) (lf 33355323))) (node (node (lf 10069194215795726) (lf 34142485568) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 65367721) (lf 22568534056) (lf 65367721) (lf 65367721)) (node (lf 24422941) (lf 32002359406) (lf 24422941) (lf 24422941)) (node (lf 217373) (lf 8319476771639332) (lf 217373) (lf 217373))) (node (node (lf 23800925861) (lf 8948670694709272) (lf 23800925861) (lf 23800925861)) (node (lf 25684700831) (lf 8951422158153772) (lf 25684700831) (lf 25684700831)) (node (lf 60657319) (lf 14315161690120) (lf 60657319) (lf 60657319)) (lf 216397))))) (node (node (node (node (node (lf 5639) (lf 218447) (lf 5639) (lf 5639)) (node (lf 23800925833) (lf 6556820569615384) (lf 23800925833) (lf 23800925833)) (node (lf 25683648159) (lf 12530315455534) (lf 25683648159) (lf 25683648159)) (node (lf 12674634408839240) (lf 7329637663262728) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 13766483841670) (lf 26212335640) (lf 13766483841670) (lf 13766483841670)) (node (lf 31856089765) (lf 12530312829980) (lf 31856089765) (lf 31856089765)) (node (lf 20748875) (lf 14181197191226) (lf 20748875) (lf 20748875)) (node (lf 62771921) (lf 6626088192068620) (lf 62771921) (lf 62771921))) (node (node (lf 76309) (lf 26217584684) (lf 76309) (lf 76309)) (node (lf 8737021481) (lf 11978420542494) (lf 8737021481) (lf 8737021481)) (node (lf 6165082517612825622) (lf 15346490689544) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128747) (lf 11704364717092) (lf 128747) (lf 128747))) (node (node (lf 25677872783) (lf 17481641819208) (lf 25677872783) (lf 25677872783)) (node (lf 65360537) (lf 17477328732200) (lf 65360537) (lf 65360537)) (node (lf 65119) (lf 15348108648484) (lf 65119) (lf 65119)) (node (lf 217375) (lf 6626778876502054) (lf 217375) (lf 217375)))) (node (node (node (lf 83595) (lf 218465) (lf 83595) (lf 83595)) (node (lf 7931189803) (lf 14588952215576) (lf 7931189803) (lf 7931189803)) (node (lf 101059) (lf 23379089454) (lf 101059) (lf 101059)) (node (lf 120427) (lf 6626774849970184) (lf 120427) (lf 120427))) (node (node (lf 7608837) (lf 24470383644) (lf 7608837) (lf 7608837)) (node (lf 6589009423) (lf 24981304348) (lf 6589009423) (lf 6589009423)) (node (lf 6020121941324106766) (lf 14595394670656) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64349875) (lf 6908250365648908) (lf 64349875) (lf 64349875))) (node (node (lf 8138247) (lf 17068648362030) (lf 8138247) (lf 8138247)) (node (lf 10774259678340642) (lf 21231599646) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 25473621) (lf 28361955340) (lf 25473621) (lf 25473621)) (node (lf 32811104444) (lf 15965777612842) (lf 32811104444) (lf 32811104444))) (node (node (lf 87715) (lf 28505325652) (lf 87715) (lf 87715)) (node (lf 25416263339) (lf 7259960945171500) (lf 25416263339) (lf 25416263339)) (node (lf 117443) (lf 14523744937002) (lf 117443) (lf 117443)) (node (lf 199979) (lf 8174891796815914) (lf 199979) (lf 199979)))) (node (node (node (lf 39129733) (lf 203117) (lf 39129733) (lf 39129733)) (node (lf 88621) (lf 8951419473799192) (lf 88621) (lf 88621)) (node (lf 54366919) (lf 14180660314166) (lf 54366919) (lf 54366919)) (node (lf 12814616116631596) (lf 8388192490790920) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 12336655) (lf 11841668929566) (lf 12336655) (lf 12336655)) (node (lf 5444222897855681574) (lf 26868748316) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 13040393801) (lf 33317503040) (lf 13040393801) (lf 13040393801)) (node (lf 64342741) (lf 8316587332369420) (lf 64342741) (lf 64342741))) (node (node (lf 42283671) (lf 13768902611002) (lf 42283671) (lf 42283671)) (node (lf 96917) (lf 6415398032922664) (lf 96917) (lf 96917)) (node (lf 17071611154584) (lf 15344344770574) (lf 17071611154584) (lf 17071611154584)) (node (lf 201607) (lf 6203878945082404) (lf 201607) (lf 201607))) (node (node (lf 7394315783) (lf 13764315330584) (lf 7394315783) (lf 7394315783)) (node (lf 21723960596508) (lf 12804933317676) (lf 21723960596508) (lf 21723960596508)) (node (lf 28625477) (lf 15972895346736) (lf 28625477) (lf 28625477)) (node (lf 213303) (lf 8316454725253168) (lf 213303) (lf 213303)))) (node (node (node (lf 52236935) (lf 215971) (lf 52236935) (lf 52236935)) (node (lf 14642600461) (lf 13766462820380) (lf 14642600461) (lf 14642600461)) (node (lf 28104298121) (lf 14592981903414) (lf 28104298121) (lf 28104298121)) (node (lf 62772911) (lf 15964430192652) (lf 62772911) (lf 62772911))) (node (node (lf 21241357) (lf 22565376035) (lf 21241357) (lf 21241357)) (node (lf 25681548943) (lf 11566095290398) (lf 25681548943) (lf 25681548943)) (node (lf 15725791765) (lf 17483234322508) (lf 15725791765) (lf 15725791765)) (node (lf 8953906156129462) (lf 8385307078052878) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 49102491) (lf 27669332003) (lf 49102491) (lf 49102491)) (node (lf 48064167) (lf 12529513294888) (lf 48064167) (lf 48064167)) (node (lf 128723) (lf 29974151206) (lf 128723) (lf 128723)) (node (lf 198933) (lf 8597103459721252) (lf 198933) (lf 198933))) (node (node (lf 5513169417) (lf 8737289582694424) (lf 5513169417) (lf 5513169417)) (node (lf 8471211567) (lf 14179318143020) (lf 8471211567) (lf 8471211567)) (node (lf 118375) (lf 6694669693491208) (lf 118375) (lf 118375)) (node (lf 204101) (lf 8389848737566780) (lf 204101) (lf 204101))))) (node (node (node (node (lf 34323) (lf 217429) (lf 34323) (lf 34323)) (node (lf 31317118601) (lf 8738251655375896) (lf 31317118601) (lf 31317118601)) (node (lf 13150432353438) (lf 12805201753134) (lf 13150432353438) (lf 13150432353438)) (node (lf 12674634408824872) (lf 6203875186985992) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 11279883) (lf 14594741413912) (lf 11279883) (lf 11279883)) (node (lf 31859235469) (lf 23373831196) (lf 31859235469) (lf 31859235469)) (node (lf 10891856397) (lf 17479744657466) (lf 10891856397) (lf 10891856397)) (node (lf 62247601) (lf 8385306809617420) (lf 62247601) (lf 62247601))) (node (node (lf 9712814068605956) (lf 26217594924) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 12868137) (lf 12528167971870) (lf 12868137) (lf 12868137)) (node (lf 126681) (lf 15348101308424) (lf 126681) (lf 126681)) (node (lf 66975419) (lf 13491071125540) (lf 66975419) (lf 66975419))) (node (node (lf 7824008820894862) (lf 25204771) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8471737899) (lf 17065010305064) (lf 8471737899) (lf 8471737899)) (node (lf 114335) (lf 15972892200996) (lf 114335) (lf 114335)) (node (lf 199973) (lf 6697972254930982) (lf 199973) (lf 199973)))) (node (node (node (lf 6836920372497540) (lf 200035) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5372024290913567754) (lf 7472851201331224) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 11428729413) (lf 8951422426589230) (lf 11428729413) (lf 11428729413)) (node (lf 29152811) (lf 6697968228399112) (lf 29152811) (lf 29152811))) (node (node (lf 10346576397) (lf 51150876) (lf 10346576397) (lf 10346576397)) (node (lf 14911036943) (lf 14593515615260) (lf 14911036943) (lf 14911036943)) (node (lf 32132931271) (lf 27669338176) (lf 32132931271) (lf 32132931271)) (node (lf 25579782202468) (lf 8385994004389900) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 41759383) (lf 26220199990) (lf 41759383) (lf 41759383)) (node (lf 63794867) (lf 8950595645378590) (lf 63794867) (lf 63794867)) (node (lf 25473609) (lf 15347297047564) (lf 25473609) (lf 25473609)) (node (lf 34290392767) (lf 12942925920304) (lf 34290392767) (lf 34290392767))) (node (node (lf 13567808037) (lf 17483234322499) (lf 13567808037) (lf 13567808037)) (node (lf 8809175004832922) (lf 8948810818018348) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 118467) (lf 15349989276714) (lf 118467) (lf 118467)) (node (lf 216365) (lf 6909079025907754) (lf 216365) (lf 216365)))) (node (node (node (lf 43326085) (lf 203119) (lf 43326085) (lf 43326085)) (node (lf 14642600491) (lf 11566088993820) (lf 14642600491) (lf 14642600491)) (node (lf 102985) (lf 17479207780406) (lf 102985) (lf 102985)) (node (lf 62248621) (lf 6624438924614668) (lf 62248621) (lf 62248621))) (node (node (lf 23529856651) (lf 26213908510) (lf 23529856651) (lf 23529856651)) (node (lf 25682075307) (lf 25204764) (lf 25682075307) (lf 25682075307)) (node (lf 21273161) (lf 26868750408) (lf 21273161) (lf 21273161)) (node (lf 33354359) (lf 8599299261767692) (lf 33354359) (lf 33354359))) (node (node (lf 42283657) (lf 14593536337978) (lf 42283657) (lf 42283657)) (node (lf 125589) (lf 11842318522408) (lf 125589) (lf 125589)) (node (lf 63051) (lf 14522663851022) (lf 63051) (lf 63051)) (node (lf 206083) (lf 6204153822991396) (lf 206083) (lf 206083))) (node (node (lf 5299825683971458054) (lf 17475181230104) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 96941) (lf 23105404972) (lf 96941) (lf 96941)) (node (lf 26511909) (lf 15972898492476) (lf 26511909) (lf 26511909)) (node (lf 219451) (lf 7331431348993084) (lf 219451) (lf 219451)))) (node (node (node (lf 52252295) (lf 201607) (lf 52252295) (lf 52252295)) (node (lf 14645746189) (lf 17065010286620) (lf 14645746189) (lf 14645746189)) (node (lf 31325522569) (lf 17479207796790) (lf 31325522569) (lf 31325522569)) (node (lf 66969295) (lf 5992632050796556) (lf 66969295) (lf 66969295))) (node (node (lf 12851721) (lf 26216546344) (lf 12851721) (lf 12851721)) (node (lf 32128196263) (lf 6415396690745374) (lf 32128196263) (lf 32128196263)) (node (lf 32939281045) (lf 8740320487450702) (lf 32939281045) (lf 32939281045)) (node (lf 65400553) (lf 6909075267811342) (lf 65400553) (lf 65400553))) (node (node (lf 9996488740972556) (lf 42778688) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25683644055) (lf 7049678807921704) (lf 25683644055) (lf 25683644055)) (node (lf 128667) (lf 29977296946) (lf 128667) (lf 128667)) (node (lf 213273) (lf 7331290688813092) (lf 213273) (lf 213273))) (node (node (lf 14103629321) (lf 6556133374842904) (lf 14103629321) (lf 14103629321)) (node (lf 17062196783) (lf 17477865609260) (lf 17062196783) (lf 17062196783)) (node (lf 29150759) (lf 6624438387743752) (lf 29150759) (lf 29150759)) (lf 214345)))) (node (node (node (node (lf 75397) (lf 210267) (lf 75397) (lf 75397)) (node (lf 61166245) (lf 12802243720216) (lf 61166245) (lf 61166245)) (node (lf 17480430476446) (lf 23373840430) (lf 17480430476446) (lf 17480430476446)) (node (lf 61197993) (lf 8174200038640648) (lf 61197993) (lf 61197993))) (node (node (lf 40704651) (lf 17068642594840) (lf 40704651) (lf 40704651)) (node (lf 8316454742348940) (lf 12806265531420) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 5984022775292528652) (lf 14593518774330) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32005804208) (lf 6696731814679564) (lf 32005804208) (lf 32005804208))) (node (node (lf 40184467) (lf 17480964701228) (lf 40184467) (lf 40184467)) (node (lf 46489261) (lf 12803045880862) (lf 46489261) (lf 46489261)) (node (lf 108183) (lf 14311926571016) (lf 108183) (lf 108183)) (node (lf 64346845) (lf 16377289169956) (lf 64346845) (lf 64346845))) (node (node (lf 42286232) (lf 34134096972) (lf 42286232) (lf 42286232)) (node (lf 16524801587) (lf 8951421621282856) (lf 16524801587) (lf 16524801587)) (node (lf 58981) (lf 14522670142502) (lf 58981) (lf 58981)) (node (lf 208165) (lf 8316453383075878) (lf 208165) (lf 208165)))) (node (node (node (lf 18092549) (lf 209251) (lf 18092549) (lf 18092549)) (node (lf 31590275755) (lf 14588952221720) (lf 31590275755) (lf 31590275755)) (node (lf 5840189336935760900) (lf 12806267106358) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62248651) (lf 8316449356544008) (lf 62248651) (lf 62248651))) (node (node (lf 23122482308) (lf 27700010012) (lf 23122482308) (lf 23122482308)) (node (lf 8468059663) (lf 26862452764) (lf 8468059663) (lf 8468059663)) (node (lf 7825252091006094) (lf 34124372032) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65399539) (lf 6909074999375884) (lf 65399539) (lf 65399539))) (node (node (lf 48053911) (lf 24470405174) (lf 48053911) (lf 48053911)) (node (lf 8527424342803602) (lf 8739901728136222) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 23368217) (lf 15349712975884) (lf 23368217) (lf 23368217)) (node (lf 17556546632894) (lf 13081975487548) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 10280713976038404) (lf 34134096992) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 96829) (lf 12530055408684) (lf 96829) (lf 96829)) (node (lf 124611) (lf 16246161070122) (lf 124611) (lf 124611)) (node (lf 219439) (lf 8386822664648746) (lf 219439) (lf 219439)))) (node (node (node (lf 51726981) (lf 218023) (lf 51726981) (lf 51726981)) (node (lf 8199099917) (lf 14589757504540) (lf 8199099917) (lf 8199099917)) (node (lf 14112033289) (lf 8950598866604086) (lf 14112033289) (lf 14112033289)) (node (lf 122479) (lf 11428944694284) (lf 122479) (lf 122479))) (node (node (lf 11978432910470) (lf 21918957598) (lf 11978432910470) (lf 11978432910470)) (node (lf 23802498703) (lf 17070110579740) (lf 23802498703) (lf 23802498703)) (node (lf 54893768) (lf 8951425916250184) (lf 54893768) (lf 54893768)) (node (lf 66974455) (lf 14315163262990) (lf 66974455) (lf 66974455))) (node (node (lf 79387) (lf 17067437518906) (lf 79387) (lf 79387)) (node (lf 93751) (lf 8737566608087080) (lf 93751) (lf 93751)) (node (lf 114397) (lf 15349981936654) (lf 114397) (lf 114397)) (node (lf 220075) (lf 7330053738222628) (lf 220075) (lf 220075))) (node (node (lf 31052353159) (lf 8736602387921944) (lf 31052353159) (lf 31052353159)) (node (lf 8740697631) (lf 17065547169836) (lf 8740697631) (lf 8740697631)) (node (lf 61196965) (lf 15352410447934) (lf 61196965) (lf 61196965)) (node (lf 211265) (lf 7331843665856572) (lf 211265) (lf 211265)))) (node (node (node (lf 19157513) (lf 217471) (lf 19157513) (lf 19157513)) (node (lf 31856089771) (lf 23102248988) (lf 31856089771) (lf 31856089771)) (node (lf 31329718921) (lf 14181197185082) (lf 31329718921) (lf 31329718921)) (node (lf 34288293551) (lf 6696319497816076) (lf 34288293551) (lf 34288293551))) (node (node (lf 18702438766600) (lf 12804950881324) (lf 18702438766600) (lf 18702438766600)) (node (lf 8385998717799566) (lf 7470927861274654) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8599858840176788) (lf 8953900622737486) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17144231350488) (lf 8386818906552334) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 5119330265992800268) (lf 33317488192) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 93849) (lf 8738528680768552) (lf 93849) (lf 93849)) (node (lf 25475661) (lf 29985161296) (lf 25475661) (lf 25475661)) (node (lf 211229) (lf 8597928093448228) (lf 211229) (lf 211229))) (node (node (lf 14105727497) (lf 7470927055968280) (lf 14105727497) (lf 14105727497)) (node (lf 17062194719) (lf 8951009841290284) (lf 17062194719) (lf 17062194719)) (node (lf 61197991) (lf 11703821554696) (lf 61197991) (lf 61197991)) (lf 211277)))) (node (node (node (node (lf 75399) (lf 211297) (lf 75399) (lf 75399)) (node (lf 31319216777) (lf 8949632767390744) (lf 31319216777) (lf 31319216777)) (node (lf 17070641) (lf 17065815605294) (lf 17070641) (lf 17070641)) (node (lf 65393353) (lf 6696731277808648) (lf 65393353) (lf 65393353))) (node (node (lf 44906123) (lf 22591328284) (lf 44906123) (lf 44906123)) (node (lf 6589011495) (lf 14180660309020) (lf 6589011495) (lf 6589011495)) (node (lf 106063) (lf 17479744667706) (lf 106063) (lf 106063)) (node (lf 31736307888) (lf 8385581687526412) (lf 31736307888) (lf 31736307888))) (node (node (lf 77335) (lf 26218102830) (lf 77335) (lf 77335)) (node (lf 91699) (lf 13765120655390) (lf 91699) (lf 91699)) (node (lf 126663) (lf 15972884860936) (lf 126663) (lf 126663)) (node (lf 33618516156) (lf 12117486886954) (lf 33618516156) (lf 33618516156))) (node (node (lf 22051) (lf 17070121873486) (lf 22051) (lf 22051)) (node (lf 5658706694147429402) (lf 6556273498151980) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 6381115388755739682) (lf 15349988228134) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 204071) (lf 8177090283216934) (lf 204071) (lf 204071)))) (node (node (node (lf 9710085) (lf 204137) (lf 9710085) (lf 9710085)) (node (lf 8245948290520738) (lf 14176638508056) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8036632260609156) (lf 8738530559816758) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61707947) (lf 8316586795498504) (lf 61707947) (lf 61707947))) (node (node (lf 73231) (lf 51167260) (lf 73231) (lf 73231)) (node (lf 14914706983) (lf 25198620) (lf 14914706983) (lf 14914706983)) (node (lf 107089) (lf 17482429013056) (lf 107089) (lf 107089)) (node (lf 65399525) (lf 8386818638116876) (lf 65399525) (lf 65399525))) (node (node (lf 19253271211028) (lf 17479217511478) (lf 19253271211028) (lf 19253271211028)) (node (lf 125619) (lf 17063668138014) (lf 125619) (lf 125619)) (node (lf 56994457) (lf 15972885909516) (lf 56994457) (lf 56994457)) (node (lf 33342017) (lf 16243071440956) (lf 33342017) (lf 33342017))) (node (node (lf 8033879178167428) (lf 11840162641944) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740166173) (lf 7049679344792620) (lf 8740166173) (lf 8740166173)) (node (lf 28627557) (lf 16795916888106) (lf 28627557) (lf 28627557)) (node (lf 199987) (lf 6697973597108272) (lf 199987) (lf 199987)))) (node (node (node (lf 10235399) (lf 207221) (lf 10235399) (lf 10235399)) (node (lf 6588484109) (lf 11842310131740) (lf 6588484109) (lf 6588484109)) (node (lf 5912387943877872648) (lf 17479207786550) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12886153764576302) (lf 12940773193740) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 14179607584390) (lf 17476666063902) (lf 14179607584390) (lf 14179607584390)) (node (lf 32124526223) (lf 34124382236) (lf 32124526223) (lf 32124526223)) (node (lf 124627) (lf 14596199980108) (lf 124627) (lf 124627)) (node (lf 64874167) (lf 6203875992292366) (lf 64874167) (lf 64874167))) (node (node (lf 15481371) (lf 26886312000) (lf 15481371) (lf 15481371)) (node (lf 10915272581735446) (lf 8737704047041576) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 113307) (lf 16797520160782) (lf 113307) (lf 113307)) (node (lf 211217) (lf 6626778608066596) (lf 211217) (lf 211217))) (node (node (lf 8104935117636742) (lf 7048439709847576) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062723127) (lf 7472853885685804) (lf 17062723127) (lf 17062723127)) (node (lf 64342725) (lf 5779876012365832) (lf 64342725) (lf 64342725)) (node (lf 219457) (lf 8177093236006972) (lf 219457) (lf 219457)))) (node (node (node (lf 27022144137) (lf 13423423281176) (lf 27022144137) (lf 27022144137)) (node (lf 31859235499) (lf 14591636559900) (lf 31859235499) (lf 31859235499)) (node (lf 8177644761352328) (lf 17479744651322) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8953285932850350) (lf 8385169370662924) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 75283) (lf 23103045676) (lf 75283) (lf 75283)) (node (lf 90673) (lf 6415534129699870) (lf 90673) (lf 90673)) (node (lf 45591) (lf 17488066179168) (lf 45591) (lf 45591)) (node (lf 32302651) (lf 6203876797598740) (lf 32302651) (lf 32302651))) (node (node (lf 10069198377858070) (lf 26894702664) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 65367705) (lf 14178781265960) (lf 65367705) (lf 65367705)) (node (lf 24418845) (lf 32807665780) (lf 24418845) (lf 24418845)) (node (lf 218397) (lf 6204154091426854) (lf 218397) (lf 218397))) (node (node (lf 44388005) (lf 11977606847512) (lf 44388005) (lf 44388005)) (node (lf 34275686071) (lf 17065547186220) (lf 34275686071) (lf 34275686071)) (node (lf 8671741968485542) (lf 5851894024521736) (lf 8671741968485542) (lf 8671741968485542)) (lf 218445))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x710833e0f19c5a8288f4e3d48e8e3a58f363e083960e6a0421ac80126f89c7602c8b3a317865672387161c985e671985165cf40b3716a0ca8288f523a58f82005807a70480b213c973d02cdc2a2de83c60059c420cf807a704842e7218bd68288f4e3a38f360e586b271da0426f8839a02c909a1a085e67238cba24f878a06c60a370a8b7a10b9c862f5801601e9c12710a0b20f1a0a20cf84561148b3a003801a0e6850619547830cf8f323d2839a00384591a0c682045801601e9c12710833e82c87823cd8e8e3d38452828c7268284783045a0be1e0801601e9c1270a9c420cfa0b22de83c60e5a0421ab86b26f89c7606785e67238c5e1168f4e3d48e8e3a5909a3e08cb6394882613cc71613c60bf70aa0be2de60cb0dd8b791e0cb7a0dd8781831ce121d945172de842e01e851634f60c33179c8d1e0dc2a2de878282fcbd610b9c851e0c1160059c420cfa0b201e9c1282f87161148f4e3a38f3670a8b7a0f1a0426f8812a1a59be68289bd20059c420cf807a1e09c5182fc01601e9c125cf4e873a180215cfc016710807a714868a19d9c665cf9c5982dc5c603484822d583c16fec55a18a4d330b4875d005cd3231d801534ccb7a10b807a0058c7234c40171a29c660058676716871a71d8b7a0dd871601e9c520d1847e12185ce419c1323a6dbe20729bd1005c0161a04e8b7198c9720c87851e2c30e6fe401700584f32de83fe70a833a1a686967249be6351820219540172de83c60ff9c2a10b9c862f58f7e3a38f3682e8f7a3a2908641ca0b201e9c520d1801615385526f89c8e04e8c7612084fa13d9c8a6f48b7e305889e32589263b59c81005e0b62de83fe70a8f7e3a38f360ce83c610b9c862f5839a02e9be204e801682e8f863a690663de8e8a4218fa282c83462e08d462cf8c4e12084f213e84f67199c8a6f4878a0558c9582ec33a14e83960e686b202e9c761739be182dc69a72460b3123868a719807a714849671084c66f4813238dc09e05d412f38d8e2a04b60af27189ce8259c8121bc8462e589ce21b60ab29d89e9828c68a7194b7b1a29c661a69c922de80620279bd202b9c82029a0a26f960a74368f79828c9ce2e582da828a09e0808681828cd461a04eb33ac8ee92dec68a1a68b7a38f609f359822681ecea242f4b7b1a59be61a29c661a69c920d18bba0df84fa19d9c4281e9c5a0cf872635182021958b7a3e090c23d4609b3148bd23228b3e42190da4164e4f1779c7538fce3e2ae8e4d825c84e22060933f3a08f42990b9822cc8a18aa082422608703483b9820d0de3dc607f0ec83b600e8b56122607b710807a7149c12150a07a0349be11e0c83e1e0607b710807a714834614e9c1215183ba2fc9c8d3aaceaa42460774368f3181ccf323a29086322606f0e680ba6f860573a58f39814e0567104c6f315845531acc6a31b8ae12dec48e01e8b7a714604720f86292dec3fa1159bd2315851a72243fb046849a114407b01e8b790dec3fa0d1859a811837e2d08b460de6047009802a0ee8b561204fcb080864915ec562710853a15f857a81447830b6811a12b87821148eba3e84ed721380ae2f188793a8cea23b54ebb4368f49141cf364378f7d0dec3ba058c03a120407b01e9c822f1850e7228506719850a6f484e6710837a315848e1a59be6058868319d9c59058c0720b6884e046833e1c982021178f4a3a28ece08989c6220407b1429bd21399c42046850e7228c560cf8506719848e2e3892601e9c5a1c9a046117407b01e88461a086866f99c920b689ce058886e3ae90c23f24b7b108834681a9c822de802a018809e0299bd26f986761a6868a7169c9271983420808d4627382da0898ece3a28f7a19587161c9871a7109c7616784792dec42281a9c820d1837e1a586761a6868a2d18b7a6f99c5a7249c6608089ce0d08d4635990b23a28f7a19587161c9871a7109c76167847d81ac34602b8bc60df6067423a0634308f21817cb9201f8371816cc7e0508485815c74e71960536f89c8e813c13a812cc7612060473238f4a4369085810c33e02e85660e641bf43a8f0106ec1ba00e81bd80fc0b62f5839980eccd62dd573f12587265cf4fe342b8fe1704dc2a714853e7105a730f683ca70448db2c5a019231c8da2318a45389da7269d8a45388ce263888b75241cbd60e748fb2418a1a23e603721389de2ef8881306cb823758c1980cd042308d0e24054c1f3088b26307602f2be89d60b8a02b40690ce3bd60272bc82e22c8a0233bc90e2410500f243892d3abceae403601f38484661e68761806c88e25d60173878e69804cb1a3718e1e39c85d61d8600f7139c221529c5d802cc7612260073c090ea3b6475b37188291d5c75a2b78755800cc563225fff2f48c5e32e5ffb17883c17fddff655887725405ff71dd877e5e35ff32c482b27f94c9f3278caa2dd5fef0b383157fac0fe23f5fe71ee9fe309482fd7f7caee268892d04bc12e04d8ae17f6c33e15c871e1155fd70cd8369) (ReplayFast.packedGroup 6 0x158871e11584522cc800e0e8402f012802e05a403f1e28016703833619f9c922e6867a6f9807e0dc8f22430908e3c690da3d2867271980be6f481fe00f9c2a0e783d214548832fa8b7500fc0be0d486ce19b803e0ec85b216a859a7239c763259c410e7dbd207f867a6f986721e28016703833619f9c922e6807e0dc8f22430908e3c690da3cc80be2208b4a0e78bd6145c516721439f0d4801670383362d6848a012813a19b9be21ab80ba0e74b5b0059c0e0cd853a168a06d2d2dbd23d280167038336710811a2d2845a3158c5e7228d0a7234b4b710801614e856a723863a3428531220dbd207f867a6f9867271982da1e28016703833619f9c922e6807e0dc8f264298ed23c890c24238f1a4368f4a3cc80be31388822d29c42116853a15a9c8e319853218e4b4b31380167038b9a31c8c8a72248832d98b460059c0e01f83520cd800e006811a0899c4227189ce31d9c8272388822f7802e0e786ae19b41ff19e9be619c9c660b6878a0059c0e0cd867e7248b9a01f83723c990a63b480be0d483c610e840a1ba9c8670a866e00b805a07f82262739c822718bd60059c0e0cd8b9a01f83723c790de41d88762278c19272c4ea121478b02f867a6f9867e724878a0059c0e0cd8b9a01f83723c890c242385163759c851e2cd420059c0e0cd8b9a01f83723c990a642e8d5d145c0167038b9a3448d1e82840bf0d48016703833668c9a3a71480be0f183ca0f99c2a72186ce2fb83be00e803e03780da145866e19e867e2d28b623549be67248e96291807e2e6837237a8f2a312903a22788c63f49c82155c8462738869145dc520059c0e02f83ca70a83c61b383520f99c862fb83be0349be201183b614e83361c5866619e867219f9be67199c9201f8b9a14584ba710837211d8f1a3c88b7643690c22e88f4a3e98e8a72245170cd84920478452045cf524308f220dc40bf71480be04587161e2853a2729c421458e4e0059c0e2fc8bee7239c862e28555272dc5202f81161e2853a0059c0e170874e2d69c751e2c7161b383520059c0e14583b20f0841a2fc9c867238b8a1559c421d387527199c7612e855a27245570059c0e0cd84921518c5e1158f524308f220d945171c58016703802600e80d26f8867271985163c68f2243690c23d28fa61559c42150811e2de45570059c0e12e875271d85563a29c8a0729bd21408165045c0be1b39c520d4801670383361e281163188e8e3a58f8e3539c922e686720d99c663c790de3dca0453e3c1160d486ce3a3848a7108e961e2866e19c803e71983c21458bce2fc8f1a72390da31790962728cb671d8e522084e8f0d48b562d883c200f866d318dc5202f81161b3878a0d48c623a3803e034866e6f886722d89c663a585163c690da3d28f8e71085c22729c75318dc5202f81161b3878a0d4801670383362d58bee3a59c8631886722e29c420d99c662728f1a71d90da1768f4a6f88f8f047878d3a3dc5202f86ce1e28c627108e4f1cd801670384921b383521458f1a4368f4a1e3811e6f89ffa1769c8e71d8c973179fd9318dc5202f86ce1e2801670385c271d86722d6dc6612e89cb14588323a341171b3878a0d4803a012811619b86722d69c660f085163c690da3d2878e71085c6419478f0059c0e12e83361168b7a317871e3939c8d1e2c35214e878a00e804a0f08b5a19b478b14e83521e283c200f80d219b9be22d885421e3478b14e8b562fc848a723854671040bf714835270a80be14e854e70485521529be27239c7604e8c761d4848902fdc5202f90da3c685161cdc67271945170059c0e12e851619f9c911cccbb20059c0e018808601f9c826f9884e2778881145c3362e6836502fdc2a714863e0d4801670383363cc8f4a19e867219f9be67199c9201f84ba0d88f22430908e325878a710907a1cd871e1cc85160059c0e0cd807e0d88f2642990ba2e69a3668ba0ae1168b322ce8c620e5839a3578d6602f8da227286be2aa8f8e438903182bc0167038b9a0cd800e046839a6f48b362f58d6672189ce2e89c82028a0ad145c0167038b9a71484ba145478b0059c0e0cd9c5271984ba01f83623c890c24238b9a1e28c7631ca0a11e2c01670383367149c6612e807e0d88f224308fa682c9bd20729be204e8486122878a14d60b30059c0e0cd9c5212e807e0d88f2642990ba3c890c24238b9a04c8486122850282885d66f880ba0e68b3635989ce05a80a272060a37229c8e5cfcc523224c970059c0e0cd9c5212e9be601f83623c890c23e99c2a1c5907a3259c4141ecf4a3cc84561148b320038399325c7161d48c9671d4e8b1c58016703833631b9c421d4874e3a29c753a5c016703848e12484867104e8f3c790de3dc862932ecf224308fa61e14b7b0cd8492114478f1229c411e2c5ce121850271d848e13f9bd271982da20c878d1a0cd1e72145178009c8913cc0de0ef40172de83fe00540b3430907901ec2d60b4805d005c67670a8b7a10b9c862f5801601e9c12)) (q (ReplayFast.packedGroup 6 0x703800a71d853a0cd85a216685a66f89c2a72386b202e8bde19385060e8412f0059c0e07f812e2e48b8a0d6c68272241ff0029c7614e802e716801670383362cc817a70a86b20d79c8e16985be0d69c426f89c8a1ce80ba0e88f364378f4e11481fd0d7c02e716800a71d8c52722835e1c681fd0d7c53a0059c0e0cd817a70a8b3200b9c5a0029c761ac8c5e71085a26f880ba0e88f364378f7e2ce864d05ec59a16ca0c2710412f0029c7614e802e7168016703833604b817a1ac9c2a16685b216b9c427239be21ce8bd20479c861188f5234790c27228f2212a851d05ec17a72385b270a8bd63449c8505ecb360029c7614e802e716801670383362f79c2a16685ae7109be21ce811e1188f524308f82193412f04b9c8a0d6817a723435b0029c7614e802e7168016703833616985b216f9c4270a9be20d786b202e8f5281583a105ec12e722800a71d853a00b9c5a0059c0e0cd835a4378f4e0d79c42168859a6f89c2a02e86b205e83a10d7c3361ce84aa31b435b0029c7614e909a00f412f1cc8d1e721812e07fce32719417b3ce8e56430909e32d412f0029c7600b9c5a0059c0e0cd812e1289c42168859a6f89c2a02e86b20f489061e2836d04bc02e7168016703800a71d871a14e83360dc8f1a4368f323d284562d99c4270a85a21ac81fe6f840bf0e8800e118400b14e801670383361e0812e710800a123849212a84a2129835e7149c8a7199bd216a85b616e9c2a6f89c8e0478c5e2f7817a1188f5243090621a4802e7168016703833672480be3518b3d05ec016703812e710800a12a9c8a1249c521e085aa70a85ba7238bde31785b66f8811e02e84a66f484a2719835e0d6848e14e802e716833638c9c9235180be2cf906e3ea8f423a983a2190802102fda3268e884672080a202f412f1e08016703859e1709c520f29c29002c7820059c0e0cd800a4308f5205e9c520f29c2a17785da2d8400b00b9c5a0059c0e0cd8f224188d5204b85aa16e9c2a7238c5e2f7800a724851e3939c89002c336351800a0dc451f0059c0e0cd851d04bcd523e08f221e08016703833671483ca70a85de1769c8e6f88b5a3d68faa424812e828451f1a7a05e6f9412f00b9c5a0059c0e0cd9a3268e8e8a7248d460dc800601f80761959be66f48726719851e04b4e8b0059c0e0cd8e4f1cc8371354cf8200b9c5a0059c0e0cd8b2e2e69c923549be608086561c986927194d530059c0e2e6869e72447830059c0e0cd878270a85aa17085de1769c527109c8e6f884922d68f524308f2235047830059c0e3549c423939c8a12a8781393ce8a3939c653a2cd52710801670384a21e04e4f39387833549c420059c0e35089ca3c69be243685e61e09c8d393cd52710802e716801670383361249c5216d85ba6f89c8e3178bde8108f323cd90da4378f1a4178e327248b9a351836e002c00a2cf4d5300b9c5a0059c0e0d3859e1749c527238bde82e8f324368f1a35084be12e84c26f49c66722874a3254d430059c0e0cd83620d98062021807e2e69c826f9a0367244c9731c81321408485324e0823c74c6304f8ae1315c59e31c847d05ec5ba8308016703833614e85b6116811e6f8417305c802a05e4b6714e859a1149c41058cbf231d81620f0478331787812d8dc8e6f88b5b317857604784592d2c5ae2fb841282149cb02e85660cd8b5a0e68b262cc83662728b492d6c3363cc8f3643690de3c68f4e0d98b2a2d2c11e15984591e0c56a2f78781045c13a04547532c08e41114c01670384a20cd8c961149c8e04785be6f8474f3148c91012cb320e8402f012865a00b412f02680bf04b8175012c02e0059c0e0129c8a02f84d612aa05102fc016703874e01f80bd1d3c016703867e7248b9a00b87160cd83723c890c23e98b4a710874e1d49c6671d88361e14b4b3c890c2423804a7228016703867e7248b9a80049cb3ae8f191cdc02606b411b40e8fd1045c5a212040bf19e9be5012c02e1c580be01284ee71085126f4811a0059c0e01d848e045404b00b80be0d480167039a3a012874e1d48c727199c761cd848204c813a6f49be21348d0a723a0161618e565d7473700b874e719875202f859a169873670a478b81d8f191cddc8e71d80167039a3a3478632721a0160f48836117ce565c3404b0059c0e710804a1288735012c45e0188026710802e1c580be0d4801670383363478d0a7219c8e1e28c5e3c690da3d2845614e856a012445f19c845d1e2c016703866f2e2857b0cd8371117c0be00b9c421c5817a6f4811a0059c0e01d9c6612881170cd8d0a723857a3178116117457b0059c0e2e28681145c892240439f0f49c29012dc2a10283b100fce5632d402f02f83520059c0e19c9c6600b84d212884d66f49c42722813231c89c900bc016703867e7248b9a19e9be601f867271980be0d483360dc8f1a4368f323d2878a00f802e19b86ae1b286ce71d9c2a0129c4213a8132272847a15e8c761689c8e6f88bde07fc0ba0e8404b) (ReplayFast.packedGroup 6 0x419d0ea3e24cef33b9061409d0ea4098a0d418cdba3708b75417cfc63f0500b42b9009406c0ea0a047533658751388c21609f47872c7880a7fb423708d89e919ace221fd875e1d8866a1e14fd33268e0e38e4fcb29789a62c8436b26d83693e9cb0227a4f173f18f153e8cade3904f8f3c286be3e1d0ce3e44f834118f7f4338ee13decdb23d5cdaa2dd44535a584525ac8e7e5aa4f4f3378969114c4525a54b2b2c182c22c8903e43a82421f68b293d2cb222cbcb2e3c04f3b3868e162dd4e9726f8e163554e8f15d9f912f9cb1a387880a39c4b6b26d89e9278c2521cc45073ef85060c0495b26d89e1190d0524134453381895a47291c63618dae3a58dee52f86425718b6a11496a63ce89b62c68e622f98dae3318ce230c8b7620786ca355495b47291c63618dae3a58dee52f86425718b6a11496a63ce82b22c48b1a38787fe2018e625a3968a32b9fe63c390ae4028c3e337969a5a88886066895a243969d2dacb1a1db87765a48e1e3a344532da8afa0ac84520b9968e3bc86fe43893b63b78f3f0908a5a09f4b6b0858b69190c6422dac70a4ed464352f8b6a5a98f3e2c091ca4718d8636b8e9637b89b627a89e219e8baa35586413cfd1ca4718d8636b8e9637b89b62ae8e162788baa1904f3b26d8b1a3998e6e2ae8e1a3858be62788baa2dd4b6b36b8b1a29682163ce8ef24388ede09f82465a388162da4f3b0858afa2c68e06399880a5a48f330af87760b94e972928a8a29e8a823a54f2313c8edd0e5c2b209083960bf4ee7801827d3a6c2421cc4e975aa96a65a693b62c18aea26c94be5a78216266885e275a03204748972c6881a3388e6d044c26a2258a45043c10e00981113a3ce623a2cd0238f4e4f30c8641354cfc64154d4333b8cf62dd4b6336b8b1a35b8d7e3818b6132ec216193c9b21934c6f36b8b7b2c68b6b3818e652d9c65a1d74b633988b3b3318cd22dd4b2f43a903d2cacf020bf469f29689b21a74b2741389074148fbd231cc72120478f43a90e51e1c4762dd47831fe826e7fb401f1ff801d1cec88e24047332c487ae0b082fd1c9d0164388fd91acd0ce406469f276827e1a0d0164388edd193c9da40690ce3bd82e5192cbe6398464336b8b1a3098b763868cc6398451f35b8d7e2dd45074148f1113cd0e23bc44633c090ea3eb44530ac9ff20e5c2e60e4cf0243a8eed0dcc25e7fb436b2c08a7a27a411f2998b2102fc0860da409b29c8281012c132172a04900bcbfa2fd8a45007ce1e006cdc639940132e08dd6304400b0d28bfa13c40072da8b5603283b9000c04a714801670380021309c8a1249c4212e9c660d384be6f48796325400302f804a714800a71d853a00b9c5a0059c0e0cd801270a800272183e62e28d423c68f1e43690de3d28f7a4168f720018656007801a0808b7a6f99c4217285c67239be22f481ca2cf862a6f48c5220c81320269c8a71984fe05940070129c520059c0e0009c860f98d423c790de3dc8f1a43690963de8f4a0049c2a02f800a71d853a00b9c5a0cd8b3a2cd845671085ca7238cb618a87be3f284526f940030129c520e4800a71d811e719883202f802e716801670383966f9800200187863e890da3d28451001c3362ca8b3a00140030129c520e4811e719801270a853a0059c0e0cd8f864298f561148b2a0dc806200080761e39bd2710813205985ca1409c8e3149c89114c01270a80be0129c5214e801670383361159c421719be20729bd202683a304c81690e5c39202f800a71d853a00b9c5a0059c0e0cd807e080a05e0dc9c8a2c98b2a2cb86563e190a64288d0200f9c8d0e4c00a71d804a714811e719883202f8cb90d7d0523b9411f02f802e716801670383361a49c922e68d461a39be601f8202047435b04c816507fc83a18a40130129c520059c0e0f2802e716800a71d86b202f853a0cd8d423c690da3cc8f7a0e48012192411f0dc86568298f19001c372001865502fc00a71d802e716873a71080be171804a0478e9a714417b2ea88c6312412f3c890c24238c89047c04a0029c7600b9c5a1ce9c420d3871632580be1728d3502fc00a71d802e716873a710834e1c5804a714853a0059c0e0cd9c2a1ac83ca02f9be21759c8e2f783963cc90da3c6811e6f48c9672284c2350411f0059c0e0f284be35040bf0129c520059c0e70a83ca00b9c5a0029c761ac873a710871614e833605f80ba17d839231d8f324368f1a350834e0059c0e12f8e9604c9bd1012c00a71d853a00b9c5a0059c0e0cd812e7248d46012873a1c69c4271985a216685a66f89c2a72380ba1ac8bde0e88f364378f7e19482021a39be5012c02e716812e7248d460059c0e2e6853a0cd81fe710804a70a85b216b817a7239be204784623d490c23c88f824188656001801e0dc8b3e12a8bd20d6404b07f9c4200b9c5a04b9c923518016703800a71d853a0cd86b21938f864298f3e3d5804a6f885be7238c5e2f780bd012c11e02e804a11841ff00b9c5a04b9c923518016))) (q (q (ReplayFast.packedGroup 6 0x38890fa43f93d65a5c79618383865a551cb2c497664f680f209091ca0a04e8b3848dae2c68e6237b87963a2503b0ac8b124fe977609082163b99fe5193cafa19350171c2801d27ed7aa007829a1149bd22c097a6293870a40593e10c2ca8a393401f114829a0ac830a27e97fe2c48e7a6008b1a723801e5d5976e1f083867f98da20948f933c28f861b14e9f008903a3a749fb7248af20a6830a0ac8b12384845274798062c6801e5dc9fe61ee82523c08f0a43a90ce40f8f92723975a0e186c636689fa3988b225f68cde26197e9723ce127235d1f39f830908dcd9608d5c933a08309723c8065a25c8b039828127acb0239089ea1db820e0b95c832c487ee7f85c772c6801d0c2d7aa0c297ad6f9d79e05c81562689cc90c2c29a6f98a622bc82b20c28b12384801e5d89c423c090ea40f9c5b2c89c53268979d710cb1271048bf2988b1230280ee3f289a640f904643a90ce3c08fde22f8a060be82fe06387a25d0968a0c25c436f89fe25d087a25a25c2b0908be5704ca622bc82b22c482422f98eda3b890ea4338f0241182fe04787a239d898e5ec97a23378e696f9cb1a0c25be32c487e67f84f4f2238f4d405cb025e989b25e78af20ac8b1209082162f98ede3b890e24338ef240590460b889d6247811d3b0c4f23b04ecb3f18ec96f6d0ea4005bd338487963618e4168ece1268dc7962d948c70d388c50a1c28627f827568cc7ea5714e4f36b8b6237b8e96393568b2c696890a6c7960a65a2f091838657786c64198fad5fbcf7e3ed4fa726d8fa55acc9962bc8b0624396aa3af8ec643a90ae400904a25389f62c856af27f89fa1b156ab055898a07c569f3028a6a03b888626488bd577c60e1ed8841576ce7a600522b3a0918f39f98050dccdb23098ded0c2ce765ec429b0c28b1a0a695e657c83720c9801e5798e1248a95de5798452464918e2c68e1220195da18383863a095f636b8e625a5cb623348e3e0ed8d0a78d522b5a38e8257d4373464918e2c68e123a095f636b8a8a3988b625a7429b384880a0b3875e0d483725a38712384880a5a582ce1d783520dc976e0a687622c6825e0c8813a82d922a11486265aa97555a5c29a384880a5a382ce1d783520dc8e821c48e12202968e0b3875e0d483725dc87622c6825e0c8813a82d922a11486265aa97590a6ce12202968e5ea829a5eb568f2c68dae399429b38482ce202875e0d483725d8863e2c68452298829a36893e20918be63b690ea3e286c20e197425a2cce239a4be709f8282083821603c97a65e687ff26d8b02365a0a90dccdc61ff8be50a6c80a2c6837238482ce1d8825e0c8813a1d783525d8a0b60a6922b175a0150a6c4525d0863a18483867c3829a77f82da05c9d090c2d68a5a3980657e870a0c283321e0430b5ec8452600870a4fe82ce2bc8e125dd8d865a5875e1d8863e11296ae5d796b22888a4209a97de5fb830a48a8e3e37b8c263478d020ef85f55fbcb1e0c685a2798883679757df18984515abc2462998b0618387b60e186b63e28f9243a90ce3b6903e3d98282047858a16380f225f817e32b89425f288da5fb56971c293fa114977636182ce2c78e121e888025d796960e1830e5f782462998af22c1922a48b8e3e3908ca23268ab22c097fa26c821609f8eda3b78ee243a90e24338f8a40590461b186b6275811e366863e217897e2618d565f297ee80ea0195a5c4525dd975e0e197b2183922a5ab863a5a556af2888a4209a83b278d8d8637b8d1e38f56ab18e87b65ab568f5a2968e5aa8e7e57c4fa73608fa55aad6aa5a68e7e5ff56ab38482ce5aa8762112875e18f8b1e1148e7e5db97fe1ef8da61c293f209186be3e490ce3d99a2e5d583320c686261689e6168bc7be2c7860e0e1858a05f83320c656b32c783327fb56af0e19f115aace1211487a21fe880239f976e5d597fe36983861c293f209186c63e290ea3b68d863908b025fc96a72968e215a4df2e2489d0d08dc9b62c082355a3d68a57997ae5ea968e5a4969b1e086fe0cc56930b384525ea8b1e2bc8b0e5d8969a4f8824629996925d083320c680e606a82825e88ee226590ce411811d5a8cd8637b569f38f8d0237b569336987ea0e196915a6d76238482ce1d884522c791fa09783720c8813a82d979e05c81565a68e561fa974217585a27479d5e0a783d66f6569b744829e0e19bce5d083d61689d495a3c4521e887fa20097625d08da60e196925a393e15a5cb1e0c49e3603483b15a4c24629986c63e290ea3b6827e08382165e9836b36183695a3d79e11487fa5d888025d083862c791fa2a2825e18e817218481567429a6200b83b55a2d68a5ec8e82600568b39e93b5571c3861b154bf26a88d93dad0ae3da53b739d97a9472e0060bf51c708582e51ffce1e1ff82ce4398762804a04d439cb1e09b82ce0c850bb2c08e49428c1560b8509b3718b79424caba2af875d423c9b636589e91e0cb1e1e044535a584525ab8e825aa507b26c885e274506f022816d) (ReplayFast.packedGroup 6 0x19e8f123e997be5d48ee25f84fa71dd82161c89e060fb9e013c4d3e64f593ea3b8c60e2639f8530ccd5a147921232e90f927ad7c25e397f222f93f10fdc3f639f89e909dc23609d8dae30c8c3e5a84c3308d827636b96a2007823609d8452069870a3b88e0636b8b1a3988c323408d8638f8e3a19c8ab22c08d563bc8b3a484920622f90f93bcd0fe48588be4824ee33818dae2c68e623348cc647b91f21478e4e37b8d0219c8e3d09dc236069801e1148ef23c498024fc978e7fd82761bc976d09dc7b2091862603988421c88fb65fc90ce3e98ee208382753f1cb761478daa37b4f130fd877639f93fa29986f25dd87a6091862603988425fb82813c0cca246349073c489062104ef31c282350fdce7e5e54237069801e11482362858a1e3d28e063998e621e88ce20fd8a8629d8ef25e39ff65ff82be4ed801a47d4ef32bc8e824fd97925fd975a1dd82161838f323bace8a2104e235ef97ba57a8afa0858b0a0e545074f593ea4e8860e2c285052f9ccde4f7977e5e2978603c821622197820a189822178eea22e8fc63f949eb4fe97ca5fe88bf03c87232be82160a18f223cc4237069801e11482361c88f4a38188be5e39ff65ff82be47d801a48093b522fcf4a3818b062bc8e8248992224fd979229982be1dd88be4008f0257d48bf1dd82be381801a48097722f982463ec8fb643890ce3bc8ee238897f626d8d9627a472311481a608d801e22f8f4a1c897c25e395f24fc8a6e03c82420a0a0061cc48bf08d922a38188bd4edd3f25d5976e1ea8da268b522b3d281a508dc1a600784520fd8f4a08d93b65e39ff60af91f75e395f21eb8b123818b1a48a8e6237191f65db53b73818b063a09226488979257d90020af87763c0c7ae57d8e063c0968a204977247dd3b67f9518f3268b753c0d1f65d68f0218390ea3eb884108dc01e0698f4a38184520069202463978e7fd976e5d582be5778fb24388ef208d97f22be82ea05597d5463c01e0698f4a4808e0600684522bc8e825e497725d682be1dd95de3ec90e23bc82ea05597d9413cce65a54f4b3d2918e5ff4f4b3a095d90fdc1a600784523d297c24138e062c6845200781a63d2978e7fd82be0fd95f21eb922a3988dc65db89e24edcf0243a8fae189884148acb123388cde5d597e6183850706685050fdc4525ff8c0a7fd8e06006976e480975618383865778fb64338f4603b83f5480ce0647fc81a5a251fb26097d5434cd7a3648b39413c45200781a63d281a657697fd3d2d22a1c8ce061c88e825f147233a087220af877647e8dc62bc8b065dc87a63d295f67f88f0243a903e3f24f4b2c690d239a8af22c1881a3d28fbe414904e3f250d33388cde3d28b2643451fb2c68b063998e621e88ce233790d240f904e43a90523c08fbe3d2801a3a091f757d975a5fa819a0c050d32978af22c18e822c8898e5fa4f4b3a08be75d695de5dc47233a09791069d7aa11481a61c88be61bc97612f9d3e22998af22c182462f98ee24339046047897e0cc9be51c8c70a069c45200797ae06987225ea48bf00687111c8d3e229c977a0af91fa4808e765ec8b1a38188be5799c2a7048eda5e690ea4008f021c897a122fce062bc8b0600697620918be63b890ce4119c59069c1a65eb801e11497aa5de82be2bc95e639d97b23818a622c491fa48088be5e690025e889963d28721400cb1a337888e26a8e6239aa01a25a8dc6207891616d906230d8d393e2c69238e47233818b1a2c49c425d88dc639987a220483020669741069d7aa5eb93b65ec8e06006976236884522988af22c18b1e007977a0af87223e2979a06997a22658b2241090e23bc8ff25e7815624382ea24d876e3218e45069c01a5d88b1e47e845233789aa806969639a81a65d0863a0c383b2184838678d4f8b2988b0638191fa4808c0a3f2904e411905243390d23f78dda5a78d5a5e88fd238e8cde328906239847233688a622bc8b060af91f647f8ab62c0979e05c97a605589a226ca0262c8903e410904e41190ea43890524338f8a400902e3bc8ff24348fde0ba9c925e69d4a26a97a2243900e24d8aaa21889ce37f87221cb8dda1afa09a2818949752dcca0a78f4e5e8900e21689ce23e9d1f3008dd9724cc0a03b885e23057671a38e4129fca7e08d401b2c7881600656972c781aa80653ef26c89d54edd3b65eb51cb05582e9428cafa1a7c2161a7501703b81f93a2c4f23ec4507141884127edbda3af429b2bf90a1007c29a0ac8e1200789fa4058e8a4fc82424fb8f0243a8eda3bb91ca2928a5a5fc89b636097d62bf89e94fbc2b22c49ff20bf976e1f29c7660051cb388827e5fc903b08383693a2d0160078e8a2938a6647293ed3a2c01e1bc84520a6801e27e90160bd83263848d8639f903a5d98b1a36b968e3988e8a2018a7a5d4976a48592125a557675fe91cb2c09bd140ec29a27e901639f82b2007845236182f60c98b12384903a2c68dae5a38e621e888063a28a824729fe60948f0243a8eda)) (q (ReplayFast.packedGroup 6 0x328be9757c8562b857bb33797b9752caea2c85c933378969720c1be40f8fc9716c85e7eb5c531f9818e0c15c431f6830168ec2ce68e5c2b3198b75704ce1e1d748bb06488ba2545c0f06481ed6f9c1920be4cf30398d7533accf233a8b7569ccda237657eb3988e6632b87a25fa895568cc2b27205a2f0ac82fd488caf6403922227457eb4048f160c057e73bb81be6f697e35da82f95f5cbbe21c57cb32888795efce1e39c57b322389695ebc2b20b957ab3288b295e9c90e3ad57a336a8d550aaca1e29082a921dc0a221d579f2ef887d252c88625241a30c8819f06781a2017505303490515e6ce121e58e495e4cb2e2c8578b381978736b8e6153bc15676441a753b81a60074bc72f1a095069c70206957832688b215dfd00a41257775dd89d95ded3ee5ddcc224108b215daca0625353e31f482c243e48bb2a882f9069d7aa71488ba4f894ee5ea90e24108ff213c81a65e98b022bc8a665e7815642982f22a882be1db89365de8c863848e4522ed3e253b97aa43890463c481a65e98b022bc8a66083908e29d8d965e689f203a885a22e8a06047576328f8979069d7aa53b8332069897e6f957532058315579c0a221e50ef57990ed4fac9aa4fa43a70e98dca2ff57433fe8ef95a7c0c20415697202968f3878e655a2ce6639887a232b830625495f74028f0d57bcaa224b465f36f865e35555eb2458cca25a503740d9075579d00a25448c30b383211c9c8c21c989d1576d06239853eb223896d4f9c3724f7c23639053d709182814edc12a05d53a309082b20be522b40f81be0be52233fe901d485c3821115213099805d482c3120b38821481c90e25351f72a8894d069d3e206994ed47ccc8638f472f1cb8eb5437ce0639a508f083908d3facafe08590dd3a7ce9e3fa51ef2ea8879069d0e24118f7e4f881a65a982461ba9761463ccde43fce0639850eb2f98e61252c90e25250e32bc90e5437c85e4fb90223ac96a5436c2465a950cf2be90e641190cb3df96a5430cbaa21c50b722388f1069c1a653b4bb32ec8bb637b8a3e23c492b24a894a6f68fed42bcc6680e43972c4839532ecafa32e50ab26ca02d429cb068094ee32948ee1425cda668c403f2f4803d3d3c9aa3d34fcb2c18fc902fcb9e02f41132c78111422c34e81f50832df973d315c34e31541630d3816141ac3d669c43fb0f7a03d0cfc33e0fe43032c48301414c34a7fe46530d08651195c342195439b0ce8399116c33e11644570cf8455219c846219486b21188690d9c3360d9494f2c2894d276c9b227649d326c89d10becb120be43072c48305396cb0e39649572c28955252cb0a25249532c289510dbc3360db43630cd83613bfd0523bf4e934308e91416d0de42d4f1f4378f1d40dd0de4224ffb42b8ff93d7d0ae3d74ec742b8ec5283d0ce2834f474338f4540cd0ce4324ea74388ea53fcd0e23fc4eb743a8eb5049d0ea0494f9b43a8f993d8d0ea3d84fab3ea90a940bcfaa4204fd73ea8fd53b4d0a63b44b3f4368b3d3a1d0da3a1502b43690952cfd05a2cf4feb41a8b3d2aad0362aa4eb740b8aa93a9d0322aa4a0f40a8a0d244cfea24441273ad8125008cea60084e933a4802143ec2520bfcb120bf50e72998b232c18b21413cb127f9464b2c68649400c9aa4134fff381968921bc08221b4b5b0cf8b59045c34e0454fdf0d2a085012c34e0124fc32c6a0153e9c34e8024873213887121fc84e21f4d5726f8d55082c9c2082437f0d1837d0efc34a0ef43c30d283c111ec34e11e43bb0d283b90edc34a0ed43b30d283b127cc9b627c49e726d89e527bc9b627b4877213887521ec84e21e496f2c5896d122c34e122447f0d3847d121c34e12144830d3848125ccb1625c496b2c5896925dcb1625d497b2c5897939ccb1a39c4e632c68e6139acb1a39a4f830059c0d0c7cb1e0c743132c783110c5cb1e0c5431b2c78319399cb1a3994e6f2c68e6d3bcc7fa4394e9736e8e95325c34e3254b4b0d28b49139c34e816437b13983793b8c99e72443232c78321388c8922914d77091811f2998b060a08f820474d532a08c3330f8ded2fac08a040464b37086492f9cd8e35d8b392f2ce060064b2b326906127acbea31248972c5888e291472336b8895141d0523ff43f72c482420bf42772be82163cc42373838e0a2dd401f114801e069827629282362a28a7a2a089ea0fd8e062878a163988cde338968e1e88af22f982be1dd8bca006850638880f21c897525f895ee2638b292f2c23609d8a4a2a28a7a06984520078a8227a8af20fd8e062878a163988be61dd8cde3388d522f2921222f92052f2c4522928a7a2a08a8a3818a1e2858e623388cde2bc87763548fa62168cc633482be3bc8c322848ee237a86721a28d562ce8ca22f24fa71dd8af227597be5da97525f880f2577888626388ba3ed8f134338fdd275c9b20858f3280a89d5354cb064f993da4f593ea577898e3f08d522c84ee33bc87763378ce23818e3e3288d023418d0a2ce8d56) (ReplayFast.packedGroup 6 0x39d983d88ecd0a391623786b9ae5875c8366b961af2c68b1e585a1ae875982588ccbf20ed622f03483b186be22e585e1ae585622f2c68b1e609962e1fc98fd878e1e20f283d668361e368483e26c058272c68b1e610a1e22d9982588ac19260c582760996061ef95fd609c7ca1fb980d585cb1a2c7961660987ca58056172c68b1e1eb87b25854b672b18ac22d9622703283b9888c0ca0ec621f2fb83b9886cac22ab869a39062171e7a2132b08aae82e620f1e296f1882cb1e881c7020c9472f86f9ae51cac72a1cb6203297994d87fcb9a3518d5d87dcb1e87da1fb1f287be1ec961987dcb1a2c7a1f662087ae58a61f72c68b1e1e987ba58e61f32c7a1cd87bdae220f9ad920cdae26b688326b961eb53695d739f94e1572cb1a2c795ca2c68b1e57595ce1f8970d575cb1a2c787ae1ec95d5879c7ee1f5962d878cb1a2c7981a58187e261041c317181c1877c0b687461db1f498fd875c7da1f79655872cbf20ee61bf2c7832986bcb1a2c787c61f087aa58e5b9722c8c156a2cb162c7812a86b5a7f172a1c969ecb1e6b99a2a691c29e0cb5a031ba882d277cbd230543670d883662e69a8a2e29a7e2e79a7a01a807e68089de69156f302e8582874445b2c68b1e86f882d003c00e6e585de1799b362729aa1003c53a3178b5a1169aa200385da8749b35572d6da57287ca5bc49df27788dd874cbde0e661bf86f8829873c6ee0c961cb2c58b1a31d8bf233f61c704e8fa5870d03e75261bf2b18ac286f5d4b2939d4986fc65a1d961bb5c196fe26196f986dc39a305a1b340b8f4186bc0c206c61ab2fc8fdd869c69a39246bb01d8361070cb162c7813a03481c11adc6ba28286b5868c13a1718481867c06a7f5619b03780d225b411731c84ee04561972f48b8a83980767f561931758481863c886263894d862d31a4c5805d861c08a841618329e8b02360895985fccd62268969237c8de2ea809621f5c0f2629c0d85ec9da80a829985dc9f62818b222cb82fd85ccda23028dd985bdd467af84da7e3616b11f848a04c8535859c0962ea88de21e44f713d8e35858d272449917e1a7934d7d5cb028255e8f00c804e0595c1f2ed8bbe38f48b726688b5701dc060f983da0fb9bfd701dc060fa83d27075c077a39c057d3dece1349d611cdc73605a5ed37b49f667b884927e25ed37b4849612e9eb17b4dec61289f4d7a8cc767805d677599ee275d84be7e25d677599d5612e9cf5759c4d21319ec5749ccde26b8d3d739dce67599f561349d25759c4a21299d65739dea27b484ae739615f8579ede1299d71857c4ae1289cf174cdf6274c84d27ab612f857a12e74a84aa73a612f12da12d857dd7a7b984a67da615b85684ae1349eb5856dd3a1289cf9855c3d20f69ebd854c05200d8175853c0420119061852cbba0df61471a68e3d5ddca4e5dd61433b2905584fc5ca0ed600b293a00907ec15607e6133054a13184ec9a275c613772c84a272a6133056955584bc4da7a960178058f0584ad7920be61273b7a12313c82dd847e0220ba611b31d847d7a3c3de7a3505300c803641842ef2bf815e0bb42f32fc90510b7c2de2a582f1845c8f211088f5363cb023288d8e38e61132548a922c8610f3638bb6256610b39a8e6e3708f39806cc46806610704a8169840ce061b0cb7a39a8cc641843430ce83421b05fe37f8904183fc46614960fb009816943ace0639190ea39060f72878b6943ace065ea90e9279cb0227960f34188e6d83bc12a06d4cef3998cee39a605b269a05983ac9aa3378d39839cc16838d02e3cb48b721788862ba88b5837cd5a747431b0b38319836cabe80742c72cb90e5099c2c60998315835c46614b60d32938af23c181be13c8c2240f82e24fb891e2c8414f2938afa26881562c890a64108aa23fc8c2224d8fd6276414b0538149833c08a05a60cb261a0c3243895182fc60a75160bb3298e4582dc4661d5602f384875d484c24680b426b09a921182cc1567284ee70858a5a0ac8ee5488cce234b48b740392223fd8f1237588b51a7cafa091869d82bc2b20fd60ab3298e3d828c0e223d4ee70948ee643e609b329853581fe07e828a09a7d184d274860a312484be12e9d29826c4a21299d4581fe07e7af9ce212b9e9d81fe07e73784c67a9608712484c212e9f69820c4a212a9f8d81fc49a1259ce9238ca62238606f3298525817c2423b983f5816c0ea047605309482464eb48e32958a7252148cb23888ca291521748586c5813caea276604b2938a5a2949461811d48a29999f1810cba608d5fe33fc89352e9cba67f8416f329816d80fc24609f603b21793ed80dcd9e36898dd80bc242589450314088c5809c4661d8601b22389aa240601713c82e9804cefe3e74f572a08d520dc8f55802cb2e7525ffb2a08c3e23c5fef00a81057f9ceb63bb4fd735691f1052c1560528866008cfd60085fe32e88e3d7f6c1aa25e5f135ea8d3578dcb7a39a8dba5ea8b3a781cd9238f5e0304c848177fd0663b65d93)))) (q (q (q (ReplayFast.packedGroup 6 0x69a1f6572845a1b986f219d871e17e89ca3ae9b166a28a331299a6d272c4a212c84ae6c99a563479a8a272471f2b18ac21e8844a1d88b1a28c871e528d8fe63d8e2739d98f928cdb3a6c595e20f48d026e7445b885800e06981ba2b18ac21e8844a1d8836616c85ae1168a321c79baa3958b162c68b1e595819265f4a332c58b1e58b819263b445b6aa84a212c84ae6a59ab61ab9a410d9c3c60d941bb2b18ac206e845a1e8876286b445b06ea2162b18ac228c8a3628e8a16528845a1d89b5e6e684ae1288e266c68422115445b06e8459528c00e88581a5194da765e59b9906ed616885a1be1949ea206e800e6b99afa6a48586609465386fa21600381a65858ac62b09a021d786665288c7212080523428d1e1948c720d38a3228d837a2ee8bfe2dd54a3885800e06986765285a03885800e069a1ae11f9a766e68c725e5c4de6ed54a35289a6e69584d66a041bb2c58b1e06e5617885863a2c68b1e680450304c850157ec3520d38765578d5e26d584aa6e955e312884d66dc4f533208b753b3dada6b884ba6b243fb0ce83f93aeda266c583ce6ce4e4b0fe878a0db4b472b18ac21a286761d7859e1d949cb2729b026c783de68349cb2729a120f49a3d272c3ce0fa9b4120cc0ca040474b8388c111cbc4926c5400f003a21605c46bb6b89a926b39ad66b284a227244571159bb63259b5e1289b1a1abc09e852445712c84d66d79b1a04c84860278b460df436787d86ea572433f5268e7e524421f2eb8073027837d003c6ba2c7800e01c821e6ab9a966909a9287ca1f60cf83268858b1e1c0801e20c433f13487966aa421f003a2162c68b1e08786ee0cf836611586ae57e87ae5e546af1f287b25784457003807208786ea1bb833e0d995ca5858b1e18684568928326194da526b284d26b8445707085ae6d29a661299b0d0d9cac62b08b66196a24a07087690cfcb1e0cb9ae5087c072003a21628c8a3628e8a160cf9a460878e266c69a2a882836611484da12984be6ed9b5e0459b890d9c3ea0f883ce6ec9b8a2d29b3d087c21e1e5a1f50cfc21e19c80720038ac62b09a526b29ae6194a1f613684be1da9af60459ad9087c072003a2162b18ac22c7821e1d7867a86f9a526b29ae26b09ae613482da20c421f003821d01cc00e2b18ac21a286761d78072087e1f61cb40731ae800e1a28ac22b186761d7807228d8a3a2c786ee1b983660c985ae88d40732c79aae6a4a1ce87d400f1ae8b1a2c7800e1a286761a5869a0cf9a426a49aaa6a99a8e6af832601c82da0808d4609c86ee08788263b3871682986550cfc00e1a686761a28ac62b08b1a2c7833e0d9882e20985ce1d943671a28b1e1bb83266949ada6b884c61ab433f2b08aae16d845a0458e49003c6ba003a1be6a4400f1ae800e2c58b1e16d81b9003e2162c68b1e1d2800e6949a426999a5687c9a1a20b88260d9853a17385e61c58f1a6979a863ae8c5e115400f885874a3d480760cf9ada6a89a46687800e0f19b8e0f39b361769a071b48bee0ed400f8858b1a2c784520d886ea3c6882e81d8eba173800e6d2433f8858b1e0cf9a92681a2061145a070f983e20f29ab2681a0626a6433f1e8833e0f89a1a897a26e6825a1b2c68b1e691a1f287885da20b433f01da2162c68b1e11483621ba8f1a20b882681d8eba14e85ce17985da1c5833e6b59b326de9a468779a193d4cb1a2c79aca6a59b0e87c882e209853a17385e617687166c29b2a6c0833e3d4a0566919a0e878a1dd691cb1e691474b890a1ee6e49a966c384ce1269b261d29b096e4c4da12f84a66e49aa21d29b49890da426999a5612e84c21249a6e6a09a5e1d2cc72173874a11f623b87b9a6669b84ba69561ef87b9b0e1319b151aee1be1ae61ef12f84d26e1550b39f9509875ce8254160631b49ae96bfce7e5cc43f70b083f522dca6a22d5af32eb84326bbc0920df5aeb107a241528d4a213684d26e95adf40a9071528db161379b2520cd4a21ee94e91abe2162c686f21ba801e5428e7a54146532c68b1e1a2868e19c86926b29ac26b79afe01d8b9a15e82023518f1a829865219586ae1c587a689946bb69486ba0729ada0739aee2b08aae1a48d2238e46bb1ae9afa87b8ac22aba2391aedae2694a2161ae84d213184ae6b29ada6b584226bc46bb6b89a528858aae285a1ee1ae842281a9aea1a5869a6b08b6a6bf82da27394fd1aedae28859aca20c9ad66bc83c61ae8f1a81d96f21029acd6bcc63a167a1d520cdaca01d8ac62b08b1a2c7844a2d68f5281886ba15e8b8a2e68b926bc9afe6bd8d1e20c9ada19f87a2897876620962732fc83bd89bc3c66b283ca0f99ace8909af189ac8ea04262672099ae5898d57e5608e76561625f89786d26b9625f6b383ca6b25b8f6c39a1e0fa9b8d896cbee0ef62572c794a659293a60859ac1894c1926a461f72c68b1e87da252879a1db8769655894e1f62c68b1e587989e893c7e261b624b28d8a3a891c6721b962432fb80ca0ef623f60e9842) (ReplayFast.packedGroup 6 0x6483060c08a0647d45f71fd85f619a5e6730d9e657a6c7c20c15e6730a8b75757c9ba7575d93265994974ccaea27457df18897dd17dc3aa17d5d2706488bb22e8a062555c430b09c41164c3021648f6a3c34a973988e6632b87a271583022a58aa22c8977e2545c932658aee2c8903e06f9bda5f857832bb9781721ca962c857e324381925f85a2b3009a29715cf0e06f900a40fa111710c18e7105c537219ef60f39f3d70bc77a63d5c071f982b243e5bb73818d8e2f98e973a58b396ecc77a06949db08589d96ebce0636386c16eac77a6d24ed72da89f229d8ed56b3d70639d970d602c85e4c84fab1369e653d0c7ba602422f3ea8f41082c22e082563b1f29639196c65a6b35b9f0f5a1dd6e6c3520d387556e4dc1e82550bb36590b96e3c77e6d25b8b03483bd6dece626808b39571c2521f995c53e4c2521f99be20e18f916dcd0123c582f96d7c7f260a50ab030805d0b4c15621790a9082c2d20824b3f2cf90b16d2cafe05782e96d0c80683653db05793d9602c7c26025b3f05482e96b3c7f66b35b3b03481ad6b3c79282d54332179ace252542b50c898250a494b260894911dc4763205b2b3388b115f9c19224397e60ba520726192051fbc7ee8935acf6b39b296cdc85e6ca5b333b290216caca562bd89d16c9c0fe8064e233728e216c7ca7e67d48732ed88716c6ce066c3d1762078e656c2cd9235e8b7525ccce625c500f262900d6c0dfae2499d7128aca2a3985a73321893139cc99e24b4b13371881239c4a032c48a013a9cdc63984a0324381922629a720be8a023a98f056bec7ca1ee98dd6bdc3768265ae75ae86061145a8b3819a8a45d5ae31f087ba6045adb2328c496b5ce0682e5acf402901d2f1c02e0ef40af02b8bc56b2cd063985ac370788716afd0661b15abb04a81ad6adc3b20ed80da00b4a9331c848524ec3460d3852124cc9322a4893947bc8d647b5ab3523885e51a4bc32f0850a01c4bbf2ef80a28255aaf3718e6d6aaccb2065a0c16a9cc7211f55db33795d96a8ce063915a9b04e85f5576c33683a8ad62458c3657647db1f683f5236c9aa2365a972248bfd6a4dd2634b5a8f063860a07c5a8b5ea8e45691c9aa6915a8703281096a0c18e0c05a7b113874558ec7ba1eb988158ae1fa58a963969dc02600a81ad69cc90e06482fa57dd5f6253409b1eb82420fda006026509b204909969bdeca6869f51699cda2367989d697c85226e8a45096c25a2619589096c98226695a9082c662096820958ac7ae58a5a5724088f62eaa095694c0c2022810945dce063388e6145cc9b22bd8ea5454d17245d805d453d152453805d691cce65ec5a432008319236cce62365a3f1ec87a6552431f09b880e0c75a3b2bda03958ac7a61ec9629472cafe4724bb32e88bb168aca7269c5a1f1efa1e55ddcaea5dd5a1b124a081684c8e281157af0949c514f5ca724f549132bc97ad212c84a24457972c69795683c40e76457532fca13d13dc13213d4f4f09b9751315c7fa68e43372c68f4d02fc33602f44ef13b8c55058c5ca058577b2938aea5de5a0b38487961d45a031998e9524ac90e24a4ecf268893a3b39d49609c90e863579726e88522a28dae29156173618e3d578c4260df506b2b78e452a3ca8e2914cbb7018cba41a9e9a0f89c2d572e15e74c53133118d2d4c3c35684b84d685653032a1884e2148c467fa4aa73718aa54bfc97e2d992fe261899a4c052ff4c4898e4bf50b72bb89862439fe27524ecf3fe90493aeceba3a08e7e4dd4ebb4bc8e4b39d92f9389c8562149c91333cca61e78e3d32edc067159ec60f39f192d9c84e2149ff92d1caea8479d492b1ca8a26e885236d8aa70988a4528ee00a0bf4a37213a181285c15e0b749cb4b2885e4b647434cc930e21793611cfc9aa42d472f1d08aa61cf471f2968cb91b9c13a31da1911aec6ba1b99b5612e9b091b9c4961cb46bb6e19b0e1289b4905dc02600e8175194c0a217ecbb6825445b2679951003e21a885800e06981ba86f8ecd115ccda3338b750d9d2fa4b88e764bc433b662998239d998506ee21606e833a167836600381a686f9ad66b884ae116436706e83c60ce85b616785aa88284221ae433b0d981ba14e84560f1840a108843a10d9b3e6c69bb268a833a01a8b8a3924457885800e069836606e85fa1689aae1158d226eb81d669e44570d9a21600381a66e681ba6ed865213584562d19b1917edb9a2b18ac26d7876211584ae69d445b6b584b212884590d9c00e2c68b161b9997e2c796560d981ba86f85f91b9c36606e871e1e88ac62b089ca1b9a1f61d78b1e003964e2ab8a1619e867e2da8a361c28e765944a372c78b651b9c7a20038a3628e8b1e2ab8a161b986ee19e867e2da8b670c9a255272c7a206e800e1f889ca2d998f61bc8e25272c7ee1e88b162b18ac287d988e1d885a616881923959ab91c7c5b21668e566de45fb89485a26b5445b6b29a521ab9af50d9c1ba2b18ac21e8844a1d88366003a21628d8a3a)) (q (ReplayFast.packedGroup 6 0x59502b12a84da8b89cb135ae2ee72f9cb212c9cd1306de0e78a84b27854bb305c9cbd019cbd686c403f8b9a2f61a4a2e600f84a68baa2f60199bee1369e523479e4e01d9e5a2e68dd610d868e19c9df27908d0a3488d467958bd28bf8dd61c2810e2278bb287e8c0e7929076025905a82589c63584b3702495e100fc0668baa2f66fa9e0e12d9e2a00f8d1e789403f12d9e2a00f8d22788403f12d9e2a00f889e2299e1e02597c900fc4b678a8e3278c84b678a848e3429e2e3178bd2303907240a843618e853a7ff803e2509e1a16d9da5019e2ea8b9806612d84a62cd9e29303cb823758c0d2cdcd220789e21019e2e68bd80668ba9e0e1369e528c19df238c9e5a8c08b9a0fa8dd68708f263cba08e40b8d6a35789c62738b367928c1a22788718c1e2e61a3a2f58c0cd1e79362f78bd9e0e1349e458bdc4ae1299e158b9c6968bd80ae8c084ae1a29e7277d869a8b963031a2a2f602b9e4a791869a7968b961a5867677c9e420b6a09d8b9c4ae8b9868a7a162f7365a2f58bfc15205695a18bec42281a62f71a58b023b562ef8bb9e5212b9e7d8bbc4de12d9e458bae2e28baa2f21a2a2ed8bce2f272c849272a62f312f849a78362ef8bb84c61269e458bbdcbe1259cb18bae2e278f9cb61299e1212b868a79762e7273815205695998b8c48e05c609f2738082080a09d8b7ce8267559c3668898e67062db5fb88418b5c5ae6ce5aff6bf97398b4cf4e2b780198b3c3320ca825e23062cb1ee8ee58b1cafa08587ae1dd83958b0c7ae24193e18afc12a05b43f30e183f18aece0a19762b71df860621053ef08593ed8acc7de69e49db2be89d97cfc2162969f3d8abc1565f88ebe70362ab20088c18a9c03a05a42e32be82160b862a332c8e59403cafe055900d7f9cb0e2be89b20af827637e9fe5405c61e40547f306387f20c0629f3278e3d8a6ceea0ba57e70ac815626297e58a5dc4226897916a0c7c26a0629321084623a650cb4328ef58a3c7de32c8dfa39649032a089018a2c2ce387880a1d862877d99f2a1599de57a5e2867a583de71462870d583ea71461b30e6a1b230449fb24389fa2536283329a21589fc80a31b627b2669d4989dd06245d4c631398c723188485586c706007427b0718279580c7ba1eb987d010c04201381b557fc3520d387693d0cf42580961a1ea95fd580c7a61ed96012a9cb1a2a94f431eb8f4189bc3be0a4802d899de1278f84a672d625f0d2834e17b624b71d8c7a8468e615d1d74e5d197565d29e072528a5e2bba249686de068219a1a7d15e077af9ee61279ea55e8c99e1c9c85e1c94d733289e05332ccca5ec42a735c86665e8428f0a9828e29156ef5ba96ee3a096d9895c3867c762533688f9169ec2be1de9a79893d7aa34290fd807c2ce807624b5df8b21890c79e6b5601f200a01d037c0de0ee62372058c6d179c5b61798d39886d06243f45930668591885ce121e68e45883cca681350fb24190f93ddc26e0c5c3320c5462b18a8f7681596f16ecc7766ec620b36b8e6d881c5c62fb8fdd3d4c9ba26f8aca2b38f51824cb96824486724688aa219609327385568248d6987ec9ce155a09235861f728886d687c573f2e4973d827cd4682761f300283be0368a455cfc4d65cfa1ef8198579879e20e0db520b482882d878d9522649975875c03a00a81096bcc4fa6bc61cf79783ca78e615b00e802a040612f8759501737e12e85684de12c9cdd088c20208861c32e2836d86fcade0c861af06682520c1501b2ea8c4929bca6e40661932bb89a24396177030a0ed0c7c1aa0cc831d5f8dbda06f82b25f855f706687c20c0a17657d607b08089ce351822281e8d65863c91625e617b2ba8aee2bc959985cc00a0ef8bee23f616f04e848984ac2b22988af284a614385081f16b9dae6183861a5d5615f20282ce5a38fc229086e60c8614b28186c584fc13a11e5b972df8bd66e5611310d829e0405ea30779bf573edea273e60eb03b899e0055a9b11f9a9a12160e325f8a39836ccde5e260bb02e854e0e65ea37a8a0ba12e84be75e60bb7a89d5a134a16d7a8c4d613684c27515cfb73e9ea273884de85b5ea31329ea173edeca73e84c67b960b736986c531ecc7a11f608318b845634b606380890e5813c79e58560472c28aee5e9603b243898a065895227ec9fa5aa601b2c08e0638e5ab36ac94795ebc9a25e497ad802cda2571600771d8dc61228c7a3985ffb3878e6131fcc7e1205d27085a05d721c2160e55c570b087ae0c04cfb3718cfa2048e6d58ec3060c089fe72149576f681be74948bb3c39c5640289f6255466b06481be6f6866a1e88e6e32b88b958ad63a58a5feb29aa1712ecca822ec5fe3293a04d74cca4e74c5a3b2949a397cfcafa85e472729487253faca5a3fa5f1b1ee87c260557bf26597be8705b730649b722545ef738797855efc99619a4a970668a95201c8065ef5ec733897857a8c4ce73a4b3f2cf8d5d7a6c19a7a651f75df894d1fdc0f235d466b6f681be) (ReplayFast.packedGroup 6 0x440c6c24c39cdd42fd79268b4df321390bd2a5c19253f4a03213a1824b68af6090890e0b08a026dc8df237e8cae5e192f9280c2422804a372a58a3643dc70a44950bf86091a92a5d0be2a5871643d8a8a26e885239f91c236b8aa66c650f742f8a961eb82c239f92fe44090f64a6510328e823e09497961bf928143dc85226e8a8a2a98dae1c59b192a5ca3642f90f60b087ae445884e4bfa18239f911e44d8a4e28e8dae3818c6e0948a96441881244050bf39f90be4a6918a4bf82be752904213c93326e3911388386c142fca362138d8a43ca1824bf87760af911e752904213c91ca4444d8b097979528dd0be2c78a3608f89fe091914e45992725f98d8a2a0934e4c18afa60289d5459d0be28d8246453823e39f916609d84f241092fe75251672c7929a36b9a5e29e8bca49a4a37459915245992620af803601680520118a364bfa20e43886c2410a18a13c9b8d453d17e39f914e4625167445901245f8e7e4628dae5e292fe32b9d4a40f9bda3618d5245a894a45950bf42f9336498a2c645f53373a681be40f933645492fe43853370b087ae09092fe28e5073261907142fd116213a18246a913a09d84f246c91a641090bd4b4c6aa4878376477529b213a1824d85263213a1824d3515321380360168052011a182454514f00d805a014804688d914d45bce126f84d8b29e8db669749ef29e8d8a27b511745b92d26fa9116213933a2998e7e3a08af24d1934286092fe4cd90e6085904241184f23df8f3280f929a71d92616fad33a6fa870a4d05beb3a092d16f8cb1e0b39d5d6edc2b28349a315f9cdb65f6cb1e09b9a5d5f3cace2b08a455f1cc522e48c8a819a19d5f0cc7286857bb8508b215ebc77a6cf506b2af9069330ce125eb4cbf61987aa64f4b3332f8b3233057b78108e455ebd092391495b2c08fd2256884e2dd57a316b8fdd3b0cec207e578f2ad89795dcc12a83ea0ed24bcffa24b4f9728d8f955dbcca61b04f9729e8f955d7dc0a0f59e915d5cd7a8ae4b3f27693ee2e58b3d5d3c98a8ab574b3fb89355d1c7ca57856a31f095e1542c8166ab54ff0559c99244cafe05582b2805904d0bfc2b224483920bf54fb2688a3953dc24642554f318c8d3553acaee5eb54e72bc82b25e49be1404d0ca09d4f174048f16715537f3318c81486cd96806514785787968a24a6f8b68a6d41dc7e686b4d770be903e306c9fe2c84aeb7c39dd61599f451b0d21a54286c22ba801e0698a8a1bf978a31b8dae114917635a8dae45d918e5e29146452950253a94e62d8838618394f637b8d520968d0e3449f152bad50a4868c6e1e8978a36b86c21148aea37881a6007918e30f91763408c1a38fa01a183876e54094fe47990765ee899a5f34aeb5a886c2486950a36b845236186f237b801e53c94ea540937e29e80f253f8aea4638d7626394f95a8d21a5428dae2a096a1578c2b22969d25542c6c200795021b081a600795094f9ca660919c893e5e1823608b0270793e50d7cf960d796a54fdc3b688c8dc243f53b726a97b1486d21a84b81a5486c6c20074cf32688cf147acaf65e850a32be9c853e2cafe5f94f233c8a03d3d2d0da3c882751bacf8a39146c31ba81a63d28c6e3818e6637191ea5ff921e486976e3ff86c26eb975630e97f21ed870235c93f2540868e09182164288dd678251eb3d286ea3818e663718c6e1c091ea0694f4b06987063d251fb0aca05d1bac6ea1c181a63d2870247a93f2487921a5db91fa54097f2436a2ca3b795f213c880a09d978d47ace825dc93f65f691ea54151fb3818d961d4a01a19c97aa6ed90fd47acaee299824686489a2816904643397c63df97f61ff820e80f51e72108b2675250eb2c090e942fc986438507741d898e47e50775f089865ed50732bb8b2140ac6163f3ccb280e4d633389789306d1ea479975639f975e5e28dae2d88cae337974a354974e2619745155cbaa579416716ca1c901bc16601b84b612784b240a8c8612385563069e728be9e5d155c68a1554bc729186da2f143fb2f48c1641ca07615a83f9059c1661a28d6135ac6d288c4d6340a806e12da2e272a455705c9ca9088c08a4ed421f02793b5059c06e12784b240a8c863069e5e1088c8640a8c1a35a806e12c849e7978b8e123821e2f09e7a7a1869677d808219d9e6a35181662278dd687e41673758d4602089ce2e3816635888ae42f9bf63a8822209c810d059c082824406f40a8c861239e0e01b889e0599e4a3f38d6a79184ca78f8422155869677c4fcf40a868a78345570208fcd109c082155416740a9e0e123a06a108842501bd02a78395e2108902a7838c86123806e793821e41d406f40a9e0e1a581666fb902a783848e81a9e4a22b806e5788c8677c90763f3e06a7928b8e2f09e5a27385563f3a08e3598d4619d9e41578d02a1099e0d059d02a7838166109de3e132868a791416740a9e0e1238092321842605990771a28d690a4cf1e0db40c70318292040505b0f48bd602ea1b5059e1d6))) (q (q (ReplayFast.packedGroup 6 0x1718fde2d5a1a117de25e17d4f933879b79052c8460524ecf2bb8ecd1fbc7ca1fb4e4b0a7844537ccaf242f4b671df9b3d14ddcfa14d86c12a9c08a0d64a7720e9bf9059c0ca05945e3178a1a9285cb927f54a0f13084ce72a49cb13086c1252cb9687e466b2e4a19d0c6c5d6871423f499926a39f8e8263598d22d8978a36b98b232b8cde35498c22619e0662841b306687c20c0405b0c6915e0c6823e01681b244592e24b28a62243898641c903e6f6866a066923e7238e4919ad76a84a431b06c8a0e08f805a06c9c767238e8245f92724919ae20ac8da24138f923c181be4778c223eba2b6487879a3299ad638f8b024c88d5a4d3a1626cd93024c1423f08f92aa08f928a3a081b1016c23e016866a4aa405b19a894a0c681b24b88c5645f91261d0934e0858036016823a4c88a7249ca162368824680f8d5a3b68ede3df906613c8fb61e589ca491a01e487877e28549cb1ed86c61afa2b60e1863e4b449572909695252c94a19a81b22a992e1252c31a252825e014804620288c248081b5252c66a08f92a919ac66a0c647432c0916d19ac1b2374823e01480463a0928a3ae82ce480880a5a58a4206d83210c6c1b246c8e82467429b0ac830106cc1b20c690f606c831a09c833245f827200d805a0149262271821608e932205aa0b107dd77e75241ef297894a6f6910506cc31a1d0804601481b208f9116213885227289ae2a08c3e23f80e207b81920a6919a37c91a62658036014816a44e815675290b64158c863b281fa17f81f6464862246741f71e6a0d507bc99607d91a637c8aee293913a2c881564158eca07b41f7213a1822658b667528a7640f905645a89563b28cae07b81f605485fe19a920d2d9d1525d3931929dd74e2659d4a40f90562558eca32b9c0e07d815a17f866a45249cb2658b6627281920ca9dad272c84e00d80524698df2468885e05a94ee44e47430c68a76445899621388521d092ca2bba1824b6915e29381562c890424158ff23b2900e27292c22a08c3e23f80e207b817e065923e200a2ce69047430c68a76213a1824389116265885239f929a4cc918a75290424158ff23b2900e1d08a8230f88fe03881fa1858622495a01e48b50e389f8a7708f91164a58a761c8978a4a2923232b9156185a03929dc23e4a2823e29d4a972a088fd0a6c1920a64a7739f92b90c6c23e4ac8a9646e831a05f9116065924e6908a760cc431b2a591ba29d912e4da9116265823e4ac8052011831a06d916e80791864ca8b0248990e205596b24d4904208590b613c84ca0b7431b08f92b22a591ba29d911645383320c6514f4da918629d912e4458996438903e6f68cae83093290c6da420c69db2493880a32c93752a5ca7644b936a4458996064824246182b248a90e129dd11601480462a581b246e832a29d4d772bc82b2265819222e895635d4a7746180360148a764ca4a974da823e4ac825e0b380520118a964dd880a0c89c8e06d4a9739f92f129dc16a2a54a372bc91c5279c98653949933658ccd19acca634b46030e186027bf43677d89f4a12e9ead0a6c196465423f0a6866a0d98e8245f823e26482be1dd927244987a64c091de18988423ec84f24729321264c9e628d89924d34a37404824649c49e72a18a763a0917e49c91263d2934d08fca363a0917e2a98dc62c6912608f8a764d3a2c62f291b108fca720af884e69797da08f91b240487ae817934e08389e52a9ce7a4dc4a3726e88522a18aa6283ce7a3a093710a6c66a0d9829a445936a46182be1dd8a364d489962838b4528dca76264cb6e2dc8b5e2d38f1519ac3660a6911619a8a363a08e7a4c19372480917e49188863a08992185819627e932128dd36a4c28a5e26391861dd82be2bc8b2241084f20ba8a0f055932919ac3660a6911619a91160d98b0a2db8b722d78b4e3a08e7a4c191b24dc8a6a22182c24c8890e2608a360669246426917649c8a1e36682524138f0a28389b24d38f17365895928dd1b24458f16253466b4da91ba4c28eba29782c2263932a2438aee41c95f640f924e06f909a41392790d9ca3619a836647591164b89202457923e06586125ac92c90d9c29a0d94a3746782c20a692f244592e22989c924b2466b0a683664b8829a4bc91162658a624538a364c092c22c8903e06f9bda19a925e4f8919e480923e06598264b24a374539116265884e214910e4398a3640f80e203a9bda4b08c4623f8a1e4b2890e3819176398923e32b8196254514f2bc915d28dd10e44589960a692f2439903e4118f7e4f5925e19acdc64458052011866a426919e06d8816006826e86f4a0317881b50a6ca364b8829a1c28a3644592ca265978a32b910e8648a0240f919e6f68722830819648f49ef0af8af243881521dea11d0a6ca364b2911627b899628d870a0a68dfa2c2884e2438aee44390e6410a1824b691720af915d27bca364b8429b44d9372265918a0af90e241084f227b829a4cc49ef213820e08589ee4d8510740f9071) (ReplayFast.packedGroup 5 0x3478d126db896a32088660109e664309b61305ca026d18d2621dca026d19a1601a9b6a2e283ea0d88f2e40b8c1621d9a5a0719a9e3598bce2f591926cb4c176da9a1601a83ea0d88f2e40b8b8a3059b6641f91a5305da1601a83ea0d88f2e40b8b8a2809b460db81e20759a5a6a785126db9b96305519310297a141fca023459b45305db2e10297a22f38c15280da1628081ea6d94a0368585fe280907e6da8d0e68585fe280907e07491926a74a0368583e217f836e0d581d26a78a0214a91a23419191280da160749a9e2809b6a34391936da9a164649b75280c3e201a83620749a9e3cb902e2e28a0146acbd630551a72779b75468c36e1238356696852a341a1966dd507f0db835621d907e14a4a033058bd62f49b2e2809b75466c5e26dd519301a83e20d88f1e3dc8f1a81d836e12390aa29d9b2e6d685da42f50ab1549b9d41fc9b622788ae42a4d6726d8c16004889e22b9b7e5f59b610d8c36e1238361303c53a16f85ae6dda1de6cb487726d88752e6e1126b4436f3599b522e68d5a0db8ace26d8ab238e8d0a3488d1e6dd9b666da8bd237586726d3a1fe823907e303889e22990ab21c9b612e6db7e2e68e326d48d671b084d205c9a592e6db7e1b091921a49b51272c29e6b4436f6d191a20db9b7e38c89ca6db436f6d186c212f84c26969b6e0db83c60f983ca0f89b6a6cb9a160d28bee6baa226270919a1b485f10dbd0aa2e691a20db8f2682389b61949b6219c868e6d39ac635189ce35951a36d484ba1b0519b26f89ba2e89c2942ac9b602180766d88652696487722788ae21d9b610a5c2966b449c302289ba270812a42a429726d89c20a58239465d1926c884b26c1519313584a26db51731259d7912dd17212d9d2212c9d4512dc4de12d9f4545cdd5a7d484ae7e35153454996d45bc0ee30291e906bc04601481ad327cc9e885516b29394e941eca5241e51670c383292cbcb2e71040ff2a180fe1ce515728f8e5e25a51538b799d920ac81e3a988291d6c75a2074a1702f8a167ed4167103816536fdd7e7ba84da7f4488336f8881453e2f2899514b0b39c1144ed13a49392463a0923d44ed23e016a0da4958e7e4914a0304a89620348a0140dcb7e2f4908240d8c15445ca4287d51072e5a09d43dce1a4df4cf32bb8cf1438ca5a4fb4d6b371a249219cb8e21945df1778d69276ca5a2764ccb2458cc9109cb9610950bf1069a051abc51a1ab4c7f0508c7d389ce26016504f185860a069500f)) (q (ReplayFast.packedGroup 4 0x438bea2279a5a0a585be16b9b766cb83d286542971cf81b508ac0420049b7e030807e26d80965e7889e2e680866da8b8a0109b460f983623cb822a40b9b2e277841646642271488e3214a411b02585f9004c36e123807e0219b6a2e2857a3cb902e0469b6208980126cb422b0219b6a2f583d201080963cb902e3c6a0760db835626d9b4682e9a9e08a887e227820108acb522ed89c214a40130219b6a2f583d20044227010809610580ca2728101080cb8a0f491a9046c36e123807e0219b6a2e2857a3ca811a3c98ed23c6a0760108356273886e109889e08a83c610d84166d19b2e2f5a0ba6a782965a7808a696815608982026d386721484297010841610d80860d58e4a6b44087010836e12389b611088de6d880862e7808e6b1874e1a49b7e273857a3ca811a3a8886e109889e08ac10e875827208a81568339a59023c04202382951d3c042110874e6d988ea272810d1d3c36e0d5a06e0db848e01089b62379b620218b9e15e8f2e3aa83561d3a18634785311d3db621239a9e0739a5a1449b6e246874e3449b75010da163059b6601081d66a7404368588762809b462d29b2e0f3806a0d88f1a81d8c0e3ca811a3059b662b38aca26f89ba26d8a26) (ReplayFast.packedGroup 3 0x6d480126c189b6696869619d869a6b19b4e6df82da021408f0dd86c1021d10602b9b6101fc9b62898a1202b88fd010cace2aca1a5004c0120239ac5004dad2080807e0219b6a2e280420a7801210d810e22782266cb83d22f5a0e60d84227010829e10d836e2b48a2e18ba2220cb86d20c84013010829e0809a9e0049b7e01f80866da836e0d59b4608983e602283623c6a07608a9b2e105883108acbd682e42030049b7e01f80866da80420db835608a9ad20a782966d183e60d88f2e40b822602289c25a7834a22782026cb4297010829e0db80c20219b6a1238a1210da15a))))) (ReplayFast.packedGroup 2 0x8715281fd01fc79e1b040432b38a29004c0126c1868a0049b061a5807e00480426c1407f6b180866d480126c18ad22b389b614686ae1949b6219d869a10a842e6d387666df9a166da807e44189ce22b9bb26404087))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,16172475043465),(2,26757124263),(3,114364),(4,55399466),(5,14315832778760),(6,34291150495),(7,23129511965),(8,5857004023020260356),(11,8142874722520726),(15,22858979853),(16,66968787),(18,16447085301389),(22,105667),(25,2165429058339360262),(27,22859012653),(28,15691170269837),(30,6838640511356036),(31,96812),(33,10700385030262823),(35,44386860),(38,4261783715721736),(44,203625),(47,20075359784997),(49,22588232324),(55,15832234676391),(63,8177095811617433),(67,26887663753),(68,8670227179323015),(69,31856088719),(70,31865277065),(71,3419217028459528),(73,7442553117661992971),(75,20149464254508),(82,923636670440193661446),(83,6621339170650644),(88,16448427742887),(89,32124522121),(91,31846634628),(92,88205),(93,45161095),(94,1173420042735280538865814),(103,3500961729889246852),(104,917894696594268122326148),(105,45121580),(107,26218151055),(108,10068167992557082),(110,58554545),(111,211743),(112,29975465615),(123,7572182309449),(125,44988410448),(126,9575657113664008),(130,49099411),(135,23128776333),(136,23123008137),(139,188199),(141,17279518606498),(143,7471606868771382),(150,7261737586039324),(153,25543392915),(154,6836922120737924),(157,9998211568384537),(158,5047129528343731725),(161,37587527688),(163,8670639495398041),(164,27020186634756),(166,19662099986958),(169,33619830459),(170,16995225774216),(177,19735533101081),(180,1588263041667183636),(183,19524392069132),(184,9998206727893516),(187,5118802502559740948),(188,32125832847),(190,19657937923086),(191,1749582213826227220),(192,19662099985422),(193,19662099983374),(194,8989152117343385),(196,11016497343630),(197,13078081646742),(198,32126883471),(199,14249539485336),(200,13078081645710),(205,34279888073),(206,17488088705088),(207,8953893373379096),(208,21318889915926),(214,23130348164),(215,21383173386774),(217,1921854294739407362602),(218,65383060),(220,33484295896),(222,23801450149),(223,15691170269828),(228,147229),(229,1659510221278818836),(230,10351220965264902),(231,1921456566119264700936),(232,44898948),(233,8389854532038313),(236,12530342776454),(237,15829952975015),(238,15828877659782),(239,15829951401606),(240,15829952974470),(252,5334200404125435912),(253,19662107328025),(254,1025689331325168799241),(276,23129511976),(277,8531072653024930),(278,13756801522240),(279,8948390297632296),(280,164639),(285,4511989757318362799),(286,12805221734026),(287,16105367754923),(288,16103756617354),(289,16105367230090),(290,16105367754378),(301,4258024827672092717),(313,27295045803),(315,16312200422059),(316,213789),(317,44911245),(320,31855302285),(321,219981),(325,8178677569393288),(327,8777776389260450),(333,16243075664012),(341,31325260429),(356,1015996246272198065690),(375,32128192679),(376,32122162831),(377,15970886049423),(381,576527182422131912791110798),(384,1626381770624710497321),(394,1024948944796731330063),(400,220001),(402,34291176167),(403,2092772301059929108),(404,31865277069),(405,21043475932690),(406,25146777261),(407,33618519735),(410,10281332988987913),(411,20080191621636),(416,174873),(423,7982882241049),(427,31853726349),(428,215893),(429,21311373730854),(430,7859057904404525),(432,88108),(441,32123213455),(442,65657052),(455,4087236378506265),(456,34290884255),(457,1071787896534285455880),(458,3810949247288091113011),(459,11052161512006698),(460,19662509981206),(461,11978432912010),(462,8177645703238280),(463,15971963998916),(464,28639590047),(466,10317281478887464),(468,65645244),(469,13081982624938),(470,16999395187870),(480,25146769567),(481,17548607307414),(482,151333),(483,211839),(502,19661701529113),(507,12806283623967),(508,19670828334618),(509,1750639125022396953),(511,55939732),(513,17556546614959),(522,8812473942105246),(524,11567326368388),(530,13940306100655626),(538,11406619797654020),(540,31865278661),(542,30654171780),(544,4457805617201508002),(549,8670227180917398),(557,2183160955518882316),(558,10105486972067342),(559,1533796807164049945),(560,13081841052814),(561,16309915047562),(562,4439755275993715350),(566,27835850382),(568,28494066265),(574,15970888681608),(576,8776879538801800),(577,19731230259248),(580,2713671484325405),(586,1016519721563463126084),(587,7659361836674353164),(588,11688643994617868),(590,12942929381004),(594,2165852236374354436),(595,11757088458443790),(596,11759150178276366),(597,34274623127),(598,4404043690497125026),(602,16383207118022),(603,14321487285390),(604,14321487273614),(605,16383207115918),(606,16383071587470),(612,109229),(624,14521590422153),(628,11970670340647492),(629,850138489812765391385),(630,23380213643801),(632,19662509993503),(633,896255139507936706077),(634,8742729321386152),(635,3418389581412889),(636,16797136160916),(638,1443936746961123854),(643,5781250957926957),(645,1381111266239533025348100),(652,4023835158358808101),(653,5119507910001701913),(654,1750392832935080982),(667,1317342344051175958),(669,10703685445507112),(671,109209),(675,1173419843942752261320854),(676,16311525660298),(677,8776878598490248),(681,23130348169),(682,7570346339377648666),(689,17140997254809),(698,1737170469836129591343),(708,17557083483823),(712,24202299093072),(713,181057),(714,8989020462875810),(715,47394348575),(716,25168269057070),(717,15691842407049),(718,8988677133927586),(719,215649430980113407581558491593241),(721,1750392832666121228),(722,31319215759),(726,20493313791503),(728,17556951106722),(729,9998692601051674),(730,16797136956052),(734,66972862),(745,61196988),(748,12942389049356),(751,32939018893),(752,16860072462989),(753,2051487104606995819654),(754,66940575),(761,8988883288425634),(762,11565310218886),(774,24202299088919),(775,24755145314344),(776,213845),(780,17144231342281),(789,49114783),(792,2310120247737564354731),(794,8354875116201114),(795,66974398),(798,17273598859435),(799,27291900075),(804,156453),(805,31858448013),(807,4367591989247302306),(814,8174891275718697),(815,4582213488742531647),(816,16243347257010),(818,31595798217),(819,125101),(826,4602202692574348450),(827,4602483407068946082),(828,6676138447385),(830,34279878319),(844,8809175004832915),(848,4602202692570930850),(852,33484826825),(853,17212950832818),(856,66974383),(858,17548074113195),(860,117436),(861,7572182285853),(866,17556937981593),(867,65653461),(879,2199420568770440624173),(892,1750498386051349014),(904,4169151857939541654),(905,66953411),(909,23128775306),(911,64084156),(915,8989155074335906),(918,13449173917031486),(920,34291182830),(921,34291182782),(922,34291178686),(923,34290130110),(924,5984022568731183116),(929,7009925527627107332),(930,164637),(931,2198555448270330287631),(932,7154040715702963204),(933,4602273061315110050),(934,19662509981209),(935,276136600307031751799606276),(937,34291178679),(938,208749),(939,219983),(940,221977),(941,7444245549811274778),(942,34156414561),(944,10033053950818824),(945,217873),(946,221969),(947,3806589403564044),(949,16797136145044),(952,11548800530551337),(953,2994939625224729),(954,19593791305776),(956,25146769038),(959,219933),(960,16661983364258),(964,215881),(965,8530454183520930),(967,201509),(968,19596876460564),(972,9998692604721684),(974,8989294401258658),(975,19252870132244),(976,6556823548625471),(977,215849),(978,2995146326817305),(979,17548070436506),(980,4295746193206367394),(981,4494186326662677666),(983,217901),(984,211759),(986,217903),(989,13081304183960),(990,8777913827689634),(991,215833),(992,14311925762056),(993,215863),(994,5439189171741),(995,10106032023692310),(996,4602343773656676002),(997,33476147362),(998,211771),(1000,32806893723),(1001,16448965138058),(1002,4257601499295926797),(1008,34288008379),(1009,2300843185038520583330),(1010,47270115401),(1011,4473854441315869),(1012,64083676),(1013,49343085),(1015,15828877659791),(1016,217929),(1018,2995972832768534),(1020,213837),(1022,217933),(1023,66944175),(1024,27835850399),(1026,217935),(1027,11842745355919),(1028,2995146319999510),(1029,9575656576012812),(1030,8741766838717096),(1033,7444104811786046486),(1034,4473854445772317),(1036,215929),(1037,3912969836582952),(1038,65382933),(1043,45113903),(1044,17556679805061),(1046,1895035234691074575),(1047,222017),(1048,8989020060222626),(1049,211767),(1050,61962395),(1051,23122482313),(1052,24202298039885),(1053,19664387989023),(1054,11970670339856969),(1056,25028816327212),(1058,6556823552086183),(1059,29584632341),(1060,15212555105970),(1061,10915890115400214),(1062,66940591),(1064,2994940296313369),(1065,1750498381620848652),(1066,20218437193225),(1067,4367909821395862690),(1069,3806589404092940),(1070,33616407228),(1071,31322889383),(1074,19596466991638),(1075,3418735993172502),(1076,17556412662946),(1078,19252876425753),(1079,66968766),(1080,11969020128410137),(1081,24202299088921),(1082,17552105896098),(1083,13483184410629134),(1085,17555203658922),(1086,1173121464749014554),(1087,66972910),(1088,8316454204688524),(1092,127532),(1093,8107689534115479),(1102,51207214),(1105,34274629791),(1106,8985096865277087),(1107,6204153852401709),(1108,34156379212),(1109,8989016565060799),(1113,50152079),(1114,3418735597346335),(1115,4265291910779433),(1116,2180107440857894114828),(1117,66972847),(1123,66972879),(1125,8318034482592301),(1138,19526681901594),(1145,1750392833345878064),(1146,4088545416614408),(1147,31327619716),(1148,64059501),(1149,12425591528131598),(1150,3100489519739412),(1151,34291146399),(1152,66936479),(1153,11758256690334734),(1154,4582389966818061454),(1156,8738252460667415),(1157,750631223548787279275781654),(1158,66967765),(1160,17555202859183),(1162,24262142864398),(1190,17488218487892),(1219,8316453928327717),(1220,16386963628201),(1256,19657938711054),(1261,31998186697),(1269,19257708261896),(1270,1681757540574412681229),(1271,4403621339513583778),(1272,38401764895),(1273,19254487044633),(1274,27836125838),(1277,17547939893415),(1290,1903624074043441050648),(1292,2183831177381321289),(1320,17488081879098),(1327,31998186126),(1337,1750498385116020253),(1338,3418941755776543),(1340,16386965462697),(1341,10915890115400217),(1342,1750392626776650774),(1346,34288004767),(1393,10915271640109599),(1394,3753621256284446765),(1397,8948388418834460),(1398,8986266843046050),(1399,11263473901919785),(1400,5849485163033),(1401,30654171789),(1402,31595798214),(1403,5984022775290934796),(1405,458919543002286356446746),(1406,17205151221402),(1407,17205419656858),(1408,4474127646628019743),(1413,65394876),(1414,33465325597),(1418,8949636802314815),(1422,6351137682297994766),(1442,1206513730503195102030862),(1443,34290105531),(1444,2180108357854895044646),(1445,34290103967),(1446,33469329055),(1448,2995144709913113),(1449,19252869607958),(1450,9575588394187278),(1451,21314999447078),(1452,3418323278641678),(1467,17067438797864),(1468,20218434833935),(1487,7642507659780),(1488,170781),(1489,4474265143097881),(1490,7425738431041672204),(1492,16448427479207),(1493,124599),(1495,1736990112672209195556),(1496,17005708940430),(1497,33618507925),(1499,121388),(1500,27694538381),(1501,7984500744212),(1502,6677218756628),(1504,47270113357),(1505,34291184366),(1506,66974446),(1507,16384951946382),(1510,32811104443),(1513,3811453721503374023194),(1514,17556680574114),(1515,9998691795745306),(1516,16383207118025),(1517,4259611841992947874),(1518,1750639675715886092),(1519,6677218491423),(1520,16309646347919),(1521,3912961640909321),(1522,31862131332),(1523,17281662946454),(1527,23129522737),(1528,14536653854227997),(1530,1206513730503194565161998),(1531,164633),(1648,4582918962890973772),(1664,34289608379),(1666,109243),(1667,12185801661065),(1668,17070924280404),(1670,4258024827678390317),(1671,12803062398519),(1674,13245351814262297),(1675,19662099986966),(1676,19670830431773),(1677,17205419667098),(1678,23376050819604),(1679,8949346196026908),(1681,27836125871),(1684,13766481484425),(1685,3898583485611839620),(1689,17479206497856),(1691,2180108711771348426797),(1692,11697508807116812),(1693,23395376773),(1694,5660817893910927901),(1695,32136582823),(1696,19662506835482),(1697,13766487773828),(1698,8987159255146146),(1699,9575653086346764),(1700,17555202871472),(1701,8671741968487078),(1702,2199384611858842474150),(1704,34287499452),(1705,16311526185131),(1706,11760318409382447),(1707,34288008375),(1708,4583130072620763672),(1709,4006810749039628455),(1710,11978432912006),(1711,14539262906878998),(1712,28506688188),(1714,17557085608657),(1715,17477327421480),(1717,34283288749),(1718,600791061880675568521138326),(1719,188265),(1721,6133923067232817),(1722,31320526473),(1723,15691170269833),(1724,16317833628297),(1725,12942929384076),(1726,8949350357302815),(1727,8953895520862760),(1728,1921998830070982023740),(1730,16867739141282),(1731,8989227818249374),(1734,17556532980894),(1735,17475315482708),(1737,14871242822297),(1738,34291150511),(1740,174865),(1742,11979644804746),(1744,17553177796269),(1746,9997661137811994),(1751,3609010519693884959),(1762,15829951401615),(1763,9997661808900634),(1764,28505897092),(1766,25550747299),(1770,9997661003594266),(1771,17552105897122),(1772,23101470237),(1773,1173118641306393655828),(1780,65386683),(1782,211791),(1785,19664381686806),(1793,19661164658205),(1803,6550898884237853),(1808,38401760799),(1812,2143575159334322085929),(1814,1921998826287517700668),(1821,66942647),(1824,38545963081),(1827,66942639),(1849,3392981442373903405),(1863,13245351814817880),(1868,23380216818244),(1874,47270111824),(1881,4185967232828887085),(1892,7261737586036800),(1919,159513),(1920,16103756617357),(1933,8989220839979170),(1945,8530729728574626),(1955,45172365),(1957,2143575159334315774473),(1958,10068167992557078),(1960,6625675338342925),(1969,34291184303),(1972,4185967233640484909),(1981,34290916539),(1988,4602378543027544226),(1990,4473986359383850527),(1999,4087238660207641),(2003,2253679091003568709677),(2005,30659676804),(2037,10280714513697284),(2038,8388132652801695),(2039,11687887676934156),(2040,23380216818196),(2041,2290824376312674841),(2042,13237654550507049),(2043,13764332950150),(2044,19662508932637),(2045,12804933321277),(2046,34290130107),(2048,25028545501227),(2049,8988394725660298),(2050,10915477798539807),(2051,1755833597797380152840),(2052,161565),(2055,25144679071),(2056,181021),(2057,4510297602473679514),(2058,174877),(2059,13081982624922),(2060,181077),(2061,17479206497888),(2063,19253279076884),(2065,7444245754626742810),(2066,26883437141),(2067,65394861),(2068,8736602387934743),(2069,203559),(2070,6678156423702),(2072,19598094147609),(2074,26486067365),(2075,12942929384612),(2076,20286903207980),(2077,199463),(2078,2111207811313576452),(2079,6626779440683053),(2080,2236315609435543001762),(2081,8316453904472613),(2082,1007260601101019797544),(2085,30657317508),(2086,12942929381516),(2088,7614145052117001),(2089,199475),(2090,64059565),(2091,19662099986969),(2093,10915891057019926),(2095,3392908998062397964),(2096,11759150178277902),(2097,12944407090330),(2098,11759152459979278),(2099,37033097),(2100,5173551107811849236),(2102,66974415),(2103,13246191481711704),(2104,3768428022059512854),(2106,7329706381972009),(2107,14179603651206),(2108,4602061611485199522),(2109,17006517660308),(2111,4258025584400882340),(2112,17554119163042),(2113,37558916),(2114,8988400770710690),(2115,16317309628629),(2116,12184992418948),(2117,7614145052117161),(2118,16448965138603),(2120,28664082475020),(2121,19318233638924),(2124,24979724813),(2125,3068228997557279244),(2126,3753619185691031564),(2127,12805221734031),(2129,61962405),(2130,10915273791532582),(2131,17556679805063),(2132,51206285),(2133,3392910653373043239),(2134,22588495497),(2135,17548610459295),(2137,61180553),(2138,2180937797416389269156),(2139,16105367754383),(2140,1995876162727504056454),(2141,14179603651209),(2142,55624285),(2143,31058927306),(2144,65383108),(2145,37558921),(2147,16386830994574),(2148,47270107673),(2150,14321487269511),(2156,1108699751950153960966),(2158,14178782052392),(2163,3392910798193971749),(2164,10351839440555526),(2165,26887657097),(2166,4582212389222514231),(2168,14183080960576),(2169,2003119425784651268),(2170,17477312729116),(2171,25096042334724),(2172,2273100658525699920039),(2176,7472843820673088),(2177,16034633436815),(2178,34290916542),(2179,127661),(2180,58554541),(2181,31733151405),(2182,8988401584932002),(2183,16035036089990),(2184,12530342776457),(2185,15828877659785),(2186,7259946441260559),(2187,12530342776463),(2188,16448428265639),(2189,34290888351),(2190,7859057902819373),(2191,17488078733358),(2192,66959533),(2193,8668437649640598),(2195,17555327115938),(2196,4261094912966170),(2197,1755833238796631825961),(2198,16036109831814),(2200,34156347420),(2202,8212343651896452),(2203,1050361396995831907029638),(2204,16448426692230),(2205,8988125892796066),(2206,24202297252425),(2207,34290890399),(2208,57767597),(2209,2143215012239865051183),(2210,17548748608671),(2211,13449173369910831),(2212,1173121465285885465),(2213,1750639675316133407),(2214,849723348854443881484),(2215,4404043685926361762),(2216,6885977045511994415),(2217,37031556),(2218,12874072009870),(2220,5660997938939976221),(2221,11263474168257053),(2223,31847160452),(2224,2291115287666719),(2225,2995146320525849),(2226,2995145783654937),(2228,34273575071),(2229,12185803234954),(2231,17471690283073),(2232,72237),(2234,23666966573),(2237,6626366317419021),(2239,33317476877)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29070,get4 s29070 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29070 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2985659c8e0641d87c206f8fae8ad86c2329879e3339e3635c8e4635e8ab62ce882a4c0d0fe418846e43d433b0ce92fe4c086ca67c53030ce928e4bfc3321e1528f4a3811d0cec11e026833a64c985a0af87761ea99f20c28af218592d7055a2990cec11e0ce923f3a094850cec11e0ce923e2f292d63a0992d4b5c23e368824604787b63a0830a4b58fae3ec906613c86c638083865fc972a18d81454b5ce824d2934e1dd87b68ad884257797f217f972a329879e333814635c8d5a35e8ef62ce903268a8d2d4aec8424ae8fb148fc11e0268e82615433b3a0923d047c09a513998660d8a72047964a4b5833a660830a71d94ea624433b0ce99894b5d44e592983663c87da06f903e660921786483090cece76660411f4b692d6026833a660830a0478e1e20283771e59e35047d44e2bc983666198f22f298920918da21f389a2864a05a33c89ee047903e653970206980e24198c4618d837648552d36d283927fc41472bf8e0249586c2051879e6bd52bb13c91ca0c24ec3380899e3b0529318b8ca6333a0de34b409b02692920ce809b480809a4a5c33a4a4d1a64a3ce7a1b299f5469d9f239f99f9026cce24a39c8e42691a602699f259d84820c289a22d4409b08f8e824d3934a59c992e1dd809a6c6a2c203980ea5ea85fe5ca931266951a746994854a3d44e660964a0c289a22d487a23ff526b1899e5d499c7762105263097a2a9495c2be1dd82e93a2ce8a0b752471df86c148fce7a67d423f08f98cd48cc916320522f6a3818e0be522b64081ee64852272248cfd487c0268a9520f0558afe24397e25d24adb2b58ada1d751c738086c1470cab62b58e41380c2be6ea4a9b31e9785222ca9a3808e9e095888a40951bb1888a0146ac2be5eb51a75228e8251351a31f39a7908fc23e62447f372087f1466ce7e59e519325e80591b2d19239f86c9464d98639d998941dc2421f09a2d2c9d85e80797f92b4cf7a2ad8aba85f851e2b48b75255e15e8a246cb6628e8267e430b0c299ce6718e7e658430b1b296620c299611b2d9c61b2895667246cb65899c688d98b21b29599255ce82658478725587851b2d192672907664487a62c986c941dd9c61b2907689f96612c9d9c641d96623a099ca2c987226124b276718e826728af24c693161c2946e2998a2a836a20e66699be5f4898e8ad8b262c85077671830a1b2ce7e673430b671830a3a099c90c2d19a51b931a4c58dae4688c6e836830a45d99be1b2984a41d98b1468d9c636b931a4c5978a8368a2a45d8cae66f999a612819a26388b9466d9c64c693163a099ca28a999a6718e826728dae090978a836917632b99be612819a26388ba7a651933a099c545cc196253452314891727b884de73d517313584da75d45237689efa1349fc9114e07e1488451452c2162e651071478e3d430ce2a6bf507f41f8e8239f986941fd86639e98613eace824ab4e5f6b3970938ace8239e97352e0ce2a0f283ce2e04dcf2af876512ecdce39784ba12f9d81397df4e7e54dcf7bb9ece1319d01125ce9688643670d984961288fa9125c4967b74d4b3978d4a3734d3334ca06e1b0504b328a1823de80aa35497c92e0dc4e1289c3514acb82375852940bd2a64a3899a4a4455f7db855e77450171018bee6e244970d984967b04fab7d884927e1496b214885625a805934cda1a34c8faa12584ca7ad4fab7b284b27a74d33686a0861359a6d127c49e1b046631988d313cad3be4f181ee4f04c7f4f6941525bc96a1b98ce631f896d3c9c11a23c4ed35ca95d253695e24f24ea32bd9079392d6e65ba96e207b96dd38ace2a7c084927c34e2b12e84a27bf4457339805a1154d6f329a0fd359c2b209090ca0b84d572668df1350cd420f683d66f54d436f083ee74644b76f19d0a0f79d55127c4b61278d421269171350c49e7da84c674e449f13284ce1279d2933dc54e7c04c8f38c8e2a3558f01180d3f61804a0f3238a0e78a84be7344c8f7848faa72d4c331879bf104fc47a84f813e0c449f32c089f1306c9a25c84c176d28c0f80890712f5cc261474b9b217899a5de4b6311986c1201ccf637088052d4c2422998df12cbcb422d5a0f12b4c6663554acb054901528acb622774a27864824248a42fb3af8ec606f904a30682f9141c1563bf850657b91c9284d5aa1dd9925280ceea2d9448358096261e996350b5c48231f847e0b58ae1277ca8236b8c31272c80a45241b704e81b526ec9ba1f187ca58249bb61187c259748e32e283ea7f548df12984ae6c4487f651999e39f99a121dc6d20ec486f35b8d55219d83a607981261594063d295211d3da122388a4e29694911a5ce163868d4283c45fb356871d15ecb2e152422b08a9c2106bc85201681ae3378979152caf23f2452b02e8bd6153a1b108ac22a7ca4527241a0ad109c56615d9f310dbc5220d8e07e1b0432f1499a1a1b0429771383de7e2422b0fa9e91068c80206842272e4a1ee3234203173a13d07fc4fa1b040af314812d) (ReplayFast.packedGroup 6 0x3298d722ad8f2a2ce93010aac8161e7811e0aa927649e9a8a3298d722ada27611a90f50aac3f204788161659c8e29381b22be832a3338ca66c68ce218b8d5a34b8d3625f8b225dd903e410820e06f8c220aa9ff274c88ea59a885e596459704783f2636967e0ac9ff23c184f2165993a1dd91ca674459704798da0fc967e7fc81be3eb8f0e3da8f0a3e187ba4da936620581b21e4864e2019862219883e206936a4d9838657186b6366863e7fe8cae165858e066844a679a0c633a8caa41a486761888ba636480719388066d08c9d205c11e0fc86c21df886620588a20ac89ca30398b9272c11e06c83f21b0877e219881622882b21209ff23c181be13c8fae6e3930a1c0971d228d66a3d39635205c3f204788161b048671b0877e04783f22198a4e228927649e96260ac879619398ba35c8b3a0578c167fe8b466318a3e418897e57a48a31b09c8e04783f222882b27fc87ba3c181be13c8fae6e3a2b661448a31df811e1e5966a057832a2ec486704783f2205d8da59f82b27fc8f0613c9b8e674464f35e9a010fcc1b20478afa4808b7a12389ca29388661e78ca63339ad635c8d5a35e8ab620587024fd83f21dd982264689a20558b2241090563088eca41e81f264281960cd99290fcc11e2288a4e2be90122ca82be193821a303932662e932a5c78b3a0e195de7cc91e68a69f2e3ed8c520788f4608983f1404d8226148f4f0af8c0f26881562d1486720287926e683770dd886643749cb2de920206c811e2be93664da98da61887b6272993a18382be1dd92d667449cb1e7880a4c689ca5a3846e1998dc26c2a29d2ded2020478afa1b0877e2de9146228827e30382be8bfa299303c11e228877e2cacb2a6464b7b1b0877e636986245187b6181993a0af8a0122ed5de206460f618860e20648a34cd987e1ed9821206c7025cc48171c0861618996bd09fc616188975906cc11e205881a52493ae0ac827e371909a46390fe502948232b947606c819a26888b909fc11e20688164eb949209f85fe271874e50787ba7fc81be3eb88a24999439228dc8e50294ea51d481b205827e04789c61d388a204792122068482578901258d481b0479c8e06b879620696267c695e1206c11e8b2869e46d8d5a8938e3d205c27e17f811e4bf8816206949250e941e1dd87a651d8b2b26891e5205cdc62058e662b783323d3481b047827e4bf934a48085fe271874e2be93521e8881a61f82be1dd89d662e91e6247a299206c216271874e091869e80f90123568f7e6088cce48f427f0478afa206827e52493ae0ac8b7a371909a502918e51d94822ca890e57d4b7b047827e20693ae52489c61d3941e81487ba37c94762cad12a44b89862669482576946509fc81a04789c61d3827e228cdc671d88a22de87a25789636463827659b8c0e59a48a364ea2c659f427f206811e485827e12095e24d3962509fc81a0478e1e72381ae09f87a257891b6589869e1e58d5a35c8e3e2ca8f9109fc11e4858b064848216271874e26c8e662878a3e366827e1a090ce3b68712216897e409a116228965a8b298a9485d33a636481b04789c61d38afa206949244b912a2f29202507940a485880a50e877651d934643f97aa34d897e2c8904241584f2417814657793cd4d1c11e50e87760af912a44b9492271874e3378cc633494826c28c164d0ccce1b05217381811e44a912e52489c61d39e3643783764d0879e337943a1b094820af8c1651d481b4d187a2202881a205811e4d2934e61f98160af877609d871e13c8d5a3ec8cce485534f04782464d39012433918e33792ae4ac897e7c453472f293464d4c11e4d289c61d38e064378cde016934e49d987e6319e360af877662e879e30586c14d3c11e0919012433992a26199194d2d93a3d298d94d1ce1e0b38fc257f8cde016837738783754d0d12a44b876e78d533b8b2967d1a0cafa5a9868243853371ea87a660544ff13f9aa54c8ddf679c89ce7a1531b1e4a2893a3ddd63a39f453f0c80a3f048c35a5880a29088c11dac80a0b38769483c98a4835317022a1d605a411f1c2811d4c4c16a14c4f2b41a95f9047c11e1bc8e4906bc85606b4e4b4c48dae6c6411f88d811e31fc77e8839619219ccde016411f4c48d6231ba0da5e28d8688387a232b89de1c1801e0478afa2198f2a18691e62108fae3ec8f6213c8e4a4958e02500844e163838631f4e4b50a942d219d43651c9ae60af815e8a6411f8128866392931618688423ec84f2308827604798754c5d6d25b281ee5b34e4b085a03e0918f7e4048fb6392930b1868841219e04a27188664c296d661e88be629530b08582464c290125ba53137bd8cde0168e1e36b87963619bd235c8abe57e8f914c2e03e5fb95dd4c1e16a0cb528f2179d6d48fcfb6485e2b61b050cb09082b20858afa43282e50cec90e06697ea2819689047cafa503987221790e1026c09a047833a48f948a616967641d81be40f921667c523f047923e0ce811e026928e3a0934e)) (q (ReplayFast.packedGroup 6 0x5ca47cb69ea01238046b32c297a5195c2de13c8fb28ad411f2198e7e047460f2af8fa1081c99645c411f0478776195993a18398620818c5659f86ee5a89491081c6561839862185811e1dd993a384877e5ff93664da876e2198afa63682065248ca61c097323338e466748d5a2ad902a679865a27999b1196c9aa332a17e6c2460f195811e1dd993a1df97fe19698da807967e7fc8f0a3e182522198da637d84661db86be18fa0c60c7cabe8a0411f2198e7e04742770ac82be58d411f1838656219811e59f87ca42886b1047c11e195860e315993a0c7907e09d86b31bb94910c7c656219860e315993a1bb8656524831e7f999e624399d109dc8661ec8dfa0af865609d871e3bb8d5a3e68cce69e97fd183c86639f886619598da1ef811e2be8896183967e209832a0e49e6e1e797fd183c866195889664e8dfa0af98da081949204787be09788be329879e41a86b241f882218383227df86365cca22e89546b33338d5a2198b0e1958afa26c99d24728eee3bd8eb61ac890e41e99e640099b122fc2be19587be2be91ba5ff489719598da2198206524811e1ef8afa1e58e126748912055967e09789c622f8cce329907e3568e461858fce2ac8ab667987025cc95de0e18fae3ec906630886b641e863e66c90924ed8a863358d4a22549c75ff81721889cbe75a9d460c3880218e9c9e41f81966798a5267489c666c9ac24a34867195811e2be99fe29388662b487761df99426018c56196968661a82b26a081be40f8b2226899d92b4c11e19599fe2b488660478656315968643286ee5264867047865667f8a4e2be98e2219876e1dd877e65098063298e1220f8e4638f91522ad8d5a05589a22c897ba40f904205f81be3089ff241e968666ea01e4fa986a06599ed219c65604799fe2198ad365082be30399d9294ca866c94867195811e63899fe219949a294968624499d9294ca4e195811e2be915205589a22c8905641787025ce862657797ba61a89d705f9261219c11e19599fe0858ad267646571c28655206cd1a3498535195c866047881a19589d639f94363279471275c11e219881a19586f22ca4657275943e0af87762ec8655206c866047881a2948eea1bc89c61f2a20e1c1801e1df8e7e5068ed23b6dff2118c4624c24a53047886620697461bc811e219881a39f8206588481b20693b25258a521bc9421294ca4e0ac91321ee9ff20948f0637ca20e1c184f22949b8e007481b20686f23b6481b1bc91be2064b2b39f8b293bace7e4ea4edf3c08e3d3b6e2ca49f8819241c2162414df71ef87ca58848671c28865279d07a6cc89e5378c7be1ec9879357c4562159fda0164ceb1369cbd32ac6361b04be318986165ae4a5b63797360e19865081cf4a08149e726780ee07e468330f873d0d0dfbe7b783d27c942072c38a5a26c869e09190da36987be1a08eda3b78f7e40988462e590661e38c2282d834208186bd219c11e2798be239f886651c8be250d8c9f1ec87760af8afa88387064fc8b664f24be3219943e52582be1dd8bb3361947a2ec8db6354946a266a20e2d1815e4fe4bb351e87760af8afa50887a62dee20e1c193fa4f48b670578b65219c86639f89d721986f24448a5a2be877e2de82be3d289d662f885a2178c1662b8b3e6324b7b08598822b4991d219c8661bc8b292d9c61a8a64b3f30f8a821cf4b2b88387067fd801e2ca987a5b587b209d861a3ba4b2b4368f4a1ef8f7e2ca96e9219d93e0af87763d2871e6378d5a36d8d521be8865279c11e2798b3e39f912244989c6361a20e1e582a61c193f251c8d7238f93ca1df8c9a3c0861a3de83723548a225189ac2205885e18e9f812cfc11e27982ce3848d868838c561e5870638f8d7257e801e3268e7e1df82162cf815e0b78ef63df86b24369a3a49c8f566294b3f1df98b65c690da1ef8f7e2cacfb64c24ad309190da1a090ce3b7891e8484aab3788e3d279c2ce38489c6361a20e31587961c18d7238f95fa0078c9a1df881a44d947a3de815e3549ac26ac817275b481b8838d861c1801e1df879638f8c9a3218d726f48afa0858a5a20689e62c8897e294815e42d82de3bd8f7e43692822b498c9294c97e361879638f8c9a35c9bd24cc8f7a2b48d5267049e7085877e410904613c8f7e0b790da05798bd206d37267598de3de881a35499b51f1c7c61ec981d272d8021869735081cbe208146571959495241d5e220d82b22be82e63bd8f7e3cf42a738482a5195d6828b1993d037ca4600b80dd081cd462968b0e2be89b22cf8d5e37d90b2396a0a631686560818aa922fc2ce200a02522ec1aa49848a32038f75219d93e52599b622f9735206c2463fa48170b388020c5480730d906106cc79a82a411f06c86ee047459718185910fcccde52f43930ac9ff20e48b650b4dff21ee89050aaca520b4411f04783f220585962938e061e782aa1e4881e201927649e9e35201ce0639a879e06b9e3633791b64929326279933d1e4c64e1e78e0606b9ad6) (ReplayFast.packedGroup 6 0x1d09bad09fc07e29f827e394802204791a509fc07e29f802209f807e047967667e830a0ac86ee6349ff23c184f26e397f60e4dc8e1e4427f09f8e7e0cfc02201f811e29f99f109fc07e008811e09f82ff0b382bb387880a57f837509fca7e67e407f008807e0cf82ba39f802209f8506047809a59f993a3a68f0613c8d9633386790aec50609f807e047802202699fe5a1994209087ae1dd8b520bf820e1ff99ba26699d909fc07e008833e0478022026807e6828d9633386c21df827e2bc8e7e65082ba41f86061ea82be1df80228a6815e67642bb67682be2998af23808c1613c99ee4109002439899a66e427f008807e67f811e0269a0a64e87b20af8d9633386c21df815218880228a68afe67441af2d38b6e357407f0478022026807e09f909a06b82ba44a84fd0aec11e008809a09f807e42681ae71d839237182ba2bc8e0639987a213f91b60e5820e14944ff37190fe3818d8e2f9865e2ce427f2f2807f0ae811e008809a01f853a09f832606b8e063638506207a10213f9129141c11e0088483682809909fc02201f82ba14e83324bf827e13f912e12044ff04780220268e061d4921a1e784fe1b0a2ea14186978938d2238945074ab932626889ed09fc53a0478022026850609f44830478022026912a43a83921208af2008943a0afa29a1e786c20579475149c0324868d961ff97ca27c45073299219120c7a21ed927a49d9bad0e4c0221db87764ab90e901fc2ba2bc811e008809a141807e120852606b924a60596126eb90ea0e4881e1e686c1149ce06047802202685261db8751149d17636e8dc22878e0604780220269c8e09d8d8e149941e43e93ad149c11e008809a1498865120c4821a59c8e06b46971e8869501fc2ba141811e008809a1e18826480924a49390ea1dd82be2bc8a0201f48274809335141c2ba0478022026883a20f882614187166c68a1e3708dba21a941e4eb891251d486b3818d8e2c08af2219908e0e5486746d8f15141c8260478022026886672392ae4ac8505219da0a608482704780220269202492924e09f879e43a47870cc878648098211a5cffe4929bad0aec0220ae967e524811e02688261a5909a618907606f8fae1f08842008811e0268696426986237193664da86065ff8b023818ca643f8be638e469700898da0ae967e7fc81be3eb87ba047809a4d9936a1a5853a8ad97fe219881e6eb4867008811e02693664da879a43a482700893664da876e43a469700882ba4d9936a047809a6189c8e141db1a5ea92190aecbca00882ba64e8776636920261887b64d9936a047809a14188423ec84f243a879e19ed1c667445070089202618811e02686060b7c9921b042bb00893664da811e026880a6eb42b7214885646442871a58ced08fcd820da8b023f48e124128e39008c02208f86f229f83260daa20e1c19a0a392801e209962a1df868e79b423f04780221bca20e1c1801e0a1830a392919a0ac9b8e3bb81be7fc823d0a1c77e59c98ce5ca87ba3b641431728cfd008c11e008814239f82862ca836a1bc820e378987a1dd82b90a1c7be0a182b61dd836a08382bb1c1a20e1b097de0548e8a21042b70da92a619e42871ef992e0af877688387065fc97de28082332bf8309068c67a0da4143008811e1c2811205083321e08e7e6334143044833239f81426158c7e185948609187be2108fae419909621941431ef880280797f21df879679b40ab0b3880257f81a1008c11e00880aa29f814222f8a79050c8be050993d02ac0aa0c2828667d40ab1c280aa2bc830a055823249584f24108fca864945e447911a28a42334a889c502acc6e1e8992e02a82be1dd92b902ac6161c89855008c11e0b3802238480aa1db95fa3e540ab08c836a2c789b638482ce2c08ae2242a182216820e02a81567f797420b740ab1d0a27e4cb80a908cc74289f936e02a40d7035896606d418b06596b1008e27e008877e88397f9008e27e0c299f6008969a635402326881562bfa27e4d5935e08c948e2c9985e18587b6210a29a3ec8fba3ef8aa20ae82b613c8ff23b1864214189360b781f23f28b8e020886a06280212c9c53a22e92622c999e205f86225ac42332bfa27e08c41131d081112cac6f208f465705786552b4ca064814a7b0da820e2bc86f229e82be1dd8f323bd8f7e2b487a62ca8b7a51e4b2b299a03d2b4c36a49f867929ec36a4ad867b1a38f950a1d9360a1870a52342870a198d636d8af2361a20e35486c266b8e02266a0610a1c7760af8af21e9a20e1c186c22d9972d08cd35a4a68c561e58d861c198d635c8e3e5cb8c9a2798f7a35499ad050d9d62bf836a0838f3213c8fb23bd8f7e3bb90661dd94961bc98de80f87a65ab88420a183d61c19735044ce120b3879657e80ab2c78b020b389b63848ae20daa18202a8d8229e87965e682325f28c6a8438f7a044805e050867a83149e726687f5271e0da5e28cae4a78a2a48a48bf3818b0236097660da489761398b60e19719219c706))) (q (q (ReplayFast.packedGroup 6 0x3df838e61e8e0262d438f381801e01f8a7209c80223688246436a03e1af809a083863e2c08d8e36587fe27c8fd2213887a00c84950cfc1461b0807e39e8e820aec65e64fa2b63ec84f238099d509fc14600782720088796682809a085895641f81461b0877e01f8e7a3a098de1ed86568b7414b0cf9865051c7c6007827200881462418149051c1465d5879e0ae807e46b8e7a5a08d72381827d0c7de8215a9e450b4c33e5a042bb1f181463158bca007827201f802239e8cce64f8d5a36587760af871e026427f1e18ea5051c07e3a0801e051833e0af877609c802209f98de329921a33385fa026427f007814609c80223d2814b2648099051c01e01f82720088e8239e8146381879e1d4809a2418cce356869e61e8a2a588414701f8e7a3a0801e09c802264f98de06ca2823568b021a78099007c7c601f8e7a051807e007827e0b4876e1dd9ff664f8a7e64b8a5605282ba1bb98790aec07e3689ff23c290323389291052c2b2052981e1859a820638f0e3b1831e371918e0ae431f4aa92a620787310b4c1461bb827e00781460e382d20c787ae61e438f189838e24487025c6438f1c096d50c7c14629f82b20b4838d09fc01e052814658c827e0c786ee588431f0af8776052832a05187a629f96722be91ba57c879e1c095d218b926909fc14a58c87760ca814658386161bb963258387aa2079e6e79887021e78639007c1461bb801e1e5867a1a2877e7238e1201f98de80d9afa600827e119863e0c787651a2dc8e01f8a02637467b052862a00746738a086c118adc8e5a0401f05186ee051814a18a877e1c0801e19c8792619467301f86720ac9a823c28f861e4973680298dd19cc7925a0462b0518702052832a0518be21e59e5e18e86ee32987961e481b2885882e19f9091052c07e39e81490e6dc4e0719dd5052c7c6051814a0e692021bb8622054877e12398de6c78afa18a993e0af87a646e462b0b392622008e121e5876216889f90e6c7c605281460e686c21bb920201f936e4dc993e80d87760af8ca61e78cce6c78d723568d7a295a0823008dda28b90c50e6e01e1b0414b1f181490b2c2ca0c8422f0e6822e32d417b1e987b6607414b18a814a051870205186ee01f848e18e86221df814600881520978b1e38193f605c9a627519d0a72d868e1a486721a2829e7299d627509ce26f18dd619e83ce7559d4e47791da1928baa05e901a23597aa3a58d35225c48e451462b052814618a865e64f986601fa2b63ec84f2380a2dd18ac70261986061df848e18e81521e589f9052c7c605186ee05242bb64996aa645414b0ae8146296814a61e98121dd82be1ea861629f838f62d82324b5414b1b0870229fa24233382322ad814a607984e2f887760af87a64b5414b356814a1dd96ea64b991629e838618a8fda2848c220cd8ea2641414b18587b62108fae3ec8fb641984f230890323c4807e1ed8da20e38d5a08c8a7a0af92563cc91ca225931e5c6830a5ab82120524a7b01f92aa4a996ea64b99160e18ee218a99061969925052cafa3689fea2748dda2e181491adc3861ad4a5b01f986664f865e18587760af88423ec8a2f13c91ca8b742bb05186c228a82ce0ae807e06ca2822ad8b028b799f61c08d5a61993724db807e38a8a5a18a99ea196916e66d462b18587b601f8da206596aa18a8ebe2819abd28ad8de49b8375051c07e39e87c628a814652593f24ea877e0ac8a2e426941a4b4947128bca2a4ea8e060ac81464fc8a7a5018dc671d8ea618187c2463943632b947e113859128ac07e39e8ae228b438f0e38a2928bc7c628b8b265259202506943650187a68ad8fb213c8e0251c4a2f1f18a2d2c9c1461b04ae31f18bca5254a7b05193f250694064ea877e18182d1051c07e39e807e29e8ae22c98e82381912244994360518ea63348cc66c28ccd051c776008941a7fca2c23c185fe13c871205194712c9c07e3a094952b8c7c629e82f60e4949529ec07e3a094964ea8a7a01f8e8250d87762f2941a36892025018ca63819122008879e42e8cce35c94721d38d5a35e87862b88d2e3008dda43190d613c905e05195de4f24ae318d871129ec07e3a093aa28bd2fe5254a2b09586c508ccafa08c4a03244a2dd27fdb0a3c08e3927ec17275143772028375271c1965aa494b2bba295020c082252467b020867926dca2e445496726297e106bc85206b40d717580d51dace1e1da48e301a88e121bcdaa21b486b2be90e1219c0a247b482726a8cc91f1ce8201f402337480211e1ccd23318cde0168b751d0d78a3318cd2836805a14747333819e350fec3de0fe462b26289f9153c54e18a467b2e5a079197c7c632f45272e29059141c0e27a5433f39e807d09fc2523e39ff109acdba6c3411f3c88f3102ac26a02a407f0cf827e008811e2bc807e64c830a1dd82be05589a247286ca3bb8efa13c81be3b190423f28b2266a89fe1cc9676480985a185818a07c99de05f83f101fca7e01f43970b38e1e20295fe) (ReplayFast.packedGroup 6 0x57048d756e8e7a56f48a30d1834e0cb487b53794ca3a094d9214c1ee56b483b79f9e722469e7520cc34e31d910520bc32e31d93051dfe0ce0e843e7077877d0f2c3e60f283da7b843e77a483e67ca47ff41fa23d1f5dfbe7c99fae2e180651f1ca821a68371058cd6a05845431509dd214f9dc1150c54233d41df07a81de75c467b19e9c660769bdd157c55e76a47bf5be97025bd970a50c96fd050cc762fc81411eec09220c47b756895723a0959d1eaceba4dc92e239e936908bcbde08b478b2049aad1a2c13a1a2477f6f281e6005452f1df9bca0729bdd127c52e127477f07481de727412f851812d0fbc3ee0f59f291c7c8ae40d45c32868ded157c1d26fd44ff2fb8dea13f45472fb89b61b686f26b643e315785461509ded04bc12e0f183e2170877e7c3a1567e28d3623a871e043477f17080ca14d808a0f8812e0f181021c7c29e79745c30f89c4e0f89f920cb9ebe04b83ce7c383ea7e285c27df8e560f19b862fb89b66e0853604c8d3605a802689686da6ab88ca03b9595130c10e130877d0f8c32e14d813283383e1195c0ca0228655130c29e87343e304b84c27ba83e271c466b19a9c0a0fb9ee119ac3e60f89c69130c4c219a871e702466b14d8d2e04b83a20f1832e04c83e21709c5e395883a05a8bee009a25a0ee909a56144c304b83a20f1832e8818d2d0e8d75e0f883ca708412f14d866a04b9c4e0d6c08a0e8832d04bc66a0cb853604c812e8339c7104bc66a0cb853604c835a123816a018808a0289c0a71b8a163148b9204b435b1b0835a0229c0a1309c6d1dfc29e78545c317090bd1ddc9c268846a77c886a67c746a321491911a2c5c66ce466b34b853619a8d3519ec1ea0749de119ac67a05c80b6219832e12380867af9f9201a8a163c6a0765bca1d2775857e7df868a797408712386a2021866a0749ded19ad0aa3cd8f1e19a871f0749db91a8dfd27b990aa01a878a285408712380867b69eea2e38c5281c90a9021c48e0cb806a2858f1a3c7a0763dc90aa0219faa1a29e811a4c6927a4467b19e81711a4df0e1309f2d19ec67a1a486a27c381d277046a312388660cb86a214e85c21c79ebe7b99eda7ba9ed63148b8e20ea0891c7c71e0749f8e1cdd7c67e4471f7779dd677b9dda1a9c0be3248a751a8c32e2fb83ba00983a11a4c48e0cba2067c39e927cb9f3219a8f1e3dc8a767c79e3a1a2c5ce04c830e1cd467b123841a7a49f2e5f19f31031c08a03142d76a98e120b545f71698c7610fc4ea780441f10f8bee166a22501ecba20d385020329aea107808a325807a17d441f107a20518ac0ca10786290bccbf231d89620c682f271d8cfd197c29e0cc4657031810a23388e62f1462b022a269189cbba1438b35185cbb657945fb4de80ea53344ff377a1f1120d63e6d79959119d89660e83865c1438f659998221799510abd5160ab954d020cd4602043830e09a3e55a87be54b438355395861f595310cfc19655d42f70cf82f654487a6543433f55395161f395310bdc7aa1ed952d0b4d44203b93b90aec2ba063a2290aed64606596050abc44e069427f7289cc62739cd5083c6a61a88ed505edcbe12f9e15052de7e33a9e15051c386742411f7ba9d7e1299f6d01fdea272f402303a80e65bd401f05192461f1801e05282420ac8146008807e3818dc61b08e661e8881268b8f0606f84f23eb9b8e8ad984d01fc14a0ac8146007807e39e86c2047993e3a6827e3c1411f007814a0908179008c01e09c814a008811e241809a0ab820e36582ba49b83810aec14a0479ff21ee8f0a3df8f860e3420f2c08e06007827205282f60c9807e29c8f4220791fa79b8e66083869283d42af0078272008814a2418481047c01e052824201f8e7a05e811e0cf9865052c7c60ae8e060ab9b2a05291ae0ae82ae007827200896220b496323d2809a365838338191763638a1e3708dba25642d305282ba394862a0ab42bb1f1814a0b442af1f182ba0528146007807e09c802257c91b246b960e1df8e7a5a09c7613f963202696661ea82ad0aec14a051801e01f82720088e821b0960e588877e0cf87b6682809a59982af0858655052c146007827201f80220528e8239e86c21df82ba09b880e2288abe0ab8ade006936e4dc9756119809a1c78d5a3f48e420e089fd119d75636587523638fd22dd838337283aa89142bb0529202047c1461b0807e39e8e820078a7209c802280d936e4dc98de091817a64f82be3d287a60268b0236582ba18ca2de2bf8e020478eee3bd820e4198f7e2da8ed61af86c64f58a1e18f838203886aa1118c2e30e8c8e08d86e90aec1461b0877e01f8e7a3a089ca2108fb209fc4f26e3a2dd05ec07e00881461b0877e39e801e09c9a0a026a2de08596a6057a125052c14601f80223a08e7a1b0814a3158bca0ae907d052c1461b0807e3a0827e0cf981e05298120af817a6139b8e3bb8ef64198f7e0e3433f05186c201f8e820cf846605e87aa61e44678ad8fae3ec8fb641984f2)) (q (ReplayFast.packedGroup 6 0xf1816a02187367af40af03180a205c848e0cb8c4230e812e00788a20f19c4e71b9a226899c0a0f680ae34d8c7617580d66fd83320ca828e0c3a00e44e90621ff40af2e48d0e2199c7271880ae02f43db6f7867a15383d9148c55e79740a30289f2e03186361b08ada1088a1110ec50a38d40a3031863218d8ada2b880a275e843a1b989221b0815a054951d10eddea75e84360719c6d028c0c618d8ae22b6843a10880a1136c54271740a31b986c20f18dbe10d80a110ecada031843a10886361b086320f1852210d84da1608d161df45832cb80ba2de8dbe1608c5208b806639489b52b8cada031842214c4adb0318aab18d817126dcdd21ff443b10e80c5248cada4599e7d1dfc77e75c81c6778477f07881d672745434599bf5028c4da02d80a22b88b29136dc0a1369bc90d6c5422ba42930d68535031d616031812e228877e0a4892238f467f19f8cc1248c01e47590d22cd42930a480c634b42932aa8291246d0fe2cd457f38f83d735e87850a4c0c61df83d501adee601a8d367f4886642a9fb63cd8b9e0a440a33148e5615f822d021c53602880850f6cd0e71c43d7228812e00791d62cd8ba643a8e0684096fa5c0864a31295da5bf8b3600797063038f8a0af95ce20296ed0a5c2960f683d671a477f85180c614d832e04c891a1df9f0d246c0c614d832e04ca0ce22ac3a226d9ebd21ec28e0cc47bf2ce9e391edcb7e74340c738f869a38f87be0d380c61ed88aa3818742391887a2b98b0200797065c297025be8a6217f89a205381560869d7a7439cea75c97ba2e4a1e63459d7d22acbc21edc7be0318b962468e0643f90de3918ea61678ab61ed801e248915622a995e622982e65983862659f251edcb960d38e3e1d087b624888ab22a8d292e5cd1204d491b24689222e5491b031891a248cd2604d491b241801e34a8baa22ac91a85988aa5a48bc60f39ee62489ce92f1dc6e2489bc90c8c25e0c84bc338f8bb73618b352ead96e6598e7665a4b3b79e83de6fd47bf031856785185310fed78a16e8c6d031c0c613a8171031c0c62f08e3d031cb8e0fe8d163448cae18e80c63898cc63378cd21599106013803205a45673899ad638f8b023568bbe159808a05a804e6c2456708a88fa21e801e1ef40c758580c50aeca82240873a489413708a865e2da40c72e383fa34489062cd87fe41a801e08a808a0319316861816a159a28600e81360f4a1124fa9dc20c482b9224d83a00795210fecb3a2e3863a2ea8d265e2848e38f8d822ef83fa0228a7a05a889204d8bb33838c812eacb3a2e5caaa34a4b3b2e3863a2e58d2a2ce8e3e2ea89aa0168d922ec4bab1239ad638f8b022ef93160fe4b3b1ff8b3a2cd4b9718e8d2625a8b962ea8c362ecdad638190fe2ad8c82418905201381692ead0fe2e989e92e5c5621ff4b8f18b81712e1cbf25d483ba00e9c763e94b5b0229a8522acb5a71948a722988a92d6dede0f39f252b7dc666f281ce6f74adb7f49f2e15f9fa5238c8e27f39de61619fa122ccade71c471f034a0ed0fec22a1c783fa7ed9fba5f19c610fec22a02f8b9e3cb8eaa2d688b27f288ae0fe48b3296a0027db48ab22c9c61229c8a622a9c69177cbf231d85a634583c688c83ba17786ce00e8fa671d8ada8668cfd27ec9fa2df81ce77983d276e4b7f73a83d275d4b7b2df8b8a7b94a972a59fc92dade1678e83d279e45677a99e921599db915bc58615b9f6d2d9df6615c9fa12d6dc6e71c908271a471f7b99eea7b89c0a1c79ed92d4d6b65b08e7e5ae489338f8d7e0ad842622492524908e7e48e4ac32b08ace683a22288980ca04282622398e212cec22a29e8425224c8924414b374308e5d280ca02743491f75f9d0e15a9d29158c4260c7c562459831d246c91a7f0891e75e48e323883ea71c9bde1619c5d238deea76e85867b5446f42283b20ed846e7fe8b42853422b23882292cbddea72784da76e4b2b7b59fa6285c4da75a45832808a161369fd21609de92c9ce627fe8c792b8d1660524a9b7bd8a990efc78a16a8b2e0ef4a977b884aa7d948e32a583d20f79c090fedfd27f29ee67da9c6e7cb8b8a0fe474b2e283ea1d288e12b7dc3a2d69bdd2a5dee271a83ce7ca4a737ec9c620f79f210c7c31e78e45632a58a727cc85627db4a977d69faa15a9f1d010c0422c69aae39b8a1e6ad4a7b69489aa85d4a7788b950a8b54a7315f85727c04a5b3148c8a4208b927b84a2f25e8a9626b48933de8bfe2248a2b22689ad247c91e7ed4a177ba858276e4a1374384da7a44a0375f8582727453314c910127edd0e0739dc1246db02248891a75b49f32d28bee8899dea0759c6d272df2670881d677044271099f327c085767704427272842615a9ded272df6e1609dd1270c32679749b70f39c4d0e6c39a75149930759dd5258c132833844504bce3e361812d256e1ea5324913548952a39f95150a8d18a39f915d04bce3e228812e2418cc63378cd20169b090a2c2a20a28a45241e262235c8d63a08e7e) (ReplayFast.packedGroup 6 0x4f741370f29f0e8559f89038c8aa0e89f0d037c00601985ee036cca61b0a07e04a906e22a8b827a440c74768e8247840670198006028cca618e408714793dd019c08616d853a0018d1e348862e1b080a23ff8b3637480ae02c9fbe5729f267b78b8a019822202d9c6502cc0b2476971a3e5899e26297125c9888e2408a8202fc11a1cf40b339f8c1902bd7065be970e2689f9e3959fc5028c0063478135021c4260018d1e34880867709dee76e9de27798bde2e283d201a801e5368e7e3a089962cc9ade304406b01a9705021c0063488d1e109806202180a27cc9fce7ba9fc614989a62679719028c4260289f267b79f627ef80ba3178b8a0198e7a08b40a325080a25c994be5c6899e5c440a32508e7e3a089a62cc909e02ca05630796f27ca4087109970601a9f267b79f627ef80ba2e2806639d9fc6317822d01ac9a25be40630018d1e348834227e8006347822a0228b6a844803a05b404b0cc804701f9e5d010c3e23a3400f19a9ebe71383ea7e2400701a80620ff800e0128ce201a800620b804634f80420bc88c21e48161012c0060118d3e01a800e010814226a895e02182f2018804a10084f604b404b01a800e69f80622fc800614d882e012921e8a083c22ac8b021bd86fa1b686d62a340870188006003806a17283fe0cb406301a800e17880062fc806212785ca889812d018c06a0038bf201085ca031404701a841a01a800e001834a0118ce22e1832e2eb857d011c00e343806a2fc834a01085ca050a21e86680462ad97b5010c006851832d00bc67a02f9c4d003c00634b8d36003806a001849e14d8406881812e10188ea0249a85003c06a0018d2e106800634b8ba601a8086003806a0018d2e34da2060ad862a2fb834a05c921e11aa25a2208b7626f85220cc832a0988b1e23286fe312400f0018d2e0cb809e01a8406003a2a6887400f0018d2e01a832e101800e0d28bee2eb8f5234d802e151901500bc00634b806a0cb84060278d3618a85f2148832a203a2a68964007001840a01a400700b806a028800617d81661789d7a71b81c677a400700b9fd201a80a20de9ee66e89ba6166863a12384ea1049fca34a8bd20f19c6e07a80ca88980062fe8bf6010826e10b80de00a88e6122810e0a28781010c32a79f402f01a80a2166802e1778bf22e18b360ee804620c402f0a480a201a859a01880e200b80421a28fde070813a2d58bfa2fd848a1fe87820b383320a386ce2b3875d010c0e200b80a201a859a02ba00600e804102bc0e200b80a213a841201a837a16681d20e686d2238402f02884ea104806a166908a88b83b20ed8026036806a2d0800a34aa2128a08ab22ad9f5600b897a28b89ae2a18711018c0a20a4806a16681ea018868a3f78b56315a16d018c29202884ea104848e01a837a166806288980ad018c29202884ea10481ea34a848e01a837a1668b562fe8bf60eb841e10b802a01880961228ef20ca9e167a09cbe79c8c52249822510bc10a04088e609897ce391a2122ac8e21107c29202884ea104848e01a837a02bdbca7029c7271a841e02b8f2d107c0760a4848e19b41eb01a80a2166800a88ba2220ec83b611b9a2671c9a226f780da2fd9ab607a8586717887a482441301a80a22d2841e34983db1df8add0a4c06a028859a18e40a3159806a10280a205c806a0a4816634585e271b9fc20759de90a4c62e1429ee61239ba26e9806a7f482927f28d2a2f483c671b9a0e2d6a2268888262239802d0f1c3ea1d28dd22cd891a0c6cdc64fd429334989f27f040a301a840a028806a16c8bf2031d21e0ee40a301a840a0288d2a01a80c616b80d204a863a29ea22e6ae8a7610e826e0a481d20e6831a7f383ea7ba439b8138b350c6c6d22d983ea7a985727b5429301a85ae1c78b163f7834a1dd9c3a71c802e07a857213641eb1ff8de638f40c70288d2a01a8172142862e0319a0e2d6a226888808a2b08262239a2123918ab200b40c701a80c6487804301a887601040c7487848e03183b20ee8bce07481ea7f39eea1d283ea3748b3507ac48e07a9de676e83ea5f141eb15b85761b49f59074cb5224487fe039801e1bf93fd031c8b271c8f5a02bceaa29640a38b886c201a841218b8087487a21d01ac0a2031806a021842a14d408701a80c602b842a02140af02880c601a84320a4406b01a9f2e0289f0e03180ae11181d274384ce02341d302880c602b8446027806a7089f0e074a10677040af02880c602b806a70880a27c380c60f1842e7a4869207481ea7709e3a7c9916634388661a99f3104bc52e0e640d72978d5501ac0a201aa14614d40af10b853501ac06a851808702880c6258832d01ac0c610b80a20a480a203183c602b80867e3806a07a8d0e7f0408703180a20cb8c463108c3a30b80d6021831a1758c76343813204b801e2288e3e41a8e1205a921e155803669d81b62dd8cde3538baa1d7830e20e40d702880ae0218d0e19e80bf2649f85021c0a2031817202b848e0cb8132)))) (q (q (q (ReplayFast.packedGroup 6 0x39d9955014c3fe011c166001804634280920db813601440e326289a265d40930018bba04e8092038842a04ec0060118d0634281dd04dc26e3198ce211f834e3418e26334864e3c041172ee810b02480e3329837d012c04a23a812d019c06645e40af663801e56e408702588f1012c04a07280e1014c0063298052001804634286e602b8085041c15a82f409f0db812a022816d021c04602180063418c66340810a0ae86c201486e60418d0a02787060d18f96256870a00793ba5be96f65c1914a5c0410b001804602186c201486e60418d0a1ff821e0de9d46743853e74a41073428d020278d06319836e7b483661118b360ae861622980fb5bd971639f9711021c006329804601485d60018d0a02180af02b8bba03e40af088836d021c0061b0808602b40b302e885e1b2838d02bc0060118d0a340809e33980521758d060d984462cd80b286e40530018ca600180522ee80ae03ec092089407f0cc807d02bc05200180870118d0a34180060418109019c01e4b740631249f5d014c0060118d02342805234180621c18ca611180ba1b08aa6056804b0129c9d018c0460018ca634281720db405301180063408d0a04d8ca60148062339805a01940631b08136140a23a08d9d66018895a38b801e12e96fa05780ad019c0063288c660d38b363de8d0634085d23398cda147808637b8abe2888a8a25683160c9801e86e9e75014c0060118d02342813632986c234183660d68b5233981c286e404700180660148045038ddd60739f85014c34e0a38ca6437805221586a217388c5033c1160ad8c720d390628429ffa13b40b716790dd018cc720b5404b75181da75c4047018806601280b610a804502ecbaa4548e7a39f99d1011c4f601187020cc404b02d80e2018806600184fa2ee837e024809e00d804902dc06210880063488066045806218986ae0f6403b00e9fed02bdd46743852a727406303880060198ca61b0806202b80b60018ca61118aa61c38d3a3288c720d380ba384865e033813a23185ce05e81ae099819e06a80fa26b417b05e89c1033c2b63de80ce1478dee3548e42286978e26b40cf2ff88ce28a40bb0d39a9a12184e6080802a01480ce3de88ce0bc8d5102dc06203880ae00180661118ca62a986c20de865e72f40af038806204d800632980ae0198aa61b0895a197815272f40af038806204d804a475801e450404b00180660388b360d381623288c723de8bb637b8a8a0124063001806631c8d22045806218c843e10d83d9018c00601980e202d834e0788f9637481163488ca618e853a16781e6046806202b80b27c987d602e9de1018c066001811601841e734883d902dc34e0788f9637481163488ca61408aa6194853a167822a02b80b22729c6602d87d5078c11632986c231c81e218c843e071837a28041e332986c22cd822a2a9837a1ed40e300180e201981e213d9af234681dd072c1e60729de1038c296038806609880063478c3e31084c10a5c0e2110800634780e22cd800632980662a983ad08ddb126e084be69a40e3019823607880e2098cc3e0018d1a310834e3e581c25be826221c970271696f5078cd1e00141df0ed81e27e181de71941e307881e671342370018d1a347800632981720ee407f01f89c1074cbba32987060df409f0a581d27c34067019809e0018ca61b0870a0cca2e9019c0661088066001850e0278bba347837e00d8bba0d18c9a3618f7a19d8dee2868bfe3c0823621b422710a837d074c2960fb9c21042c3e67139d460789f85041c51a05c409f00180660d08106074809e0d18ca643f86c25ea810a016913a06a832a8ba41d304183420ad81d1042c10a247849a0cb41070018ca60d0810608987fd041c34217a80060418ca61b091668ba43bb32986c20de83b775181de6f2409f027a2bd0eccb360ebcca61b083a30de861e751437b241801e0578ba90d0c0060d08006019837a0e880061898d22347850e81a88fa2ee896a1b0834618e85e68428b3629c87be0cc890629f801e0548baa84e838d0e8c006019837a34886260f6439b00789050dec6ae0d0c63215881c50cbdf021549f6d0a2d9522609975074c0060d685ee07441070d685ee1ff40cf04189ae0338979019c0660a2431f1708bfd0a4c0122379a69019c00601986320a486361b083420cb831e07143430198636001829218c842607186c2019832f1c3833203641c71ff81c61a542f32ff851d0a4caaa019428f5ea90fd0a2c22e001426f329800508bc1620db41eb7b89d761299f65037ded67d684a675a40db8bd9cbd019c06603780da08b8451031c1ea03191d1098cb360708c3e5c196fa26696f508bc0063268ca6328a1527a381ea5e28b52089d04e04241eb2cd906224641d343f97aa071d24248e8e82492410b7c39f4615a9f91036c0060198136346896a03880de3268ca603686c20d6a07e0229e8e05d810a30f9e661ff8dba43f41c30078959037c0660378452059c006058cca605c41433098bd6) (ReplayFast.packedGroup 6 0xbc01a241801a4e2870653286f254c8cf255c401b1e781a61e5876e2bc801a00b962e0ac81520ba84f241080465098a7e63c8c0e63a404786498e900bc01a2bc879e069876e0af802e29f81c61c281520ba8eee13c81be410816601193e20748e0604d9b2a62240475908c0e01141c700b82be071402f006832a0af8af21e781a61e5876e00b8b1a381815205c82ea6938eee13c81be410822608393e208a822e2c0921a318a2ea72c8696342844e48e8b12496422f1d3978108ac01a051402f0af801a2bc879e06987961db81520ba8eee13c81be410822600b86f202e97828648a625154227590a1924e9420f4f8944662287da426982d051c79636b86f26c6402f4f8802e0fd9411006c79e0698796006820e05481721c0870a5b694a218792022f293f6606863a051986d083c01a29f8af21e781a61db82be071870a48081520ba84f2410816604d81d35e08c0e07441370af8af20ba8efa3d7830a4b292c660b8b46113860a25f8996138995e321918e337882604d416705e978205941c729f876e1c280ba30386c9059c54a651414365f8e7665e401b1e781a61e5801a4a183320548142480811605ca2ea01b86967344143006879650994a21c186f25b6986e33c98e9006caf21e781a61e5876e0af801a08381420cc815205c82ea13c90424398222480811601b9cb28ba9cd211381c5050c20e0068af21e781a61e5876e1c1814213c904243983320888722059863a8ba4223268996d083c01a1e781a6394820e27b89a202e420f0068e521e781a61db820e0508ef613c8f7e410a1922bc90e6088854a2659946400995d088c7062d493e61bc980d087c68e0da41430af8af23808141083cdfa0af8af21f7a2b21f28f9e3bf81430b9903a050401b1e781a61db820e5168e06006941248093fe11387ce5118e023bb84f23e690421cb863e5e0910a4438a4a2988e4e515420f2bc879e0698e7637e945646a8eee13c8f9a410a2b215293fe510900251289961a39d4a0da944d080ce0620a90dd072c20e07241e745f801e4b841e3625801e55041df52e801e59541db1c096c5074ca6266141cf265995d072c48e4538a9228341c384f82ca11e413f123813e01b41ab1eb8462278419f1eb861a8a4417b293a20105bc3520d3876a4a141678468a99050c1420c2409f0278cfa01641634f8964d050c2be28d41372018d2904bcda20e286c5046caee05697b9045e11a04f8a422c940c72178af6031410b4078aa224b40e703985fa03b938d03cc0f253d9dfe0a041071c2938903ecd5a3a840e709c80e617e40d3217821621aa02a0bb40c72218929028c2c2553409f204828501fd62a00b407b09187a629b40632b586e9014d96a6558ea2661404b37e8745011d64a00794ad010d63e00794a900dc2b258b402f00ba1da627402f1fb9a1e587400f54995c232c95ad001c02e001800e01185ae329863a003840a011400f001804600b8042003803601280d288785e234e8ca64038a7a0db404b3f78b420424037003804600b8006171809e0108006045800f011804200b80363f78bf6034a21e178834a001816e01486ae140800e2468ca63e58d3a1b08652012a0ee26a80f9014c046010802e178803605b80060ec8046010802e00d86f288b40370018162011802e1718042178836e01483aa1e28006018803607487a9018c0460d280065d58f01014c00600b8046171836e2ee834a17680426e28b5e0a18b56034a25a1788d3a01483ae03140531c287c601f81aa26b4043011802e001805208b8ca65f0402f011806200b8006010840e0284043011806200b8006046807a8898bf205b8ca61b080ba1ff80421408105046c04601880ca00b800601ea2221bf81362faa15a0db8ca6231407b0118416018c006329817200181e604b402f011806216c834a01e840e0ad80ca0ef8006189859a16a802e348862e1b080ba05c815a75c80de047898a268899e395814252f99e900bc062011807a103802e0d280060469a0e2d68a861bf8d223e5800a3c9411b018800601e8626011840e16c82b6166802e0d28d2218b8ca23268f961b0811a05e8292059810e2a088f22fe8fc5050d9b266d8e7a654407b01e8006018851205c407b01881e60014063001816200180460d2807a0188ca605086c20e88b35018c0461058061050cce20ad828d01ec006329817200180461c1806201e82b63268ca61b0834a3288f7a04d823688e81660438d8635441371c287b901ec0ca172a2721bf8bea1ee836d018c006058812d012c1367b488ae018402f011834a0018bee2e8819e3478d0234682b60508c4a012802e1ab807a6ba88ee23485f21b786e23298f021b089be1ae8a45050c00634082b60118bee0d28f025d580460d2800634082b62e88c9a0508aae2fb8f0226f84fe067c41a011413704d9c4d059c6fe059417b6c58a326d5416f0c690fd059c0ca2a2a26d04ec28a2668986652413770e849270240637b680627e040b30e380b2024d95a)) (q (ReplayFast.packedGroup 6 0x480801e44293fe51187865e0815626890fe41090562908c223b283123a8817e51081f217f861234b8c464ee40d3007801a88380f23338d96026821605380b900ec01a00e895600e801e069801a001877a05b94264a290ea63a81c663c403b006801e00e80d268280ba02680f2071c21605341136278e7662640f35158e7651640d3006803a07280f203488022059b9a28881c503cca661bc801a0b3801e1c18e1204495fa07b998a60d92da6249702071824603c8a8265341ef0b3801a1bc8e1257e8706007821607e820e07b996d083c01a05341ef091801e5be81ee60b41fb497988a0718b9a2a0988507bc35e53d41cb006803a00781a6442910e36181120718e3e51394462a08c860579442217899a24c8ff2410a279071c01a36182a60dc8edd00ec01e069801a00e80061de94a100ec03a00781a600680061de928a4a18d8638f81363e58c9a63c8f7a63a82163548b9a639403b00781a60068039070c01e436988906ece06045403b00e942506bc9a207e41ab2bd8725067c416195416310684fd051c01a1cc412f095812d031c982031403f18b803d04fc78a80141370068d71045c01a1d440eb00686a9034cb7206b407b382886d01bc01a06e404b2c28889011cd4212d403f1e68d6d00ec77a001401b1db87961e7801a00e957e540956200f8e06011804a52c806e6ca81e28b0861a1c094d901bd56255f94b21eb82c2540889208086061138cae337859256a404b0118702006803a55f879e540803e48088921818bca078959e53693f60e1817218e815a742404700e801a1e595621e7950255f876e4e5804652c87ae188a291011c03a006803e5678796558879e5409202224844e05c8332056811672c403f00e801a55f88d61c2803a006803e52c95be1e595621e7950255f876e4e5819e5368706034403f006803a55f803e011803a006959e1e79502056957e18881721e5956256f87b201981e61db93960cc88d672d9cc2361859e203806e0789cd201e8ca23268f56563404700e801a567879e540815a05c8796558957e56f87b22248046113825e01288220709d2d034ce7a56e404b00e801a071957d011c01a1e7803a5408796558889255f95be1ec876e4e588d61c194da1bc81e253d90663eb930900fc70a235403b006879e1e5876e00781a663d803a29f99822be91aa3bb81be011803e6648e066ca9202058989500fc76e1e5801a1e7801e069803a29f804665999822be98f646a8efa3b18eee26c82be2c38dfa3ad86b2242997669199522678aca00f404700799666608afa63d91aa3be8ffa3d78ec63bb8f9a06f81520af8892113860a7108046138964e664825e2f2813e62591a22a7804a03489c665d40d333783f20c390dd012d966654838e39c40471f7804900fc7025c1403b007801a01981e61db945200f803a480917659397aa432921a660403b00f8796006801e63d82be1e781a66648b0e37e803a0cc815265981722bf8e026928eee3ad86b22429a4665d403b006801e514995203a879e06981520cc879663d82be1db996605c80d23b09bba66085fe00e8b02072403f006801e514879663d879e0698066079876e224844e00f99663808eee3bd81be3e68f7e1f6964e2f298961f3872e18f804648690da660404738c8ca2326849500fc01a224801e1e598f61e781a66648dfa1f787ca659401b1e5801a0078e82083803e011956654b8d861c28706277821e4e194c6555a17a2799551011c796006801e083803e04d8e061e786c23a0876e0118a7e1c295b64619182551814647f917633894b65ea82c206a825228e94de25f94f1051c01a0078e82011870a29f95b62938145011c796006801e083803e04d8e063a0876e011918646095464e68a66091814647f917633894b65ea82c28a4921a17f95b68388d35051c01a0078e821e5820e00f81361e786c21db952618195a22108fbe1909781011c796006801e083803e04d8e061e786c21db8d861c1978a277a0da0879ec685e8cae011814611381ee181801e2108fae3ef8f62190858e2c8838609694d107bd53a54d81ee54f41474e0951e543951a27994c100fc20e381879e1b0801a3a0801e1e5909a2f28dc63a9814652d918e32b9566549803e0b087ae16595ad083c79e1b0801a39f801e1e5876e2358706538820e0e0954a4c28fb63df93e61c2939d083c01a074c01e071c6f223541371e88ffe0bd40472938a664e4403f541802f1139525006c796006954e00b8a7e55e813601194a60b0803e561909a3ff95321e8957209494f900fc01a00f802d011c136006802e480804504dc01a00b8a7e55e8a4e456915e1e781a6545860a04d8e0655c89a2046817e06595764638cde28f8dc236e897a8638ab627f4137006802e011d58600fce761c2958100bc01a1e5954e4e2833200b803e5298136426953201193e104dc01a0cc802e00f94a64e28a661e5954e545894a55c403f1e781a61e592020ab811605c803e72c404706f903e8649571) (ReplayFast.packedGroup 6 0x54540eb08e80e90c6c3d270940e7008801e03942d3655801e564402300882d1004d1960049ba212a9b110c5d57255ba0ea532430f2268c2e0e942a37ce9ef20f39c7d07fc2a207f430b00e94c90bdd58200e998d0bcc01e5368e8253742ef625803a54c42eb572859e76142e706f903e3c3900a41c89f648142d70799ff90b2c9a2116426332682610b0d8f6007956109fc27e70b957d0aec01e39f95a5044c1121b04127123812505dc48e05d42b71239aed01cc48e01c42af0e486c100fc03e1b042a7123896d0a8c48e2a4421f08786c10a5c48e6a94293123a1190a3e09a1b0428b123a0690a1c4ea1b0428311a86c109fc48e7fd427b123837d09cc48e18e426f18b86c1064c9664838f8a0648ebe13296a9099c3ea7dc40ab4c8827e12b9e4a77c89ce796405b01680a9098c05a3f1425f016828d08fc05a08f42570168659091c05a3de4237016a101051c05a051422f0168f0108ac05a43a42270169b09088c05a89d421f016a081084c05a799420f0168f91081c05a6a241fb01697a907bc05a14741e70169061076c05a3ce41cb01690ad071c05a2dd405f016805d070c1c27be84a27de41c313584b27ac41b326e848105adeba1349d3d052c16a052414f05386c1059c34e0d1893a0d8409b1349eb1016c05a2158b6e2dc8b4e05983361e18e064378ea61e881e6026801e00e925e4b292c24678252035409b02691863a0915d059c7aa026c1e6026805a83692fa0079189026ce7e026919e00e915d026c166299884e39fa1824b692ca5e0809a4574167059910e00790f1059c84e8608a8a0168b162b181e606c81c2007919e49781c64be9a3206f903e1a08165071e0da01641c3079805a4578e7e836918906ccd8a079803a0a841af20f800502ac47202a41ab659801e56741a763e801e559418b474801e44f41877d083ce725417f573801e527417b5ad801e53041731419c520e78f81034c0d2878416b05a84d61349cd105adcaa1379e29036e2f684d80d904bcd5a012411b03b81a9044c04e00c816a24e40fb5cc803a53740b377e9e860b69cd5026d0463df904213c903e06f82b208582424e8827a0b840530068661012e27a80c8ea100ec03a29f805203e8fc2337805a202804a007816e0514053014812e007999629892f603e803a006996e08881565e090423fc8c22026997e22e87fe02c89aa29481ae18e81724139d5102cd96e662995a02c8ea23f58931026c052007998a03e996e055812e66592f600e88b665681ae1c081a6026970e187984227596b103ec04a00798f2012801e04b94a263e8a624a292862bc801a63a89a205597824108c2204498ee33781fa0a398e603e8e3d044c04a007812e52898fa48098ea055981a298803a2bc81ca1c096d9014c03a29f8051026d04e062405339d8e52012801e014812e63e99863ae92ea3158112046a01e8a081b21ff8ab602681ed046c12e394803a0618e76007998601487022cd804a63e8c560448a4e05589a20698172187811a05f92621ff863a0269d5226a8141014ce76394801e05e818605597824108c2204b998602c80523b38d5a00691f1061c01e39d812e65a418306c86c1026c9960658cb2752903e6f6878e2548a9e026404b049804a01380320d1834e006814f329931104bc70a00e404b00e8a7e01241270069bb2001404b00e8af2007801a0019bb20708a6232981363338d5a35e820e06b8bca38192026b5878639a8e621c08ab64ed87a23668dc20169b0a31390f6112804a0c2983665c970205581c9012ca6200680061de82be00e8af200789b20718156268814e5e0821a084903e4109bda3089d32211886204b91ce5bf81da5ad890e81181960818dfe049a0c22f6804904bca625e090423089d322188846411903240f90663d8818224390b60728c8a6039236421812e3a1818604941834b3988e60c838604b86121ad8dda162864630181823a741c72bc801e60b96fa657899607181c906bc03a2a18cce35e8d5a04d8ca639d8a623748af200786ca3ae822202e8b2241090464158c2240c8eca1c09d322cd885a06b87fe1bba0826999d1d06bc1562bc801e072861205081ae22389aa828420f00680066ec81c23338d7a35681363298a62374803a2bc801e0839ad61e187020598ab643f89ea4108a3e6a48d2a30885fe25f89ae25e817e5ee82da0559fe20c2420f00680066ec81c23338d5a39d8dd200786ca656854a4108c223a880b907ec3f2576817e17f97b9072c99606586125ee41c300680066ec82be00e8af2007a20e04d8cce6618d7a26c8a4e072996a5e0903e1c081fa5c292026b5878660f8ab64ed81c107ed2f22c1999637e8eb61ac890a07bc65a05041cb007a20e3338d5a655854a4108c2201441c70b69775070c6120629979034c9a6764409b36987ea8a8403b006803a0cc80d28b4a20e3818cce0458d5a02681c627682164088eb205381c1071c03a0cc80d28838e06045809a1d38cce35e8d5a0068ca641a8136))) (q (q (ReplayFast.packedGroup 6 0x6e441d70068819025c01a02541d3006832d053c01a05341c3006828d044c01a04441af00681ad059c01a059419f00691c1061c01a18341770069aa105cc01a41a41630068229056c01a14d41530068205052c01a2e9413f0068d3104ec01a1d94133174829504ad95200e956d047c01e00e9975042c01a0b388021d841075b6801e53141034ba801e46040f33858269038c01a14d8d3205a813204f40c3006a17603081b614c40df338800234d40db225a2e20ca864e037801a0d1834e03640df00681368b88786097a14605240d33a082c1022c002488405f022812a01740cf6f083ea74640cb02a95b23a0957902fc1a61de877256040b704e801e09640a31a58e3d027c1ea119803a027403702882be00d40a302894a502cc0f251440ab56d801e661409f54c8386545405b65a801e568405300682ce20080520168761026c0020c140875c1801e53640170008271002c1562bf82aa68e885e042400318c826e002828a0218d22347862623e8bba00083460278d0a5d5822e1bc8dca0ea8bfe1bb889a039807200540870028083006a14501fc98e266990d01cc07202e400b2e38009001c836001402303881a9002c01a09b807e3478d0a3488006020800a074806a008859a16a86ce04780de7398756395871a63f406b054815a55c4023006826e18c80227669cf27459d960ba83d2117402301a801a09b800a02186ee0cc8021021dcda73d83de6ef865e72a40831e2800901fc01a09b830a14c814a16785a2020400b04d801a000a146000826e2e3801a02d8532167834200285a2020807e19f8e3d020d06a0c8407b2878a3e23d89e900acab62ae864a004c1da43d81e6398400309ba2e218c80023488d0a347800a006826e29f8006004802a572807a09791764379c8e00c8a1e28f85b6825897623c80d21dc902d01ec0ba01b8a8601c80be1ce407326289a203899e639e99e901bc9a226782ca66c8e7a66d402b3488d1e0d1828a0ad869623e8b3602e839a83a809265440130068006342826e18c80ce2cd80ba01b827a1a6867600a860e00481fd01bc26e056859a168859e3488d1e006806e05c80aa0b288da038406f166829e72a80230d683d272b401380b859e831400b00086321c4400309b863201b802200480721c2835e02c80023478c3e0438161000c26e13584a20d5801a0008d0a16c81c20f49f09000c26e13484a2006863202685ae002807a0208d2225d8902034800101ec01a09b8632043807a0328a823488086040409b06181760d5809a0f49d0502cc01a18c834e16985a216680a63478d2231c824602c8002034897236191c102cca8202c40a7006961501cc01218c91d201a801a18c8d865858c9a1c28d220918d52000401300880121c2835601c801a09b83328b880d901cc01e18c85a6167a20a87a4013008835601b801a09b80723488d2602980124c381c20d783d212884d6020819e7c240a701c870a3498d220088356006826e18c859e0d7808205d88360d040731c280220d5806e09b835e13580a601c810634a8162167859a20d82a1058c4d612883564659c4a05883ce7c2410709b84a2347810620d818616a826670f41870619f060f39c45061c3ea0f49c19041c59e16688360419f360f39c79041c3ea0c640ab20d9bce76283de74440a709b84d6128801a18c810e2a08c3e0298d0a05d80aa0d3859a31c824602ccdee6a581ed02ac4d2128835602688360f49d2e16a9d05029cd2a16985ba20d9f75020c4d6020859a06183ea0f49c31020c4d6128835607083ea712407b1669a0e4c34023008835e09b86321c2807a53281ea4ee81521de817e35996da682970101ec63200794da0fe95d501cc5b234481d5008cdd2006826e18c835e01e801e05480aa0a280720ad827a029870a0cc9cc66ee9ca219d869a0089cba02c889e02040ab09b81528b8836101ec01a09b863204183460a280720ad827a029870a0cc8d863e5867638f860e01e8d1e3428d2208b88fa0c78316166877283180aa557410709ba2e209b81061dc836284c9c8e0d9815a0ae43631c2833272a410754c957e55c8cf2041406b18c80690d7c01a00143430d8834213784d673b43432859ed5052c32a052430b0cc814907ac30a5c14003043802200041d732e826e34285a616f8d1605c81d600681c1075c1d60fa83d2006835d075c1d60f781ea0069c09075dbfe0759db502dcce202d853105ac34231d8c6634c405f030805d037c0de7aa84d205a40df03784ae05a4367054815a567416b0379d2e1289ced047c11e05a84ae1289cfd0d8def276384d27e9435f70c9c2212c9c190d6de2673384d279e41eb70084b2705409b07a809a12b84a273d41c30708a95026c09a74d40972cf8c3e26a8a821ce80963e59b910d2ccde09743071158d2d066c90e26187c206682e60c1963a28191f5031cc86031417705d8be90c7cdb20c7405b0d380590d0e16a34c433f0068e3d0c3ccd60c3432f2ae8dcd0c9d94a007958908ec33e) (ReplayFast.packedGroup 6 0x2fce1a48c891639885ce5d840b72688aee5ee408b022816a34b40ab04f80aa0a040af089934102ae2e205640a7241839a04994a1028d97600795a9025c0da0ab407f04d8059002c99e002407b30f8a8236180a604d837209840630e6890668294a204982dd016c3d64d0403f556801e63b402f5db8171003cab60184007001803e01f801e040800e52d839a00ac01a463882604d81e5003c0ae001803e00b807e0079526040839a3818162337805a3a980aa45a9545001c02e01f801e54980ae001819a016400700b807e007952601e94b624f800e32b810202b80960168986001835e06b950a3f0825e05880be551817634d8d2a02a8caa04d802a7528086112903e0e181963d88589025c0ae00b807e007952601e94b624f800e0168aee243819625f8cae2c28102001835e5428fc243f816255181a636680aa26c9d4a40f90666f6872a2b486bd01ec07e007802e549810202b807a25f805a0e68196058a0ca07d80a901ec07e00794b602b809601689862bb82fe02b810205880aa293807e069835e06b87722c8976e4d0813635e9042356878630889d27a29f9a34a90fe2168caa1978079025c39a01f404b75290423fc8b9a012885e0b68d5a07b407f02b807e268805901fc02e60f82f659495820ac80ae2bc80960108a5e15e87f2539807d025c05a56082f659482b202b8af200b983e06382fa0258a26055945607c86122948085025c02e60f82f6594818e02b958200f8d7601696b20b9855a0a6407f66581a671d9899019c2ce1fe9a3500fd5ae007997900bc02e00f80be0d740575db805500fc02e040976e00f8057338909a43f9202054808a03c8dc22ad814a0718282004403f0cf8d5a000802e06981020e689064bb92e60bd998e66582765948b062bc8dfa1f881363658d7a661845626c8d3625f9d4a28e977640f8a0a093824a08681be1e38eb60c08e5a31681222518e9265e884a26a804a010402f00f805600b998e7239a0a6618a4e65a999656082f659482b20d784c62689d4a429903e08581be5159a321bb9899015c05600782f60ca996a055800272da2e200fcb6219c818200f86860744057560802f7238399006cbca4808e0601f8716019802e0bd805607382ee5e1822a1d0829211387060068602021406706e806600e8dd201080a202580c9028c0663a080e9025ce8200e915a0258cae3348cc6337822602480c60cf409700e915a097812e0cf40670108a6a2f2807e01981e206a8162368809655f99820d7877a04d976e4d08d5a35e8ea21e18c224319fea5c18caa7478d2d025cda2019816206a8a6a00795b204d835e1dc976e4d08d5a35e8ea21e18c224318dda7fa8c020218caa34b407f010807e007802e025880a028839643788960608cae3378d5a56a95b250c81a9028c07e3a0802d025c07e034802d01fc16e0dd807d024c11e55d407f553803a0b0402f007802e56ea27e08182c100bc01e010802e01f81a620290de5688cae337885101fc01e010a27e1c286f222fa0da1c1938654ba17a01f87f6021402f48082060108e0600795260408716058814656895b6266804a356833e4d0801a09781fa6b2802e18181327d24043028956e4af809604a804202482d229880b6621825239d995a035982a3388ffe09787a2037897e37c40d7025956e04a804202482d202d988639d995a0ac92be8949c065bd8f0a3df816265390da1c0944102dc0d660a809655b80920b4812a0108e766568dc60ac8e0646399460c980b60ce40d702580920b48e764269959024c0d6621812a010809260a87e61c2944255b92be0688ee665340d703580931c28091035c0d6025956e04a80420ac92be06c81a265386fe510a0ae085a0d221f4093510956e025812a010809263980fa0b48e766568e0642698861f495e2045994d03ec126444409304a8042025944255b92be723995a024823e65186f265398860859bb5035d56e4af9c76639835e1de8229028c0963a08e7e0d780a2007916256582d2554877208a40a30258e8239f801e45895960b4874236b813608340970289951021c096007895a025808605e8d620bc4087035817e025801e534808606682f283694d5035c096021818a0d78e8203e822a89f8772041409702593ba53281ea57382b2021818a08b824238181360358ea65d58785035c1461e88136058970229396fa5ad95ce5b1881e09494e619380d686e87865bd88260b5424302582424ee422f08b82431c28b3508bd09a0588ce23ff96c65c0825e1e8825283880dd025c1ea57394ca021818a02582b22cd81625be9702085a0d282b87a205140975328086062822e5be81a2025970245296f508bd6fe07a95ce53280862bc82b209089960b19be5002c21600241cf60e803a545402300889a2073422b5db87420cf42070d7877244440eb55c803a06a4057381835200c80560d181021c28d8604580e907fc69e51441ef69c833d028c01e563401b00680a1001c01a001416b0068169076c01a)) (q (ReplayFast.packedGroup 5 0x1ff80b20428052498870203d85c60118b35008dcca76583323758a86767865e1458225007c01e003833e004839a00180c60958071007c97e006801201892960e6800603189065db8c9a0078d5a0898c2a01c8cd634e80160c380fe07f9895007c0125db8ca225f839a00180c60008e12061819e01c888e5ec82a6072866604e401b00480ba268835e00480ba24180624a5800639d839a00e81de006804229582320318b2240f801e0cf800e095896665f401f0048906001835e0189296295800208c8e760e6803a0778b224108ff213c80ba00680420ac80c6321976e05790b642982e224c893605080b221689ce242825622389aa4fa820a2a19d9e01788f5006c99a012401300082fe025400300481ba000835e001827e3a0a17a04d806a007877a00e801a63a962e00d823606489a248b803e6068cde0d280be088401f0d7813609f8e824568236007918e337834a00a81e602f8759007c35e04d827e3a0915a08d87a255c81ba55e806a29895765ef94a6480823a073860a02d401b4a98faa4a140130298003000839a00080125db800e0cf800603180ba01c825601b4003004800200180220078e82028898a56740135db800e0cf802e0d7800602381ba381800200c8056013801e06b8e82548813601680a243f8ea60808a1e2908a3e37095420068012065869a00983120cc870202193f60e19dc676f9db67729dce34982860a780ce01d973d009c1b603097720099a5607681d623f404f5db80820238032015800206e976e0cf804e01f808a03881c205a8bbe43f820234d8a1e00681ce02488ea3119772487819685c8086027861276f407f1128e0600c805600085fe32a807e43790fe3a982021e88d9a0bb809e073809203a890e065858a3db8f663ab8f86852894d01fc03201f404f00c976e00390f60138cd202b404f00c90fe37080ad00cc04e00c83460d3814d000d76e003918e337833637190de006881e0008112015408f0e694a2035890602388920e699920018d9e0af80624a580c65db833e356800e02e9f3e03280b265d82560108ea24078fe23b880ab1c08b35023d76e0cf8d7a04d80060e680c6003845602382822ec408f5db833e001839a031813635e821e0238b36018929635680d202e408f000976e0238c2e02a8225035d76e0cf890600180624a58a562be839a3568e7600e8b225dd81de40f821606f945a4f886ee62740d330082120468041032c90e32ca28e06590ed031d2f639d92dd) (ReplayFast.packedGroup 3 0x241800602e800a02c80aa26780ee3028ee247a8fe63568eca2b29341000c01224180ba00781560088c462cd80025db8d1e346a2e21879d51000c0120088c462cd8c2a04d839a006999200180c6241800202e8e120cf800e35e8226095997600987fe1158475009c6123f34023004890602e8136007839a006999200180624a580c6008833e0038d5a35e825602699761ff9aaa3f390061848c222cd89da1c080b1008c012241800202e8156007839a0069992018929608c80060318e12321976e326a2e200889aa3489976243920e24d964e3fb8ff60199bda3df98966aa90da))))) (ReplayFast.packedGroup 1 0x2444a2e200091121c18016059870a01e810e00580860cc80e630c4003000804200480624a5839a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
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
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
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
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3361:=zb 4 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  intro h8 h16 h64 h72 h78 h90 h92 h96 h102 h112 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29070 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 38 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1018,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1018,Z1018⟩,⟨Z1612,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1612,Z1612⟩,⟨Z2628,(zp false [3,17,20] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),(zp true [11,22] [32] 0 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1131,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z1131,Z1131⟩,⟨Z1888,(zp true [28,35,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2867 120),(zp false [5,17,57] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1202,(zp true [14,22,28] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [17,18] [46] 0 1 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3460,(zp false [18,20,29] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 47 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1151,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1151,Z1151⟩,⟨Z2006,(zp true [28,59,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2893,(zp false [5,23,24] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1266,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1266,Z1266⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,59] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1488,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1488,Z1488⟩,⟨bk113.1.1.1.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3506,(zp false [18,51,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 51 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1091,(zp true [11,38,59] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R Z1782 u102 102),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2731,(zp false [3,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z303 8),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1167,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1167,Z1167⟩,⟨Z2050,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z2050,Z2050⟩,⟨(R u126 Z2984 126),(zp false [5,29,57] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [26,62] [32] 0 1 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u90 Z1341 90),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3283 64),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z936,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨(R Z1540 u26 26),(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.1.2.2.1.1,(zp false [23,29] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3557,(zp false [23,29,33] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1108,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1863,(zp true [26,38,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2812 u56 56),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z352,(zp true [14,62] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1185,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1384 u28 28),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3393,(zp false [17,23,39] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨Z988,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z988,Z988⟩,⟨Z1580,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,5,18] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3619,(zp false [29,39,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1022,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1022,Z1022⟩,⟨Z1616,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1616,Z1616⟩,⟨(R Z2650 u56 56),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1137,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z1913,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1913,Z1913⟩,⟨(R u120 Z2873 120),(zp false [5,18,30] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z466,(zp true [21,41] [16] 1 0 (by decide)),Z466,Z466⟩,⟨(R u8 Z1207 8),(zp true [14,22,59] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z772,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z772,Z772⟩,⟨(R (R u92 Z1464 92) u96 96),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,29] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3465,(zp false [18,23,30] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 10 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1063,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z261 8),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1155,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2020,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z2020,Z2020⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,23,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1278 u26 26),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3211,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [41,59] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1503,(zp true [21,22,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3521,(zp false [20,23,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 53 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1096,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1096,Z1096⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2759 u62 62),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,21] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1172,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨(R u8 Z2056 8),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [5,33,39] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1346 90) 92),(zp true [19,21,28] [] 0 0 (by decide)),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3321,(zp false [17,18,29] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z957,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨(R u90 Z1550 90),(zp true [21,28,59] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3575,(zp false [23,29,54] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1112,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1112,Z1112⟩,⟨Z1873,(zp true [26,41,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2818 120),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1189,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨Z2176,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u112 112),Z2176,Z2176⟩,⟨Z3052,(zp false [6,20,29] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1391 92),(zp true [19,26,38] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3417,(zp false [17,24,29] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z993,(zp true [11,19,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1584,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3639,(zp false [29,53,54] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1026 92),(zp true [11,26,62] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1620 u96 96),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R Z2654 u56 56),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1142,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1142,Z1142⟩,⟨Z1959,(zp true [28,38,41] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2882 120),(zp false [5,20,23] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [21,59] [16] 1 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u8 Z1215 8),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,29] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z776,(R (R (zp true [37,47] [32] 0 1 (by decide)) u102 102) u112 112),Z776,Z776⟩,⟨Z1470,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1470,Z1470⟩,⟨(R Z2457 u16 16),(zp false [17,53] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3491,(zp false [18,29,33] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,(zb 48 2 (by decide)),Z35,Z35⟩,⟨Z1068,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1068,Z1068⟩,⟨Z1748,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1748,Z1748⟩,⟨bk49.2.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z272,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z272,Z272⟩,⟨Z1159,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1159,Z1159⟩,⟨Z2032,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),Z2032,Z2032⟩,⟨(R Z2970 u26 26),(zp false [5,23,57] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,38] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1286 90),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,23] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [41,62] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1516,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1516,Z1516⟩,⟨bk113.1.2.1.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3536,(zp false [20,29,39] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 54 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1100,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1838,(zp true [26,35,41] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z343,(zp true [14,35] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1177,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1177,Z1177⟩,⟨(R u8 Z2064 8),(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z609,(zp true [28,41] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R u90 Z1350 90),(zp true [19,21,38] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨bk45.1.2.1.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3326,(zp false [17,20,24] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z962,(zp true [11,14,21] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1572,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1572,Z1572⟩,⟨bk113.1.2.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3598,(zp false [29,30,51] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z141,(m.conC 7 (by decide)),Z141,Z141⟩,⟨Z1119,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1119,Z1119⟩,⟨Z1880,(zp true [26,59,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u120 Z2822 120),(zp false [5,17,23] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z366 8),(zp true [19,59] [16] 1 0 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1193,(zp true [14,21,28] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2202,(zp true [38,41,62] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u92 Z3093 92),(zp false [6,29,39] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1404,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(zp false [17,29,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1001,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1001,Z1001⟩,⟨Z1588,(zp true [21,38,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.2.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 44 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1031,(zp true [11,28,38] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1627,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨(R u120 Z2665 120),(zp false [3,18,53] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1146,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1146,Z1146⟩,⟨Z1966,(zp true [28,41,59] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u120 Z2889 120),(zp false [5,20,39] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u90 Z495 90),(zp true [22,28] [32] 0 1 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u120 Z1234 120),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 Z3202 126),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1474,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1474,Z1474⟩,⟨bk49.1.1.2.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3498,(zp false [18,29,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 51 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1082,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1082,Z1082⟩,⟨(R Z1778 u102 102),(zp true [26,28,35] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.2.1.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1163,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),Z1163,Z1163⟩,⟨Z2046,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2046,Z2046⟩,⟨(R u90 Z2976 90),(zp false [5,29,39] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z565,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z565,Z565⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨bk43.2.2.1.1.1,(zp false [5,30] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3263,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3263,Z3263⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1521,(zp true [21,26,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk113.1.1.1.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3546,(zp false [20,30,51] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,(zb 57 0 (by decide)),Z88,Z88⟩,⟨Z1104,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1104,Z1104⟩,⟨Z1856,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1856,Z1856⟩,⟨Z2807,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1181,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1181,Z1181⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [28,59] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1371,(zp true [19,21,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3339,(zp false [17,20,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z983,(zp true [11,14,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1576,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1576,Z1576⟩,⟨bk113.1.2.2.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3615,(zp false [29,33,51] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z161,Z161⟩,⟨Z1126,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z1884,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨Z2830,(zp false [5,17,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [21,28] [32] 0 1 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1198,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1198,Z1198⟩,⟨Z2206,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z2206,Z2206⟩,⟨Z3105,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 (R u90 Z1443 90) 92),(zp true [19,28,62] [] 0 0 (by decide)),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3452,(zp false [17,30,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z1010 u28 28),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1592,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1592,Z1592⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 38 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1019,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨Z1613,(zp true [21,59,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨Z2637,(zp false [3,17,23] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨(R Z189 u72 72),(zp true [11,26] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1132,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1132,Z1132⟩,⟨Z1889,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1889,Z1889⟩,⟨(R u120 Z2869 120),(zp false [5,18,20] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [21,35] [16] 1 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1203,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [9,29,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3462,(zp false [18,20,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 47 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1038,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1038,Z1038⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2673 120),(zp false [3,20,51] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z247,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1152,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2012,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),Z2012,Z2012⟩,⟨bk49.2.2.2.1.1,(zp false [5,23,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1267,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1267,Z1267⟩,⟨(R u107 Z2241 107),(zp false [5,9] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1490,(zp true [21,22,35] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3510,(zp false [20,23,29] [] 0 0 (by decide)),Z3510,Z3510⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 53 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1093,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1093,Z1093⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2734,(zp false [3,39,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z304 8),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1168,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1168,Z1168⟩,⟨Z2051,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2051,Z2051⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [5,30,39] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u90 Z1342 90),(zp true [14,59,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3317,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩,⟨⟨Z941,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [21,28,38] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3559,(zp false [23,29,39] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 59 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1109,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z1866,(zp true [26,38,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2815 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z354 8),(zp true [19,21] [16] 1 0 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1186,(zp true [14,19,21] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2155,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),Z2155,Z2155⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,18,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1385 u28 28),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.2.1.1.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3395,(zp false [17,23,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z989,(zp true [11,19,38] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1581,(zp true [21,35,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.2.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3620,(zp false [29,39,54] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 41 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u92 Z1023 92),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1617,(zp true [22,26,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2651 u56 56),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z194,(zp true [11,38] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1139,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1139,Z1139⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u102 102) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2876 120),(zp false [5,18,39] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z472,(zp true [21,41] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R u8 Z1209 8),(zp true [14,22,62] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z773,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z773,Z773⟩,⟨Z1466,(zp true [19,35,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,29] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3467,(zp false [18,23,39] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 47 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1064,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z262 8),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1156,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1156,Z1156⟩,⟨Z2021,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2021,Z2021⟩,⟨Z2942,(zp false [5,23,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [22,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,17] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3220 64),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z883,(zp true [41,62] [16] 0 0 (by decide)),Z883,Z883⟩,⟨Z1513,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1513,Z1513⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3522,(zp false [20,24,29] [] 0 0 (by decide)),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 54 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1097,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1097,Z1097⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [3,51,53] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z310 8),(zp true [14,22] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1173,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨(R u8 Z2058 8),(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u126 (R u90 Z2991 90) 126),(zp false [5,39,51] [] 0 0 (by decide)),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z602,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z602,Z602⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3322,(zp false [17,18,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z958,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z958,Z958⟩,⟨(R u126 (R u90 Z1552 90) 126),(zp true [21,28,62] [] 0 0 (by decide)),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,54] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3578,(zp false [23,29,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1113,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z1875,(zp true [26,41,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2819 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1190,(zp true [14,19,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2177,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u112 112),Z2177,Z2177⟩,⟨(R u64 Z3063 64),(zp false [6,23,29] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3418,(zp false [17,29,30] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z995,(zp true [11,21,22] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1585,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1585,Z1585⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1027,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨(R Z1621 u96 96),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u120 Z2659 120),(zp false [3,18,30] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z218,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z218,Z218⟩,⟨Z1143,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨Z1962,(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨(R u120 Z2885 120),(zp false [5,20,24] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z484 u26 26),(zp true [21,59] [32] 0 1 (by decide)),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u8 Z1218 8),(zp true [14,26,59] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (zp true [37,59] [16] 1 0 (by decide)) u102 102),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1471,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1471,Z1471⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3493,(zp false [18,29,39] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 48 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1070,(zp true [11,35,59] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1754,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.2.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1160,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2041,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102) u112 112),Z2041,Z2041⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [5,24,29] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,41] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1287 90),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3260 u128 128),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1517,(zp true [21,26,35] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3539,(zp false [20,29,51] [] 0 0 (by decide)),Z3539,Z3539⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1101,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1101,Z1101⟩,⟨Z1849,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [5,9,23] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z344,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z344,Z344⟩,⟨Z1178,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1178,Z1178⟩,⟨(R u8 Z2067 8),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u90 Z1351 90),(zp true [19,21,41] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,24] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3327,(zp false [17,20,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z971,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨Z1573,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1573,Z1573⟩,⟨bk113.1.2.2.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3601,(zp false [29,30,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 62 0 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1122,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z1881,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1881,Z1881⟩,⟨(R u120 Z2823 120),(zp false [5,17,24] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u8 Z369 8),(zp true [21,22] [16] 1 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1194,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1194,Z1194⟩,⟨Z2203,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z2203,Z2203⟩,⟨(R u92 Z3094 92),(zp false [6,29,51] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [31,59] [16] 0 0 (by decide)) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1412,(zp true [19,28,38] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2329,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z2329,Z2329⟩,⟨Z3437,(zp false [17,29,53] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z1002,(zp true [11,21,35] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1589,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 35 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 44 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u92 Z1032 92),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u64 Z1629 64),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2666 120),(zp false [3,20,23] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1147,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z1967,(zp true [28,41,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [5,20,51] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [22,31] [16] 0 0 (by decide)) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u120 Z1240 120),(zp true [14,28,59] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 Z3204 126),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [38,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1475,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1475,Z1475⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3500,(zp false [18,30,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 51 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1083,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1083,Z1083⟩,⟨(R Z1779 u102 102),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1164,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1164,Z1164⟩,⟨Z2047,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z2047,Z2047⟩,⟨(R u126 Z2978 126),(zp false [5,29,51] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [26,59] [16] 1 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [14,41,59] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3270 64),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u90 Z920 90),(zp true [59,62] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1522,(zp true [21,26,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨(R u113 Z2521 113),(zp false [20,54] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,(zp false [20,30,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 57 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1105,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1858,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1858,Z1858⟩,⟨(R Z2809 u56 56),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z349 u72 72),(zp true [14,59] [16] 1 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1182,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1182,Z1182⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [28,62] [16] 1 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1381 u28 28),(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.2.2.1,(zp false [6,53] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3361,(zp false [17,20,53] [] 0 0 (by decide)),Z3361,Z3361⟩⟩,⟨⟨Z984,(zp true [11,19,21] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1577,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1577,Z1577⟩,⟨bk113.1.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3616,(zp false [29,33,53] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z182,(zp true [11,14] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1127,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1127,Z1127⟩,⟨Z1885,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1885,Z1885⟩,⟨Z2831,(zp false [5,17,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1199,(zp true [14,21,59] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z724,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z724,Z724⟩,⟨(R u92 Z1447 92),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3454,(zp false [17,39,51] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z1014 u28 28),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1609,(zp true [21,41,59] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 37 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 38 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u92 Z1020 92),(zp true [11,22,59] [] 0 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1614,(zp true [22,26,28] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2648,(zp false [3,17,29] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z190 u72 72),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1133,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1890,(zp true [28,35,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2870 120),(zp false [5,18,23] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z455,(zp true [21,35] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u8 Z1204 8),(zp true [14,22,35] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [9,30,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z755,(zp true [35,59] [32] 0 1 (by decide)),Z755,Z755⟩,⟨(R u92 (R u90 Z1455 90) 92),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3463,(zp false [18,20,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1042,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2678,(zp false [3,20,53] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z249 8),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1153,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z2017,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2017,Z2017⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [22,59] [16] 1 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R Z1275 u26 26),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2242,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,⟨(R u126 Z3209 126),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1494,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1494,Z1494⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3517,(zp false [20,23,39] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 53 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1094,(zp true [11,41,59] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [3,39,53] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z306 8),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1169,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1169,Z1169⟩,⟨(R u8 Z2053 8),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u90 Z2988 90),(zp false [5,30,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z596,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z596,Z596⟩,⟨(R u92 (R u90 Z1344 90) 92),(zp true [19,21,22] [] 0 0 (by decide)),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,57] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3318,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨Z944,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z944,Z944⟩,⟨(R (R Z1544 u26 26) u62 62),(zp true [21,28,41] [] 0 0 (by decide)),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨bk49.1.2.1.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3572,(zp false [23,29,51] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 59 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1110,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1110,Z1110⟩,⟨Z1869,(zp true [26,38,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u120 Z2816 120),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u8 Z356 8),(zp true [19,21] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1187,(zp true [14,19,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2174,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z2174,Z2174⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1387 92),(zp true [19,26,35] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3399,(zp false [17,23,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z990,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z990,Z990⟩,⟨Z1582,(zp true [21,35,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨Z2574,(zp false [3,5,29] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3635,(zp false [29,51,53] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 41 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u92 Z1024 92),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1618,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1618,Z1618⟩,⟨Z2652,(zp false [3,18,20] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,41] [16] 1 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1140,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z1955,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z1955,Z1955⟩,⟨(R u120 Z2878 120),(zp false [5,18,51] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z477,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z477,Z477⟩,⟨Z1212,(zp true [14,26,28] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,20] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z774,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z774,Z774⟩,⟨Z1467,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1467,Z1467⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3488,(zp false [18,23,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 48 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1065,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1731,(zp true [22,41,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z263 8),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1157,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z2022,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z2022,Z2022⟩,⟨Z2946,(zp false [5,23,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1281 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.2.1.1,(zp false [5,20] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3237,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨Z895,(zp true [41,62] [16] 1 0 (by decide)),Z895,Z895⟩,⟨Z1514,(zp true [21,22,59] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk113.1.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3525,(zp false [20,29,30] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 54 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1098,(zp true [11,59,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z320,(zp true [14,28] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1175,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1175,Z1175⟩,⟨Z2060,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z2060,Z2060⟩,⟨Z2999,(zp false [5,39,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z603 92),(zp true [28,38] [32] 0 1 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [19,21,35] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3324,(zp false [17,18,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z959,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨(R u126 Z1554 126),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.1.2.2.2.2.1,(zp false [29,30] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3589,(zp false [23,39,54] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1114,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1114,Z1114⟩,⟨Z1877,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1877,Z1877⟩,⟨(R u120 Z2820 120),(zp false [5,17,18] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1191,(zp true [14,21,22] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2178,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z2178,Z2178⟩,⟨(R Z3076 u28 28),(zp false [6,29,30] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z688,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z688,Z688⟩,⟨(R u92 Z1395 92),(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3432,(zp false [17,29,33] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z996,(zp true [11,21,26] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1586,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1586,Z1586⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u92 Z1029 92),(zp true [11,28,35] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1622 u96 96),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u120 Z2660 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,59] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1144,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z1964,(zp true [28,38,59] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [5,20,29] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z485 u26 26),(zp true [21,62] [16] 1 0 (by decide)),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1223 u56 56),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 Z3193 126),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1472,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1472,Z1472⟩,⟨bk49.1.1.1.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3495,(zp false [18,29,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1072,(zp true [11,35,62] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1755,(zp true [22,59,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1161,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2043,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),Z2043,Z2043⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [5,29,30] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1293,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3261 u128 128),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z906,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z906,Z906⟩,⟨Z1518,(zp true [21,26,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3540,(zp false [20,29,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 54 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1102,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1850,(zp true [26,35,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u126 Z2778 126),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z346,(zp true [14,41] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1179,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1179,Z1179⟩,⟨(R u120 Z2081 120),(zp true [35,41,59] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z613,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),Z613,Z613⟩,⟨(R u90 Z1358 90),(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2312 45),(zp false [6,29] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,(zp false [17,20,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z980,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨Z1574,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1574,Z1574⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3613,(zp false [29,30,54] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(m.conC 6 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1124,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨Z1882,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1882,Z1882⟩,⟨Z2827,(zp false [5,17,29] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z372 8),(zp true [21,22] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1196,(zp true [14,21,35] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2204,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2204,Z2204⟩,⟨(R u92 Z3098 92),(zp false [6,29,53] [] 0 0 (by decide)),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3439,(zp false [17,29,54] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1005,(zp true [11,21,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1590,(zp true [21,38,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 36 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u92 Z1033 92),(zp true [11,28,59] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2667 120),(zp false [3,20,29] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1148,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1148,Z1148⟩,⟨Z1969,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1248 u72 72) u96 96),(zp true [14,28,62] [] 0 0 (by decide)),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1477,(zp true [19,59,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3501,(zp false [18,30,53] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 51 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1089,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1089,Z1089⟩,⟨(R Z1780 u102 102),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1165,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1165,Z1165⟩,⟨Z2048,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z2048,Z2048⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [5,29,53] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [14,41,62] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,33] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u90 Z926 90),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1527,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1527,Z1527⟩,⟨Z2522,(zp false [20,54] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3553,(zp false [20,51,53] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 57 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1106,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1859,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1859,Z1859⟩,⟨(R Z2810 u56 56),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),(zp true [14,59] [32] 0 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1183,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1183,Z1183⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [35,59,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [28,62] [32] 0 1 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R Z1382 u28 28),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.2.1.1.1.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3375,(zp false [17,20,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z985,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z985,Z985⟩,⟨Z1578,(zp true [21,35,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3617,(zp false [29,33,54] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z183,(zp true [11,21] [16] 1 0 (by decide)),Z183,Z183⟩,⟨Z1128,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1886,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨Z2833,(zp false [5,17,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1200,(zp true [14,21,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨bk43.2.1.1.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1448 92),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3455,(zp false [17,51,53] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨Z1016,(zp true [11,21,62] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1610,(zp true [21,41,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1021,(zp true [11,26,28] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1615,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨(R Z2649 u56 56),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1134,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2872 120),(zp false [5,18,29] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z459,Z459⟩,⟨Z1206,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1206,Z1206⟩,⟨(R u43 Z2225 43),(zp false [3,17] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z758,(zp true [35,62] [32] 0 1 (by decide)),Z758,Z758⟩,⟨(R u92 Z1459 92),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3464,(zp false [18,23,29] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1044,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2681,(zp false [3,23,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z258 8),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1154,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1154,Z1154⟩,⟨Z2018,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2018,Z2018⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [22,59] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1276 u26 26),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1497,(zp true [21,22,38] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3519,(zp false [20,23,51] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 53 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1095,(zp true [11,41,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2757 u56 56),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),(zp true [14,21] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1170,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1170,Z1170⟩,⟨Z2054,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z2054,Z2054⟩,⟨(R u126 Z2989 126),(zp false [5,30,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u92 Z597 92),(zp true [28,35] [16] 1 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1345 90) 92),(zp true [19,21,26] [] 0 0 (by decide)),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R Z2294 u112 112),(zp false [6,9] [46] 0 1 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3320,(zp false [17,18,23] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z953,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3574,(zp false [23,29,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 8 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1111,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1870,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1870,Z1870⟩,⟨(R u120 Z2817 120),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u8 Z357 8),(R (zp true [19,31] [16] 0 0 (by decide)) u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1188,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1188,Z1188⟩,⟨Z2175,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z2175,Z2175⟩,⟨Z3047,(zp false [6,18,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,38] [16] 0 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1388 92),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3412,(zp false [17,23,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z992,(zp true [11,19,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1583,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1583,Z1583⟩,⟨Z2575,(zp false [3,5,30] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3637,(zp false [29,51,54] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 41 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1025,(zp true [11,26,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R Z1619 u96 96),(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2653 u56 56),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1141,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1141,Z1141⟩,⟨Z1956,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1956,Z1956⟩,⟨(R u120 Z2879 120),(zp false [5,18,54] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z480 u26 26),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u8 Z1213 8),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk107.2.1.1.1.1,(zp false [3,23] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z775,(R (R (zp true [37,47] [16] 0 0 (by decide)) u102 102) u112 112),Z775,Z775⟩,⟨Z1468,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1468,Z1468⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3489,(zp false [18,29,30] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 48 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(zp true [11,35,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1742,(zp true [22,41,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.2.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z267,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z267,Z267⟩,⟨Z1158,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2028,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),Z2028,Z2028⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [5,23,54] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1284 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3255,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨Z896,(zp true [41,62] [32] 0 0 (by decide)),Z896,Z896⟩,⟨Z1515,(zp true [21,22,62] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3531,(zp false [20,29,33] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 54 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1099,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1837,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨(R u126 Z2769 126),(zp false [5,6,29] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z340,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z340,Z340⟩,⟨Z1176,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),Z1176,Z1176⟩,⟨(R u8 Z2062 8),(R (R (zp true [35,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,39,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z608 92),(zp true [28,41] [16] 1 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3325,(zp false [17,20,23] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z960,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨(R u126 (R u90 Z1563 90) 126),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3595,(zp false [29,30,39] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1115,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨Z1879,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1879,Z1879⟩,⟨(R u120 Z2821 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u8 Z365 8),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1192,(zp true [14,21,26] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2201,(zp true [38,41,59] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u92 Z3087 92),(zp false [6,29,33] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1403,(zp true [19,28,35] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3433,(zp false [17,29,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z999,(zp true [11,21,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1587,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1587,Z1587⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 44 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u92 Z1030 92),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1623 u96 96),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u120 Z2661 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1145,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z1965,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [5,20,30] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [21,62] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u120 Z1231 120),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk107.1.2.2.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 Z3201 126),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R (R (R Z828 u72 72) u96 96) u112 112),(R (R (R Z828 u72 72) u96 96) u112 112)⟩,⟨Z1473,(zp true [19,41,62] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3496,(zp false [18,29,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1077,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1077,Z1077⟩,⟨Z1756,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1756,Z1756⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1162,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1162,Z1162⟩,⟨Z2044,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),Z2044,Z2044⟩,⟨(R u126 Z2973 126),(zp false [5,29,33] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1306,(zp true [14,38,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1519,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3542,(zp false [20,29,54] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 9 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1103,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1853,(zp true [26,35,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2787,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(zp true [35,41,62] [] 0 0 (by decide)),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z618,(zp true [28,59] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1360,(zp true [19,21,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3337,(zp false [17,20,39] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z982,(zp true [11,14,59] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1575,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨bk113.1.2.1.2.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3614,(zp false [29,33,39] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 62 3 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1125,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1883,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨Z2828,(zp false [5,17,30] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [21,28] [16] 1 0 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1197,(zp true [14,21,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2205,(zp true [38,59,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R Z3099 u128 128),(zp false [6,29,54] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z696,(R (zp true [31,59] [32] 0 0 (by decide)) u96 96),Z696,Z696⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [19,28,59] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3451,(zp false [17,29,57] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨Z1008,(zp true [11,21,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1591,(zp true [21,38,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1034,(zp true [11,28,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u64 Z1640 64),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2671 120),(zp false [3,20,30] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1149,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1996,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1996,Z1996⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [5,20,54] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z512,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z512,Z512⟩,⟨Z1254,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [38,59] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1487,(zp true [21,22,28] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨(R u49 Z2505 49),(zp false [18,30] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,(zp false [18,39,51] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 51 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1090,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1090,Z1090⟩,⟨Z1781,(zp true [26,28,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z300,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z300,Z300⟩,⟨Z1166,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),Z1166,Z1166⟩,⟨Z2049,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨(R u126 Z2983 126),(zp false [5,29,54] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [26,62] [16] 1 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk107.2.1.2.1.1,(zp false [5,51] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3274 64),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z932,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1533,(zp true [21,28,35] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3555,(zp false [23,29,30] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 57 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1107,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1862,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1862,Z1862⟩,⟨(R Z2811 u56 56),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z351 u72 72),(zp true [14,62] [16] 1 0 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1184,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1184,Z1184⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1383 u28 28),(zp true [19,22,59] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.2.1.2,(zp false [6,57] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3392,(zp false [17,23,29] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z986,(zp true [11,19,35] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1579,(zp true [21,35,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.2.1.1.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3618,(zp false [29,39,51] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,(zp true [11,21] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1130,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1887,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1887,Z1887⟩,⟨Z2839,(zp false [5,17,54] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z406,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),Z406,Z406⟩,⟨Z1201,(zp true [14,22,26] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.1.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1449 92),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3456,(zp false [18,20,23] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R u92 Z1017 92),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1611,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1611,Z1611⟩,⟨Z2626,(zp false [3,17,18] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 37 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
