import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s38636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846332147) (lf 8707718977986822127654) (lf 57349)) (node (lf 352291) (lf 1080971124496269356) (lf 352291) (lf 352291)) (node (lf 33539064487979) (lf 113261241024556) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 936823494652952584) (lf 2023623) (lf 2023623))) (node (node (lf 84122371432583) (lf 140204310388927) (lf 1153051258790969392) (lf 84122371432583)) (node (lf 97318121808009) (lf 837753103238774808) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744825) (lf 8265069196502723313736) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 8707655917696434176020) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13892837519) (lf 3424567) (lf 1153051259730493502) (lf 13892837519)) (node (lf 12819161231) (lf 1008919575893114958) (lf 12819161231) (lf 12819161231)) (node (lf 128107668971721) (lf 950356289404665892) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 828759099197292592) (lf 16577847527) (lf 16577847527))) (node (node (lf 88520954912905) (lf 3244399) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094107669) (lf 8264979101420431556638) (lf 4094107669) (lf 4094107669)) (node (lf 62128917192777) (lf 129756532932668) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 765702100633337892) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 1597579) (lf 2023607) (lf 855777391849996330) (lf 1597579)) (node (lf 1026915284114751620) (lf 864793393975787578) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738222026797) (lf 109963377180726) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843417) (lf 1153049057083326472) (lf 1843417) (lf 1843417))) (node (node (lf 7379454317793297612932) (lf 3195139) (lf 8707800049377184710706) (lf 7379454317793297612932)) (node (lf 10994736881380184383522) (lf 1144001176435408926) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1614019) (lf 139651667968076) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 855765297222090772) (lf 1892581) (lf 1892581))) (node (node (lf 14027202705) (lf 3342661) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333661736) (lf 6715371531134182948888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8634004080183119200394) (lf 950352991003951142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 101165807665208) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2080595987) (lf 3473791) (lf 2080595987) (lf 2080595987)) (node (lf 93694038668630720082395158) (lf 131951999451166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579089) (lf 7674485120582419595272) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 801730897652367396) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1351813) (lf 16443580601) (lf 9003074050948594499626) (lf 1351813)) (node (lf 1384489) (lf 1144019869408149568) (lf 1384489) (lf 1384489)) (node (lf 12953575611) (lf 109963645616186) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 1062927584633257998) (lf 2056413) (lf 2056413))) (node (node (lf 1417355) (lf 3375385) (lf 9002893914660080746552) (lf 1417355)) (node (lf 59926403964965) (lf 1080958478233501740) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 140751649439752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 828752502127525924) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 9371810764144247308312) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906611405) (lf 1098994318964588586) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 1044939577892864062) (lf 7449976939) (lf 7449976939))) (node (node (lf 14832378005) (lf 878294296514854936) (lf 14832378005) (lf 14832378005)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1098968476816998436) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 10134610055) (lf 17114816747) (lf 140749300006960) (lf 10134610055)) (node (lf 57727112224777) (lf 13826023502) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551833759) (lf 8265060184905422045248) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 140748226986004) (lf 15101305045) (lf 15101305045))) (node (node (lf 1215988393071165446) (lf 3211559) (lf 1062963868517138492) (lf 1215988393071165446)) (node (lf 11879669927) (lf 1008911879311720512) (lf 11879669927) (lf 11879669927)) (node (lf 48933166948361) (lf 116010826072120) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 1062940782262845478) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671546503) (lf 3195235) (lf 10671546503) (lf 10671546503)) (node (lf 837769598262853778) (lf 8264898036627138740254) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 113813078204559) (lf 1098994319501459506) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144652) (lf 1071986464424575084) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10805829785) (lf 900827138461597726) (lf 10805829785) (lf 10805829785)) (node (lf 3825541145) (lf 8855392010868080934952) (lf 3825541145) (lf 3825541145)) (node (lf 778263) (lf 8560054936911655288840) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 1153051257985663012) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9224480056519836713138) (lf 1153051258119880742) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 13087637548) (lf 1400995) (lf 1400995)) (node (lf 138001528610995) (lf 131952938975276) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 140746615652360) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370119) (lf 9445881518900173848766) (lf 7231952437086679138354) (lf 110511187370119)) (node (lf 128104447385737) (lf 954846693550620696) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115288670369) (lf 116561655005256) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 801722101559345172) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456911) (lf 3506491) (lf 9003074065242245660740) (lf 11879456911)) (node (lf 855780697633505422) (lf 1080987065535823968) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8560262142083443769540) (lf 1004403882979688484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 936845490254381104) (lf 15503777959) (lf 15503777959))) (node (node (lf 119309428007061) (lf 3482023) (lf 119309428007061) (lf 119309428007061)) (node (lf 7852204053) (lf 7600923336363444011038) (lf 7852204053) (lf 7852204053)) (node (lf 123709085573325) (lf 17181597756) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573222) (lf 8707628904894762926116) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 1089541) (lf 17114783927) (lf 1062942977796046890) (lf 1089541)) (node (lf 10847144904496058220550) (lf 1080971125435793466) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (node (lf 1777817) (lf 828750301896310798) (lf 1777817) (lf 1777817))) (node (node (lf 2885804043) (lf 3293443) (lf 1153055656971763762) (lf 2885804043)) (node (lf 11611234443) (lf 900812294115098664) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 131955623329876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 140747420958740) (lf 1876131) (lf 1876131))) (node (node (lf 7674638256168252850312) (lf 3457353) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11216124835161333661736) (lf 8264898033328603856920) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12249052440094493458500) (lf 1044957720237375526) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175145189) (lf 1062950677867495480) (lf 16175145189) (lf 16175145189))) (node (node (lf 1269907) (lf 107214597963811) (lf 1269907) (lf 1269907)) (node (lf 105015777091763) (lf 7084369471799921393704) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353681) (lf 792721504474628104) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 828752495416639524) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221798021) (lf 17248755897) (lf 7674647272159237783600) (lf 13221798021)) (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372703) (lf 9371873833230728282170) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 738678309751390228) (lf 1826971) (lf 1826971))) (node (node (lf 11611021445) (lf 3490073) (lf 8707908139066776682552) (lf 11611021445)) (node (lf 59927477755949) (lf 1008906381753581622) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 936838893184614436) (lf 7047258149) (lf 7047258149))) (node (node (lf 14295408773) (lf 3408215) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607913) (lf 8855392002071987912728) (lf 132504104607913) (lf 132504104607913)) (node (lf 61028197556239) (lf 122607358148656) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 140750240350270) (lf 16040960235) (lf 16040960235))) (node (node (lf 1302559) (lf 878307490654584856) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 9371810772940340330536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 8707601867903835865096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 9002866882067200196644) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13356032135) (lf 1144052310303654074) (lf 7674728336952530599984) (lf 13356032135)) (node (lf 57728185999369) (lf 1144030866671910996) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260921) (lf 8855365002464456196160) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810645) (lf 738671706776043540) (lf 1810645) (lf 1810645))) (node (node (lf 9961593097067773902854) (lf 3162411) (lf 1071984262045827132) (lf 9961593097067773902854)) (node (lf 12819243175) (lf 918844284810657864) (lf 12819243175) (lf 12819243175)) (node (lf 99135164195684672269221896) (lf 116011228725310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 792727003643379754) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (node (lf 8929061901273685835922) (lf 8264916051025648255006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125265038) (lf 1004407182856798264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 140753864228980) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88521357598865) (lf 10940039198) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526455) (lf 9371954888128416448552) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038938879508502) (lf 7674638242969750470664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314385) (lf 6789194543922755797030) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 1335429) (lf 16443547861) (lf 9002803834970951778346) (lf 1335429)) (node (lf 6778363941) (lf 878307492667850806) (lf 6778363941) (lf 6778363941)) (node (lf 138001260109995) (lf 8264979114614571089974) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 1153025967338799112) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187370117) (lf 17249067201) (lf 855781789896507442) (lf 110511187370117)) (node (lf 128105521160329) (lf 1143997877900525592) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194036617376) (lf 139651399532616) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8302034753247350751392) (lf 1153019371074240532) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114908697059465) (lf 3440961) (lf 1153049061915164752) (lf 114908697059465)) (node (lf 1071961176731336846) (lf 1144046256412147824) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8560262142083443769480) (lf 1004407181514620964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 1098975076840013872) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 119309428007049) (lf 3449251) (lf 119309428007049) (lf 119309428007049)) (node (lf 7852040213) (lf 9371810767442782191646) (lf 7852040213) (lf 7852040213)) (node (lf 114912858284177) (lf 1044951124778221630) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584176538450182222) (lf 7010555471708161441828) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 2483200005) (lf 16577896633) (lf 8707718980185845383210) (lf 2483200005)) (node (lf 11342766215) (lf 1144021520219095098) (lf 11342766215) (lf 11342766215)) (node (lf 35738356211743) (lf 7527136375461634375738) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 738668408241160206) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 3211529) (lf 1062950674377441336) (lf 1400971)) (node (lf 12550758539) (lf 1008898685172187176) (lf 12550758539) (lf 12550758539)) (node (lf 97926681115943859833552900) (lf 139654083887216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1153035863748902932) (lf 1892515) (lf 1892515))) (node (node (lf 12013723795) (lf 3359055) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8264961083723387158552) (lf 16174686381) (lf 16174686381)) (node (lf 13758980293) (lf 950357389318963242) (lf 13758980293) (lf 13758980293)) (node (lf 15638241449) (lf 107762877497404) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671579275) (lf 107214867136570) (lf 10671579275) (lf 10671579275)) (node (lf 105015777091751) (lf 9371765736944066543656) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906966672) (lf 1044923083607834632) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 9002839860469435924516) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617319431) (lf 1153056760913395896) (lf 8707691961886615994416) (lf 2617319431)) (node (lf 31338833174537) (lf 13423370312) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819325111) (lf 131953878499386) (lf 12819325111) (lf 12819325111)) (node (lf 2056395) (lf 801728704534691860) (lf 2056395) (lf 2056395))) (node (node (lf 1417349) (lf 3490079) (lf 1062953972912341052) (lf 1417349)) (node (lf 11611234469) (lf 900822189719748666) (lf 11611234469) (lf 11611234469)) (node (lf 15503843527) (lf 122605479100436) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 1098968479770247204) (lf 7852564549) (lf 7852564549))) (node (node (lf 3691192343) (lf 3375457) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1044957720908464176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 1044949473497514064) (lf 16846282987) (lf 16846282987))) (node (node (lf 10551960982613777367054) (lf 10939990040) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 7010510420318724866056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 1153029267752779812) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 40133852209157) (lf 14093884496544365527102) (lf 8707800048277673082928) (lf 40133852209157)) (node (lf 128104447402149) (lf 1144037463741677664) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568176) (lf 123158187999296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 1153011674492731412) (lf 1040479) (lf 1040479))) (node (node (lf 9731956871) (lf 3326251) (lf 1099008059235991612) (lf 9731956871)) (node (lf 16040583345) (lf 1080973871396290632) (lf 16040583345) (lf 16040583345)) (node (lf 128107132035271) (lf 122609506451536) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 855777398426681386) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573028832560988180) (lf 3342697) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7852204083) (lf 7379517371482252951582) (lf 7852204083) (lf 7852204083)) (node (lf 53331750412365) (lf 1062972119954849848) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 747687702123823140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15100813465) (lf 878307491728326696) (lf 15100813465) (lf 15100813465)) (node (lf 106115288604825) (lf 102266124582956) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023641) (lf 6789203534629336137736) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014928) (lf 801731997163995174) (lf 9445818464107210014928) (lf 9445818464107210014928))))) (node (node (node (node (lf 1335431) (lf 8523800631) (lf 828755793951522858) (lf 1335431)) (node (lf 774711505958748292) (lf 12215148598) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1126004372998013082) (lf 8265006136212335362102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 8781587002582412951560) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261243017) (lf 17248821441) (lf 140749434224690) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 900806796556959774) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933327044768) (lf 116561923440716) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 843877) (lf 7674674278363839266836) (lf 843877) (lf 843877))) (node (node (lf 11879456905) (lf 3178821) (lf 8781713156148537688168) (lf 11879456905)) (node (lf 62125695672361) (lf 7379409281792660979736) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893214411) (lf 1062972118612672548) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 855781796473192498) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7969822186296669536392) (lf 3359103) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772796967) (lf 8855392005370522796062) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 1062965524495695952) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 8707655926492527198244) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 10000343173) (lf 17248985321) (lf 8707800044979138199594) (lf 10000343173)) (node (lf 15503646887) (lf 1008913531800387648) (lf 15503646887) (lf 15503646887)) (node (lf 69823216705591) (lf 8855301948771138011194) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 8707628892800135020558) (lf 1007643) (lf 1007643))) (node (node (lf 11476885643) (lf 3162383) (lf 7674701319752812838968) (lf 11476885643)) (node (lf 26941055131685) (lf 900814493138354220) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111478853765) (lf 1004399483054063624) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 747687708834709540) (lf 1990851) (lf 1990851))) (node (node (lf 1677893651) (lf 3244369) (lf 1677893651) (lf 1677893651)) (node (lf 12953460881) (lf 102264782405656) (lf 12953460881) (lf 12953460881)) (node (lf 15906513101) (lf 950367284923760682) (lf 15906513101) (lf 15906513101)) (node (lf 132506789159081) (lf 130852622024764) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10805797013) (lf 1335440) (lf 10805797013) (lf 10805797013)) (node (lf 105015642841255) (lf 102265856147496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 6272631650169745866760) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 936838887815741476) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 9597689991) (lf 2056315) (lf 936845484885508144) (lf 9597689991)) (node (lf 26940786647049) (lf 13691543628) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325179) (lf 8265042170506912530496) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 936836693356052500) (lf 1810525) (lf 1810525))) (node (node (lf 918828891648376964) (lf 3227941) (lf 1044942872669356092) (lf 918828891648376964)) (node (lf 130304007577765) (lf 12483428410) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 116009483894820) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 91270203015206) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893319) (lf 3490145) (lf 10268893319) (lf 10268893319)) (node (lf 102816619585683) (lf 6862945487022662680606) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 140751649767472) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 140751448309840) (lf 15772246187) (lf 15772246187))) (node (node (lf 8191210140627843104918) (lf 878301993499017246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558569) (lf 7822347321140702724136) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 1153012773199069192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363505) (lf 8707908128071660404772) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 9740205152082650513412) (lf 141304358985919) (lf 8781695110963702595632) (lf 9740205152082650513412)) (node (lf 101716168335497) (lf 17046986878) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047669808) (lf 7600977402648716738632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 6567833605142233874452) (lf 2089183) (lf 2089183))) (node (node (lf 10671480971) (lf 3309873) (lf 8707800055974254477374) (lf 10671480971)) (node (lf 16040419495) (lf 1008918476381487180) (lf 16040419495) (lf 16040419495)) (node (lf 114912455598217) (lf 130856044986478) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1062942981286101034) (lf 16040927463) (lf 16040927463))) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (node (lf 3422855189) (lf 7084387480700872769566) (lf 3422855189) (lf 3422855189)) (node (lf 62128917192783) (lf 116011630624828) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218401956012) (lf 8707610890496253411364) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 106113677861009) (lf 11275624488) (lf 106113677861009) (lf 106113677861009)) (node (lf 864792845495894168) (lf 109962706092076) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728663) (lf 8560117987306438590472) (lf 1728663) (lf 1728663)) (node (lf 9445818464106941382832) (lf 855775192826740774) (lf 9445818464106941382832) (lf 9445818464106941382832)))))) (node (node (node (node (node (lf 90117) (lf 16443662515) (lf 1153025969352065062) (lf 90117)) (node (lf 417827) (lf 11543085091) (lf 417827) (lf 417827)) (node (lf 34638576115755) (lf 116559775957036) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 1044909887320457224) (lf 1630359) (lf 1630359))) (node (node (lf 92918464454791) (lf 9445881521099734106334) (lf 1153055656837546032) (lf 92918464454791)) (node (lf 128104984289445) (lf 864774701003046936) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691323553) (lf 8855365006862502707272) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348696) (lf 9002803822876323872788) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7600770206283894702214) (lf 3506487) (lf 1153052359242137662) (lf 7600770206283894702214)) (node (lf 16040583335) (lf 1080977169931173966) (lf 16040583335) (lf 16040583335)) (node (lf 119311039013001) (lf 1004399484933111844) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 96767761154096) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715631349909) (lf 3342703) (lf 101715631349909) (lf 101715631349909)) (node (lf 7852236857) (lf 8855274911780210950174) (lf 7852236857) (lf 7852236857)) (node (lf 12396716465226540220488) (lf 129757338239036) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438324303) (lf 7010528450110397169700) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1335443) (lf 17114783987) (lf 882798990016872490) (lf 1335443)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 4094124077) (lf 7600977392753112088630) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 1153051256106614792) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 8781587025672157134898) (lf 7379454317793767399558)) (node (lf 10994736873683535806474) (lf 819747500822282280) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630403) (lf 8855446074954330406990) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1044916484390223892) (lf 1925349) (lf 1925349))) (node (node (lf 114909770817673) (lf 3375433) (lf 114909770817673) (lf 114909770817673)) (node (lf 1369155862660481064) (lf 7084306412609045069848) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1679437) (lf 1004399485067329574) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 855785095008075832) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080595979) (lf 3506559) (lf 2080595979) (lf 2080595979)) (node (lf 93696104730989123407855654) (lf 9372026940224896368670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 7674512142180183867400) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 7010564478907416199204) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1613957) (lf 16443449529) (lf 1153051258388316202) (lf 1613957)) (node (lf 26940786663461) (lf 1144021520621748288) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 9371846811632964010042) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 140747018305550) (lf 1810587) (lf 1810587))) (node (node (lf 1679499) (lf 3408153) (lf 8560226100085774745656) (lf 1679499)) (node (lf 59927477723179) (lf 11543904300) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412634141899923931268) (lf 140752454746120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 90170691387428) (lf 7315726437) (lf 7315726437))) (node (node (lf 14295408787) (lf 3473749) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 109961363914776) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 140751649718314) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 1062953976402378814) (lf 7315742763) (lf 7315742763))) (node (node (lf 1810593) (lf 878296495538143256) (lf 1810593) (lf 1810593)) (node (lf 135802505322663) (lf 8265006128515753967656) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 7231862342004387381256) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 140748494700580) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 11208351879) (lf 17114816699) (lf 7674701315354766327856) (lf 11208351879)) (node (lf 31339370061833) (lf 1008922877850550356) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325151) (lf 8855355995265201438784) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 6493992585651732906004) (lf 15101305037) (lf 15101305037))) (node (node (lf 1216014781350232070) (lf 3227943) (lf 1071971067906097212) (lf 1216014781350232070)) (node (lf 12819243179) (lf 1080969473349779520) (lf 12819243179) (lf 12819243179)) (node (lf 57729259970569) (lf 122607895838776) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1071947981517602854) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282224791) (lf 3228003) (lf 12282224791) (lf 12282224791)) (node (lf 1089973376620322978) (lf 8855193846986918133790) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125297862) (lf 1099000916571226162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144620) (lf 1099008062188847212) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10805829777) (lf 918841536971112478) (lf 10805829777) (lf 10805829777)) (node (lf 35737953443865) (lf 116559507521576) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 8707628889501600137224) (lf 974919) (lf 974919)) (node (lf 141303419347153) (lf 1153052357497307172) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 1106053) (lf 2007157) (lf 6789194546121779052586) (lf 1106053)) (node (lf 1466531) (lf 837769597188259894) (lf 1466531) (lf 1466531)) (node (lf 105015911211163) (lf 139649520484396) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 7674701293364533772296) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261111943) (lf 9408965512754617893054) (lf 8707691962986127622194) (lf 110512261111943)) (node (lf 101716705222793) (lf 1008889889079164952) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695665) (lf 8855446071655795523656) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 7010564470111323176980) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 14026940559) (lf 3195197) (lf 1153051260133146692) (lf 14026940559)) (node (lf 1071961176731369638) (lf 15033565280) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7969930299079227113608) (lf 116009483075620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1044931881311469616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 101715631349897) (lf 3506545) (lf 101715631349897) (lf 101715631349897)) (node (lf 4093943829) (lf 8265006123018195828766) (lf 4093943829) (lf 4093943829)) (node (lf 132505178595533) (lf 17180647484) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143666995278) (lf 1153014974101405732) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1409359877) (lf 16577781943) (lf 1071950177185005610) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 12483584058) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244535) (lf 9371954895824997842998) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 87970460172302) (lf 761931) (lf 761931))) (node (node (lf 5033287691) (lf 3350935) (lf 855785088431390776) (lf 5033287691)) (node (lf 15772000427) (lf 918826692624613416) (lf 15772000427) (lf 15772000427)) (node (lf 55530505183301) (lf 139652204838996) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 9002866873271107174420) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 92369177608216) (lf 11879686313) (lf 11879686313)) (node (lf 12249124504285802504266) (lf 140752454991910) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789388489) (lf 1098979474886524984) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1269899) (lf 107212988088350) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 7379517376979811090472) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906966728) (lf 828750301493657608) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718415) (lf 7674674287159932289060) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1105927) (lf 15638143161) (lf 828759092486406192) (lf 1105927)) (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575583) (lf 116560715481146) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 747685509006147604) (lf 1728715) (lf 1728715))) (node (node (lf 1417361) (lf 3522841) (lf 1153049060304551992) (lf 1417361)) (node (lf 59927477723173) (lf 12214992950) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893181639) (lf 950356288330924052) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 1044925284241702948) (lf 7852630117) (lf 7852630117))) (node (node (lf 954846693886673028) (lf 3424599) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030800529) (lf 116558433779736) (lf 132503030800529) (lf 132503030800529)) (node (lf 61028197523471) (lf 950363986791481392) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846266603) (lf 936856485370658884) (lf 16846266603) (lf 16846266603))) (node (node (lf 10551960965571011592206) (lf 900827138058944536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076626847213796245654) (lf 7527172394363048755240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 1153011673687425032) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 1153025969217847332) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 7305658333200028598407) (lf 2089087) (lf 8560172052492199690288) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 1080987068958376032) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260913) (lf 113262583201856) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810637) (lf 7010501419716539875348) (lf 1810637) (lf 1810637))) (node (node (lf 87420906365067) (lf 3195179) (lf 1099005860212703292) (lf 87420906365067)) (node (lf 11879637135) (lf 927851484065415240) (lf 11879637135) (lf 11879637135)) (node (lf 99135754527527676485877768) (lf 122608298491966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 801734202898137130) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31337759285257) (lf 3211625) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094107699) (lf 94568603549726) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092016033906830) (lf 950367285863284792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 6272640672762163413028) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 106113677910161) (lf 13087522846) (lf 106113677910161) (lf 106113677910161)) (node (lf 101717107875993) (lf 131952670539816) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777875) (lf 8560081958509419560968) (lf 1777875) (lf 1777875)) (node (lf 141303419314353) (lf 792724797909237798) (lf 141303419314353) (lf 141303419314353))))) (node (node (node (node (lf 1597573) (lf 134706416615636) (lf 1153018273038991402) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855786745484361882) (lf 102266795671606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288921) (lf 7674728314962298044424) (lf 6510288921) (lf 6510288921))) (node (node (lf 92919001391241) (lf 141304358904033) (lf 1044932977064640562) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 756691608480841758) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231119024) (lf 8265069198701746569292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9445746397716005191840) (lf 828743699323617300) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 114909770817679) (lf 3506497) (lf 8781713142954398154832) (lf 114909770817679)) (node (lf 1071961176328683662) (lf 17046831230) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8560262142083443753096) (lf 1004417077119418404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040680) (lf 140749300826160) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363716799950966112276) (lf 7822320294045380313118) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132506252353743) (lf 1044957721847988286) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 7231916400593078714404) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 4630683653) (lf 17249001705) (lf 7674728333653995716650) (lf 4630683653)) (node (lf 15503532199) (lf 900827140743299136) (lf 15503532199) (lf 15503532199)) (node (lf 69823350956087) (lf 7600923351756606799930) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 8707601871202370748430) (lf 679963) (lf 679963))) (node (node (lf 1663115) (lf 3227913) (lf 1071957873766400056) (lf 1663115)) (node (lf 15772115115) (lf 1080956279210246184) (lf 15772115115) (lf 15772115115)) (node (lf 117111747322053) (lf 1004392885984198664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1153049057888632852) (lf 1990891) (lf 1990891))) (node (node (lf 12013756563) (lf 3440975) (lf 12013756563) (lf 12013756563)) (node (lf 12953460905) (lf 100065759117336) (lf 12953460905) (lf 12953460905)) (node (lf 15906480331) (lf 950360687853895722) (lf 15906480331) (lf 15906480331)) (node (lf 128108474212521) (lf 114359947362364) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12550660251) (lf 107215269789760) (lf 12550660251) (lf 12550660251)) (node (lf 105015777091735) (lf 7084387486198430908456) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906933904) (lf 1062937482117349384) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 1153022670682914852) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4764803079) (lf 1108019664322756792) (lf 1153022671488221232) (lf 4764803079)) (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309471) (lf 139650460008506) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 828750302298963988) (lf 1663131) (lf 1663131))) (node (node (lf 1679493) (lf 3522847) (lf 1098982770468175932) (lf 1679493)) (node (lf 130303739125925) (lf 927843787484020794) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893165191) (lf 1004417076045676564) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 140748495519780) (lf 7852564517) (lf 7852564517))) (node (node (lf 3691241495) (lf 3408225) (lf 3691241495) (lf 3691241495)) (node (lf 3959873587) (lf 131951596797976) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929432590) (lf 1062965522348212272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1062963872007028816) (lf 16040943819) (lf 16040943819))) (node (node (lf 105014166282391) (lf 13087473688) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362543159) (lf 9371846801737359360040) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 7674593206973476683784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 8560226089090658467876) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 40134926082057) (lf 14093884494345342271550) (lf 8781587024572645507120) (lf 40134926082057)) (node (lf 101716705222823) (lf 16107462768) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208975238779568176) (lf 9371954901322555981888) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778271) (lf 6494019607249497178132) (lf 778271) (lf 778271))) (node (node (lf 10671497359) (lf 3178801) (lf 140753326932028) (lf 10671497359)) (node (lf 16040468623) (lf 13422952520) (lf 16040468623) (lf 16040468623)) (node (lf 114912455614601) (lf 127557510103144) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 882798996190953514) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573028832560988168) (lf 3178861) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094058533) (lf 8264961087021922041886) (lf 4094058533) (lf 4094058533)) (node (lf 62127843434573) (lf 1098994319904112696) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152652) (lf 7010510435711887654948) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12953329809) (lf 900827139132686376) (lf 12953329809) (lf 12953329809)) (node (lf 12953526441) (lf 105564659515436) (lf 12953526441) (lf 12953526441)) (node (lf 1777815) (lf 7674647250169005228040) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014896) (lf 828753594928267302) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 1597575) (lf 2023667) (lf 7010591503803715354666) (lf 1597575)) (node (lf 1026915284316102818) (lf 13087719478) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1126002723126591642) (lf 105565330604086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777877) (lf 9002947931467330224136) (lf 1777877) (lf 1777877))) (node (node (lf 6198790635083801870468) (lf 141303419248833) (lf 8707718984583891894322) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 1008893187614048286) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027619828400288) (lf 8855446073854818779212) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 876645) (lf 8707691946493453205524) (lf 876645) (lf 876645))) (node (node (lf 14026940553) (lf 3195205) (lf 1153051262549065832) (lf 14026940553)) (node (lf 62126769446957) (lf 8264852997332330070040) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772262603) (lf 1099000915631702052) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960214593576) (lf 936846589766008882) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930791) (lf 116558836432926) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 1099000918584492112) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 9002803831672416895012) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 11074084997) (lf 17248985305) (lf 1153035865225297962) (lf 11074084997)) (node (lf 15503515783) (lf 1080971125838446656) (lf 15503515783) (lf 15503515783)) (node (lf 69823216705567) (lf 105565599039546) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 828740400788733966) (lf 1827037) (lf 1827037))) (node (node (lf 13624500363) (lf 3211535) (lf 8560145035292481929272) (lf 13624500363)) (node (lf 33538393350187) (lf 918828891647868972) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377247941) (lf 1004403881100640264) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 765702107344224292) (lf 1990819) (lf 1990819))) (node (node (lf 5704425491) (lf 3293521) (lf 5704425491) (lf 5704425491)) (node (lf 16174817457) (lf 9371783742546483036184) (lf 16174817457) (lf 16174817457)) (node (lf 130306960629957) (lf 1044951123436044330) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 134151156957244) (lf 15638012073) (lf 15638012073))) (node (node (lf 1319067) (lf 1179715) (lf 1319067) (lf 1319067)) (node (lf 105015642841239) (lf 9371783751342576058408) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 1044925280483246116) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10134560903) (lf 8523833459) (lf 1044931877553012784) (lf 10134560903)) (node (lf 57727649128485) (lf 13691805772) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866527) (lf 8855337980866691924032) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 1044923084413141012) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3309861) (lf 1062957271447273532) (lf 1171471)) (node (lf 15906250925) (lf 900825488254632000) (lf 15906250925) (lf 15906250925)) (node (lf 40136939708425) (lf 122606553661476) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 855775199403425830) (lf 15638241477) (lf 15638241477))) (node (node (lf 12282175639) (lf 3514795) (lf 12282175639) (lf 12282175639)) (node (lf 133603213631667) (lf 7084306415907579953182) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967751) (lf 140752455073840) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 1062977066146562152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 8191210140627843104910) (lf 837759151492251678) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35737953558553) (lf 8265069178910537269288) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 765686707470549000) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 1153049058962374692) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 79791760605869319544422404) (lf 141304358887615) (lf 1153049059767681072) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 17047249022) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187618913452080) (lf 8265060189303468556360) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826975) (lf 6789194534027151147028) (lf 1826975) (lf 1826975))) (node (node (lf 13892706443) (lf 3506485) (lf 8781587032269226901566) (lf 13892706443)) (node (lf 12819193999) (lf 1080976070419546188) (lf 12819193999) (lf 12819193999)) (node (lf 128107668906181) (lf 1004393987374891044) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1098971778305130538) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520954929289) (lf 3342701) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852154917) (lf 7379535385880762466334) (lf 7852154917) (lf 7852154917)) (node (lf 53331750395977) (lf 122609505796156) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 1153012775078117412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 8265006124671624741008) (lf 13087604776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1531963) (lf 8855355984270085161004) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 8707691939896383438856) (lf 1827015) (lf 1827015)) (node (lf 9445818463007429755056) (lf 1044926379994873894) (lf 9445818463007429755056) (lf 9445818463007429755056)))))) (node (node (node (node (node (lf 90119) (lf 16577880243) (lf 8560226090190170095654) (lf 90119)) (node (lf 1351843) (lf 11544059948) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550665754) (lf 123156845821996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 1062924286098374664) (lf 2023575) (lf 2023575))) (node (node (lf 110510650499207) (lf 9445881521099733975230) (lf 828760191998033970) (lf 110510650499207)) (node (lf 101716168319113) (lf 900803498022076440) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744817) (lf 113263120072776) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348688) (lf 1153018271562596372) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731956873) (lf 3359035) (lf 1153055657777070142) (lf 9731956873)) (node (lf 16040386703) (lf 13825605710) (lf 16040386703) (lf 16040386703)) (node (lf 128107132035209) (lf 1004400584444756004) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 855780696961564720) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094446217) (lf 3375473) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825508373) (lf 102265185058846) (lf 3825508373) (lf 3825508373)) (node (lf 12396716473473078771784) (lf 134154579509308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438291535) (lf 7674611236765148987428) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1597587) (lf 16577880247) (lf 936842186350624810) (lf 1597587)) (node (lf 10846928731713944436742) (lf 900827140340645946) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 1777865) (lf 738678309348737038) (lf 1777865) (lf 1777865))) (node (node (lf 7379454317793767399556) (lf 3227907) (lf 1153035865762168882) (lf 7379454317793767399556)) (node (lf 10994736881380117200906) (lf 837761899331797032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663171) (lf 123159127523406) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1062930883168141332) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559497) (lf 3408201) (lf 114910844559497) (lf 114910844559497)) (node (lf 1369155863667154988) (lf 7600815246673852039192) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 59928820162629) (lf 1004403883113906214) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 936849888300892216) (lf 15638257833) (lf 15638257833))) (node (node (lf 3959676955) (lf 3539327) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 738678308946083848) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 9002812838871671652388) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11074183301) (lf 17248887001) (lf 6789203556619568693296) (lf 11074183301)) (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117051) (lf 112162668904506) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 8707718964792682594318) (lf 1827019) (lf 1827019))) (node (node (lf 13758734475) (lf 3424537) (lf 8707800052675719594040) (lf 13758734475)) (node (lf 33538393350181) (lf 837769595913191478) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 950340894765252622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 855774099891798052) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876933) (lf 3490133) (lf 10268876933) (lf 10268876933)) (node (lf 132503030833297) (lf 112160387203096) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695823) (lf 1004403883784994864) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1071961175657136190) (lf 7449960491) (lf 7449960491))) (node (node (lf 1810581) (lf 878301993096364056) (lf 1810581) (lf 1810581)) (node (lf 7010591510958326464662) (lf 8855301938875533361192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 7674584199774221926408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 8560145024297365651492) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 13355835527) (lf 16846315707) (lf 8707718983484380266544) (lf 13355835527)) (node (lf 57728186064937) (lf 1080980471888609364) (lf 57728186064937) (lf 57728186064937)) (node (lf 9371810785588751548574) (lf 112163071557696) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843421) (lf 6567779561946705330196) (lf 1843421) (lf 1843421))) (node (node (lf 1216014782356905994) (lf 3309863) (lf 140751447654460) (lf 1216014782356905994)) (node (lf 11879669903) (lf 12886081600) (lf 11879669903) (lf 11879669903)) (node (lf 57729796874249) (lf 14161281084) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1098969579281874982) (lf 16443547845) (lf 16443547845))) (node (node (lf 12282159239) (lf 3309923) (lf 12282159239) (lf 12282159239)) (node (lf 1089971177395601554) (lf 92369580261406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191291231262545068174) (lf 140752455090226) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 140753327358060) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12953329823) (lf 1008913529518686238) (lf 12953329823) (lf 12953329823)) (node (lf 106115288719529) (lf 8855446054063609479208) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 792708305234821128) (lf 581655) (lf 581655)) (node (lf 141303419347121) (lf 1153055656032239652) (lf 141303419347121) (lf 141303419347121))))) (node (node (node (node (lf 1138821) (lf 7852679253) (lf 792726996932493354) (lf 1138821)) (node (lf 1351717) (lf 878304194132918326) (lf 1351717) (lf 1351717)) (node (lf 138001528610987) (lf 7084387493895012302902) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 8560145008904202862600) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432581) (lf 17249067249) (lf 9002839868166017318962) (lf 84122371432581)) (node (lf 128105521225897) (lf 1080947483117223960) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695649) (lf 123158724870216) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 8707664924895688933396) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 88520417992841) (lf 3350935) (lf 8707908152260916215888) (lf 88520417992841)) (node (lf 1071953479747289230) (lf 1144037460319125600) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8560226109437932765320) (lf 122606552842276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1062946279820984368) (lf 1908841) (lf 1908841))) (node (node (lf 119307817394313) (lf 3391859) (lf 119307817394313) (lf 119307817394313)) (node (lf 7852236837) (lf 8855301933377975222302) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573321) (lf 17181696060) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573198) (lf 6789194542823244169252) (lf 13503584177088541573198) (lf 13503584177088541573198)))) (node (node (node (lf 2483101701) (lf 17249001717) (lf 1098971775351881770) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 13087752250) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356244511) (lf 131953610063926) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 1062937482520002574) (lf 1007709) (lf 1007709))) (node (node (lf 1171595) (lf 3547567) (lf 936849882932019256) (lf 1171595)) (node (lf 102815948431499) (lf 927833891879370792) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1153025968144105492) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 94568200896536) (lf 12953460909) (lf 12953460909)) (node (lf 14027432139) (lf 950356289807319082) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388457) (lf 140749837697080) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1532059) (lf 107214598701110) (lf 1532059) (lf 1532059)) (node (lf 101717107957911) (lf 7600878305864728363048) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265082710607389065360) (lf 87970057519112) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762366017742) (lf 8560118002699601379364) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1006706695) (lf 1153056760913527000) (lf 7674674293757002055728) (lf 1006706695)) (node (lf 26940786663433) (lf 1080973874818842696) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114341567) (lf 123157785346106) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 765699907515662356) (lf 2056403) (lf 2056403))) (node (node (lf 1679505) (lf 3359007) (lf 9003074058645175894072) (lf 1679505)) (node (lf 97318390292645) (lf 1144014370574942262) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503794375) (lf 1004403881905946644) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1062939682751217700) (lf 7315693637) (lf 7315693637))) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 9371900836136794882072) (lf 132504104607889) (lf 132504104607889)) (node (lf 100949364644900102929465414) (lf 950367285326413872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 1062957274937262148) (lf 15906726091) (lf 15906726091))) (node (node (lf 10551960982613777399830) (lf 1008913529116033048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653869361651826838) (lf 7822320299542938452008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 6494001586253917896712) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 7674728330355460833316) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1122313) (lf 14093884496544902529118) (lf 8707746005082144538672) (lf 1122313)) (node (lf 101716168335525) (lf 15033720928) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356228145) (lf 9371873836529263165504) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 8707601874500905631764) (lf 794719) (lf 794719))) (node (node (lf 9731956875) (lf 3244331) (lf 140753058463804) (lf 9731956875)) (node (lf 16040468647) (lf 954873081829687368) (lf 16040468647) (lf 16040468647)) (node (lf 128106595147973) (lf 116011631378500) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 828755800662409258) (lf 1892455) (lf 1892455))) (node (node (lf 10330428896601853558792) (lf 3228009) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825623077) (lf 6863008537417445982238) (lf 3825623077) (lf 3825623077)) (node (lf 1712209) (lf 1004417078461595704) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 6494001601647080685604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805780625) (lf 1144003926154002462) (lf 10805780625) (lf 10805780625)) (node (lf 12416639145) (lf 139649252048936) (lf 12416639145) (lf 12416639145)) (node (lf 1827033) (lf 8707655911099364409352) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 8560081975002093977638) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 801734196187250730) (lf 1138823)) (node (lf 95119098552453) (lf 918841538581725238) (lf 95119098552453) (lf 95119098552453)) (node (lf 1126004372998078634) (lf 9371783759039157452854) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 8560226073697495678984) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187435657) (lf 17248952545) (lf 1062947375842558002) (lf 110511187435657)) (node (lf 8560118009301034123428) (lf 837756401773658142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231119008) (lf 8855365009061525962828) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 7010591491709087449108) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 114910844559503) (lf 3522881) (lf 1153051260938453072) (lf 114910844559503)) (node (lf 1450033) (lf 6862900447727854010392) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 1044957720103157796) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 828760198708920370) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 1098994320306765886) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 7674638258362913259556) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 4630814725) (lf 17249001657) (lf 8560172049193664806954) (lf 4630814725)) (node (lf 100616656707719) (lf 918841539252813888) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956063) (lf 7822284280641524072506) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 1153011674090078222) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 3293449) (lf 1098979471933276216) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 11275468840) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125907840344261) (lf 1004393985495842824) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 9003074038853966594068) (lf 1925315) (lf 1925315))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879653521) (lf 7084387477402337886232) (lf 11879653521) (lf 11879653521)) (node (lf 14027432133) (lf 116009885728810) (lf 14027432133) (lf 14027432133)) (node (lf 16175145161) (lf 127554087092284) (lf 16175145161) (lf 16175145161))) (node (node (lf 12550627475) (lf 123158389719136) (lf 12550627475) (lf 12550627475)) (node (lf 101717107859607) (lf 7379535391378320605224) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 140748226887688) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 855774093315112996) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2617368583) (lf 1153056760108089528) (lf 855780690384879664) (lf 2617368583)) (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 7527172407557188288576) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 87970862825492) (lf 2056347) (lf 2056347))) (node (node (lf 13758734469) (lf 3178789) (lf 140750239547452) (lf 13758734469)) (node (lf 15906218155) (lf 1008908580776837178) (lf 15906218155) (lf 15906218155)) (node (lf 15503777927) (lf 1044951121959649300) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 792724804620124198) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (node (lf 7717969971) (lf 139648178307096) (lf 7717969971) (lf 7717969971)) (node (lf 114912858300615) (lf 1062972119417978928) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 1071971071261786192) (lf 16040943787) (lf 16040943787))) (node (node (lf 105014166282383) (lf 1144021517937393688) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825655849) (lf 8855355982071061905448) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 8560036922513145774088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 8707800041680603316260) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 9740061028098481635332) (lf 115457101795695841518534718) (lf 1153035865627951152) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 16107724912) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702584) (lf 131954281152576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 765693304540315668) (lf 1843423) (lf 1843423))) (node (node (lf 113810124972175) (lf 3211569) (lf 140753461166140) (lf 113810124972175)) (node (lf 12819194023) (lf 1144024266179592264) (lf 12819194023) (lf 12819194023)) (node (lf 128106595147913) (lf 129756533358700) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 936842191719497770) (lf 7986798631) (lf 7986798631))) (node (node (lf 10330573028832560971784) (lf 3195245) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094058517) (lf 100066161770526) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412361) (lf 116011227922492) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152620) (lf 7674593222366639472676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 15100813457) (lf 918841537642201128) (lf 15100813457) (lf 15100813457)) (node (lf 12953526425) (lf 7527172396562072010796) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 828737102253850632) (lf 1728711) (lf 1728711)) (node (lf 8892402629997261095088) (lf 8560118003799113007142) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1204363) (lf 2089207) (lf 7674674290458467172394) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224227823600260169882) (lf 9371810780636921724982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 1153035862943596552) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379382255801213173892) (lf 1157564758318907584) (lf 9002866889763781591090) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 1080950781652107294) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 9002839851673342902292) (lf 876647) (lf 876647))) (node (node (lf 11879587985) (lf 3227973) (lf 1153055660595642472) (lf 11879587985)) (node (lf 62126769446953) (lf 86871619387416) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772278987) (lf 140751649669156) (lf 15772278987) (lf 15772278987)) (node (lf 16175145191) (lf 1062947379332612146) (lf 16175145191) (lf 16175145191))) (node (node (lf 7969822190145161560200) (lf 3408255) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307680295) (lf 123155906297886) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 140753059438696) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 1153018272636338212) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 13221568645) (lf 17248985273) (lf 8707908131370195288106) (lf 13221568645)) (node (lf 127005875298439) (lf 12886237248) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216672799) (lf 9371810782835944980538) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 855761998687207438) (lf 1810643) (lf 1810643))) (node (node (lf 1187979) (lf 3244303) (lf 9002866893062316474424) (lf 1187979)) (node (lf 59926672416811) (lf 927836090902626348) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 1004407179635572744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 792723705108496420) (lf 1597603) (lf 1597603))) (node (node (lf 5704458261) (lf 3342673) (lf 5704458261) (lf 5704458261)) (node (lf 16174686353) (lf 8265006119719660945432) (lf 16174686353) (lf 16174686353)) (node (lf 14832738501) (lf 1062965521945559082) (lf 14832738501) (lf 14832738501)) (node (lf 8855486620552901755048) (lf 17181179964) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269909) (lf 1597584) (lf 1269909) (lf 1269909)) (node (lf 135802505322675) (lf 7527136365566029725736) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 6789140484234552836104) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1062939679261163556) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11208302727) (lf 8523833403) (lf 1062946276330930224) (lf 11208302727)) (node (lf 31338833158153) (lf 1144026468625399884) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292319) (lf 109964048269376) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 1062937482922655764) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789794827) (lf 3326245) (lf 140750642249788) (lf 43432789794827)) (node (lf 15906218149) (lf 918839886764146752) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874309) (lf 116010289201200) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 936839992696242214) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671546515) (lf 3539297) (lf 10671546515) (lf 10671546515)) (node (lf 133602945163411) (lf 7379454321087469649950) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858267791) (lf 950363986925699122) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1099005863165591656) (lf 1941613) (lf 1941613))) (node (node (lf 8191210140627843072142) (lf 864780749256523806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543145) (lf 8855364989270316662824) (lf 4362543145) (lf 4362543145)) (node (lf 974937) (lf 7231889363602151653384) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 8781713118765142343716) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 9740205152083657170950) (lf 140204578889919) (lf 8781713125362212110384) (lf 9740205152083657170950)) (node (lf 128104447402121) (lf 711652313672171544) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 8855355999663247949896) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 792714902304587796) (lf 1843297) (lf 1843297))) (node (node (lf 10671480967) (lf 3359031) (lf 1153049060707205182) (lf 10671480967)) (node (lf 16040583339) (lf 13691387980) (lf 16040583339) (lf 16040583339)) (node (lf 119310502109321) (lf 950352990869733412) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 140748898172970) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715631349911) (lf 3162479) (lf 101715631349911) (lf 101715631349911)) (node (lf 7852154901) (lf 7527109338470707314718) (lf 7852154901) (lf 7852154901)) (node (lf 62127843418185) (lf 127557509644348) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994217999302828) (lf 6494019616045590200356) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 303139) (lf 1144021519011135528) (lf 303139) (lf 303139)) (node (lf 34638710399027) (lf 112161729380396) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 1153022668803866632) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 1062940778772791334) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 548871) (lf 16846315699) (lf 8707908129171172032550) (lf 548871)) (node (lf 1368227) (lf 11543273516) (lf 1368227) (lf 1368227)) (node (lf 105015911276715) (lf 9371954890327439704108) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 1071931485487333384) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92919001325703) (lf 9445881521099197104318) (lf 7010591508201761865778) (lf 92919001325703)) (node (lf 128105521160357) (lf 918817896531591192) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744801) (lf 8855392028460266979400) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457315920) (lf 6789203541226405904404) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10805715087) (lf 3391803) (lf 1153035866970128452) (lf 10805715087)) (node (lf 16040583311) (lf 14228258900) (lf 16040583311) (lf 16040583311)) (node (lf 128107668906121) (lf 950360687451242532) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 882802294725836848) (lf 16577781927) (lf 16577781927))) (node (node (lf 119307280490633) (lf 3457393) (lf 119307280490633) (lf 119307280490633)) (node (lf 7852204069) (lf 9371783745845017919518) (lf 7852204069) (lf 7852204069)) (node (lf 114912858317001) (lf 17180549180) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834702) (lf 8560054952304818077732) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 7158066364012550996100) (lf 17114783975) (lf 1044928579018129450) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 918841538850160698) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1423172670715281452) (lf 116560447045686) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564270233) (lf 792721504877281294) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 3252619) (lf 9003074055346641010738) (lf 1138699)) (node (lf 12550774955) (lf 864783497096069160) (lf 12550774955) (lf 12550774955)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1098959680723976212) (lf 1876163) (lf 1876163))) (node (node (lf 114910844690577) (lf 3424585) (lf 114910844690577) (lf 114910844690577)) (node (lf 1369155863667154984) (lf 7822176175558769311768) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100344827939109294114947140) (lf 122606687060006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608430249) (lf 1044936279357980728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1302683) (lf 107213658325027) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407757334) (lf 94569274638376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178546321) (lf 765699906710355976) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 1153019372147982372) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221666949) (lf 17248886969) (lf 801737494722134064) (lf 13221666949)) (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 113262180548666) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 1153051256509267982) (lf 2056415) (lf 2056415))) (node (node (lf 1187973) (lf 3473689) (lf 1153035866164822072) (lf 1187973)) (node (lf 59926672416805) (lf 900819990696493110) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 1004392886789505044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 882795697656070180) (lf 7047258181) (lf 7047258181))) (node (node (lf 14295441557) (lf 3359063) (lf 14295441557) (lf 14295441557)) (node (lf 106114751733905) (lf 7822347312344609701912) (lf 106114751733905) (lf 106114751733905)) (node (lf 61028331806735) (lf 116010288382000) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 1098982773421408318) (lf 7181262891) (lf 7181262891))) (node (node (lf 120957017735316) (lf 878304192119652376) (lf 120957017735316) (lf 120957017735316)) (node (lf 9076653869361651925158) (lf 105564391079976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 8560027915313891016712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 8707718976887310499876) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 11208417415) (lf 16846250171) (lf 1153025970023153712) (lf 11208417415)) (node (lf 57727649128457) (lf 14228676692) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 8265069192104676802624) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 6789140490831622602772) (lf 14832804045) (lf 14832804045))) (node (node (lf 1216014782356905990) (lf 3326247) (lf 1062977062656868412) (lf 1216014782356905990)) (node (lf 16040468651) (lf 1144019868133081152) (lf 16040468651) (lf 16040468651)) (node (lf 99135754527527676485877828) (lf 14966587452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 140748629737510) (lf 16443547813) (lf 16443547813))) (node (node (lf 6715326495144419672198) (lf 3342691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1089973376418857106) (lf 9371702681051725103134) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125297806) (lf 950363987328352312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429720636300764741676) (lf 140753461575790) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15100813471) (lf 1080971123556745246) (lf 15100813471) (lf 15100813471)) (node (lf 106115288719513) (lf 123156577386536) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 7231916385199915925512) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 765703200144965670) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 1204357) (lf 16443662549) (lf 8707655929791062081578) (lf 1204357)) (node (lf 3020234789) (lf 864791194952532022) (lf 3020234789) (lf 3020234789)) (node (lf 102816351084699) (lf 7379535399074901999670) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 8707718961494147710984) (lf 5973385241) (lf 5973385241))) (node (node (lf 92918464454789) (lf 17249067233) (lf 1153022671622438962) (lf 92918464454789)) (node (lf 128104984289417) (lf 10201727000) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197630113) (lf 131954818023496) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191888) (lf 9002812830075578630164) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 97316511015049) (lf 3375425) (lf 8781695128555888640080) (lf 97316511015049)) (node (lf 1071961176731369614) (lf 16107307120) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8560262138234951729288) (lf 950363985986175012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1071953479075741744) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 119309428072601) (lf 3252619) (lf 119309428072601) (lf 119309428072601)) (node (lf 7852236821) (lf 105563719991326) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595529) (lf 1004410481794383934) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541540430) (lf 792723698397610020) (lf 13503584177088541540430) (lf 13503584177088541540430)))) (node (node (node (lf 4630585349) (lf 16577896681) (lf 140748897353770) (lf 4630585349)) (node (lf 12282306727) (lf 1144016570873266234) (lf 12282306727) (lf 12282306727)) (node (lf 69823350956091) (lf 139650191573046) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 6272631653468280750094) (lf 761883) (lf 761883))) (node (node (lf 1269899) (lf 3178761) (lf 1044936275599523896) (lf 1269899)) (node (lf 129205167038635) (lf 954855489643642920) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1153029266679037972) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3457357) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 7084369463003828371480) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871749) (lf 1004399485335765034) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 104464342564924) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671579283) (lf 102265521307706) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669491) (lf 8264961092519480180776) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855378520966094717072) (lf 936836692550746120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 8707691955289546227748) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1543577607) (lf 1153056760913526968) (lf 8560118009296671146032) (lf 1543577607)) (node (lf 57727649128487) (lf 13423108168) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117023) (lf 9371954898024021098554) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 792721505279934484) (lf 1728667) (lf 1728667))) (node (node (lf 13758734481) (lf 3440927) (lf 1044939574134423612) (lf 13758734481)) (node (lf 11879686315) (lf 864793392700719162) (lf 11879686315) (lf 11879686315)) (node (lf 13490512007) (lf 116008409333780) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1071946882005975076) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080579607) (lf 3318163) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 123155503644696) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100948774286038799349235726) (lf 950373882396278832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 140750643003460) (lf 15906726059) (lf 15906726059))) (node (node (lf 10551960982613777399822) (lf 1080971123154092056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653868811560468630) (lf 8855337967672552390696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 747672308961034248) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 8560172045895129923620) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 22541666164743) (lf 14093884496544902398014) (lf 8560226095687728234544) (lf 22541666164743)) (node (lf 92919941079177) (lf 15033983072) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 116561118134336) (lf 35738222010417) (lf 35738222010417)) (node (lf 778319) (lf 9002749779680795328532) (lf 778319) (lf 778319))) (node (node (lf 87420906365063) (lf 3309867) (lf 1071986461069115452) (lf 87420906365063)) (node (lf 12819243151) (lf 1008916277358231624) (lf 12819243151) (lf 12819243151)) (node (lf 110514274869385) (lf 116012436684880) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 93469226270762) (lf 7449944167) (lf 7449944167))) (node (node (lf 10330573011789929414664) (lf 3309929) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825623061) (lf 7084369466302363254814) (lf 3825623061) (lf 3825623061)) (node (lf 44535523156041) (lf 1044957721445335096) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 6789149506826970382372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12953329817) (lf 1144021518340046878) (lf 12953329817) (lf 12953329817)) (node (lf 12416639129) (lf 100067101294636) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 1153018270757289992) (lf 1777863) (lf 1777863)) (node (lf 141303419117745) (lf 1153018272770555942) (lf 141303419117745) (lf 141303419117745))))) (node (node (node (node (lf 1204359) (lf 8523800691) (lf 8707664936990316838954) (lf 1204359)) (node (lf 125905692598437) (lf 954870335600754742) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126004372998078618) (lf 7600923349557583544374) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 8707800026287440527368) (lf 15101272277) (lf 15101272277))) (node (node (lf 110512261177481) (lf 17248952513) (lf 1098976173398392882) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 864777999537930270) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231053472) (lf 113263388508236) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9445746397715736690848) (lf 7231952420594004721684) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10805715081) (lf 3547567) (lf 1153055658985029712) (lf 10805715081)) (node (lf 35737416605737) (lf 7084261376612771282968) (lf 35737416605737) (lf 35737416605737)) (node (lf 5167996939) (lf 1062965521542905892) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 97867272781874) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930803) (lf 112160789856286) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595473) (lf 1062965523690389572) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 8560081973902582349860) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1122437) (lf 16577798329) (lf 8560226092389193351210) (lf 1122437)) (node (lf 12282290311) (lf 954870336271843392) (lf 12282290311) (lf 12282290311)) (node (lf 34638576148511) (lf 8265006138411358617658) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 765690006005432334) (lf 614427) (lf 614427))) (node (node (lf 13624270987) (lf 3326217) (lf 140749836877880) (lf 13624270987)) (node (lf 1417261) (lf 1144006673993547816) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 950352988990685192) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283))) (node (node (lf 1220629) (lf 3539279) (lf 1220629) (lf 1220629)) (node (lf 16174686377) (lf 8264979098121896673304) (lf 16174686377) (lf 16174686377)) (node (lf 14832771277) (lf 122606955495466) (lf 14832771277) (lf 14832771277)) (node (lf 16175145129) (lf 129753110380604) (lf 16175145129) (lf 16175145129))) (node (node (lf 12550627467) (lf 131954482741360) (lf 12550627467) (lf 12550627467)) (node (lf 135802102669479) (lf 8264979106917989695528) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 882795691481989156) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4765048839) (lf 1153055660596461752) (lf 882802288551755824) (lf 4765048839)) (node (lf 31339370061861) (lf 1080976073842098252) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325087) (lf 7600959383852160712768) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 855771900063236116) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1679533) (lf 3195173) (lf 936856480001851452) (lf 1679533)) (node (lf 11879686309) (lf 1080966174814896186) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 1062965520469164052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 828753601639153702) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671562903) (lf 3473761) (lf 10671562903) (lf 10671562903)) (node (lf 7718002739) (lf 6715371534432717832222) (lf 7718002739) (lf 7718002739)) (node (lf 131405666967755) (lf 1098994319367241776) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 1098992669026058320) (lf 16846250155) (lf 16846250155))) (node (node (lf 8191075032088930599054) (lf 819744752982736926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3825655833) (lf 112161460944936) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 8707610875103090622472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363537) (lf 1153035864822644772) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 9740205143286557491204) (lf 141304358985967) (lf 8707908134668730171440) (lf 9740205143286557491204)) (node (lf 128104984289447) (lf 1144046259834699888) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 139650862661696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827023) (lf 8707628896098669903892) (lf 1827023) (lf 1827023))) (node (node (lf 13892722831) (lf 3244337) (lf 140753863868476) (lf 13892722831)) (node (lf 11476983951) (lf 927853683088670796) (lf 11476983951) (lf 11476983951)) (node (lf 128107132035269) (lf 129757338665068) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1044928582776586282) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122774184073) (lf 3244397) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852236851) (lf 9371765731446508404766) (lf 7852236851) (lf 7852236851)) (node (lf 62127843434569) (lf 122608297689148) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 8560036937906308562980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15101075617) (lf 1080971124227833896) (lf 15101075617) (lf 15101075617)) (node (lf 12416524441) (lf 8855337969871575646252) (lf 12416524441) (lf 12416524441)) (node (lf 2023635) (lf 7674674271766769500168) (lf 2023635) (lf 2023635)) (node (lf 9445818464107209818288) (lf 8707691956389057855526) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 1335435) (lf 2023655) (lf 8707691958588081111082) (lf 1335435)) (node (lf 1026913085091496068) (lf 1144021519950659638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362575931) (lf 7527172402059630149686) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 8707908112678497615880) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 1153025970157371442) (lf 7379454313395251101828)) (node (lf 10994520700901422022666) (lf 10604380190) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 565315) (lf 131955086458956) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1153022669609173012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14027071633) (lf 3293509) (lf 1153052362329145452) (lf 14027071633)) (node (lf 1369129474381414440) (lf 9371657641756916432920) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 13893197963) (lf 140752454975524) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1098976176351641650) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 9371954882630858309662) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556881) (lf 1099008065611399276) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735759) (lf 6789203550022498926628) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 1220741) (lf 16443580633) (lf 8781713122063677227050) (lf 1220741)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 7822320309438543102010) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810635) (lf 1044913185855340558) (lf 1810635) (lf 1810635))) (node (node (lf 11611021451) (lf 3293455) (lf 1153025970560024632) (lf 11611021451)) (node (lf 33538124898341) (lf 1008900884195442732) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172896167502018) (lf 1044957718224109576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 801730904363253796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268876947) (lf 3375445) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766697) (lf 105563317338136) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906480325) (lf 1071972721200316458) (lf 15906480325) (lf 15906480325)) (node (lf 1925227) (lf 936853186835775550) (lf 1925227) (lf 1925227))) (node (node (lf 1319061) (lf 878288798956634136) (lf 1319061) (lf 1319061)) (node (lf 100617327796375) (lf 7600923341861002149928) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 738665109706276872) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1071946878650122276) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13355786375) (lf 17114816755) (lf 1098975073886765104) (lf 13355786375)) (node (lf 57728185999397) (lf 1008919579315667022) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325175) (lf 7600977398250670227520) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1098966279941685268) (lf 6241820749) (lf 6241820749))) (node (node (lf 43432789794823) (lf 3162407) (lf 1044949469739221052) (lf 43432789794823)) (node (lf 1062946280693907620) (lf 927847086018904128) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535120437257) (lf 122607358967856) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1044926383753330726) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282159251) (lf 3162467) (lf 12282159251) (lf 12282159251)) (node (lf 133603213598867) (lf 7600815249972386922526) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967695) (lf 1004407182454145074) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 140753058922600) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 8191210140077751713934) (lf 878307491057238046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543129) (lf 113260972589096) (lf 4362543129) (lf 4362543129)) (node (lf 729111) (lf 7674611221371986198536) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 9003074047650059616292) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 9740205152083657170948) (lf 140204578824383) (lf 9003074054247129382960) (lf 9740205152083657170948)) (node (lf 101716705222821) (lf 756688309945958424) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691389089) (lf 112163608428616) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 7674638249566820237332) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13892706439) (lf 3408183) (lf 8781713133058793504830) (lf 13892706439)) (node (lf 16040419471) (lf 1144026465202847820) (lf 16040419471) (lf 16040419471)) (node (lf 128106595131529) (lf 1004396186398179364) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 801737501433020464) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462601) (lf 3211631) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094107685) (lf 7822257243650597011486) (lf 4094107685) (lf 4094107685)) (node (lf 62128917192781) (lf 127558314950716) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 6789167521225479897124) (lf 1957999) (lf 1957999))) (node (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 34638710399019) (lf 8855364991469339918380) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 882780298319200264) (lf 1826967) (lf 1826967)) (node (lf 111830139851395719213236274) (lf 140748628918310) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))))))
set_option maxRecDepth 524288 in
private def p38636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81437386cb1c36377c7008401070637cc4858df68443080c00383fb040a22ac1108df7084e37cc1138e1b0712258a113c2052325088645591c71156080c00382051c3608846f98e0112160e3c6ef897b1b4508861438e150d8a09b46e986f1115609041018007040a0d5c1a9837d1b46011411086e30dd2385c709849f12f6377c3a182270d3e23844ca896092f7449c101800707f6081405882b492c7368c022812f04421a941b348e9840a462a455c203000e08141688ddf115637cc4748df71c02242e1fd83ff1c160ea41b18361100604bc70d838f1b4523a64558df30406001c1fd82051c020e041c18da31c36238e09791a291570b446ef8203000e1004700489f915625ea1aac99311bd080e10281ff0402080c6e98ddf1be6227c1368df711c638041c083831b46386c097835491c707fc6e9889f04da37dc1018df3040a46546d18045235d227e10086cb1bbd086610282188d97228c8e688e31c35001e10280070d96086615b82188d97001c10286cb0dc60b7410d46cb800e08141f280071146386c8e688e31bbe385c36591b11bd21b7470a87bf228625cc44f88e923a523ae10280490dd2087a471c2051c020ddc1c78df31b460114097821f0d4a0a9c1b348a3840a1b9c1f2c041043d0d5615391a2800f0f946f980071bee0dac700400787ca37cc471800705a646c46f482871c2a385c3df86c304da374c3788241235a46c46f482871c2a385c3df86c304da374c3788241073a382c8ec889f11be0bec11480551b41001e471890b050e38541368dd30de20f946f982411bbe47548e9835511d6228c4708229000e470470b86c312c5470616e88e38082238a8d6c22712cf476c46f48e387ca37cc10282210dce386c1bb8e00914f229c47149639c321d0c478869f1156259a485c2b7236237a4102804104421b8c4858e16884f08141b783711b46386c02286e704410f968d88de9040a475c6d1804507ca088436e86e31c2a385c3df8963084e242e1648e00884f090419088f51146242c2138e009c331d0c1504963a3ae368c102804507ca088435291230dce386c8d88de91c020e0c2358df70752382a1f2d1d71b4604bc0228241040a0f946ef91ad238237dc136828723aa374c70a839523a61bc489188eb11da1ae43fe880310ca228c4538e1b11c2258c36282292312001c0258da10d3e009c3a281b71c320c1c20c51c185ba47028f6c77323d71d2c3a68656a3830f946ef91d311d2227c4798e011c2e0adc12091b11bd20e0c2378e1b06421efc8e08e14a3a70adc8e951ad87ca475c6d1812f040a468c1b08e1b072a47548d68df6a3ab377c15b824123a90f968eb8da3025e46c46f482051c020a9c8d183611c360e0c6fb83e50752382c2358c3aa3d30c848f3c8df132623ca8f2c1650799478e453896d0e2546568ca8df71c020e3c70d83ed23b94786474889f23bf23cc19151dd840a1b9c4018221001e0d928ebd19523ae37da8edc89f23b325a438951d79c020e3c70d883d1c39475613682871ba63854378822711c2228c47591d385421d0c16e8e16a38320e470e51b1840a0b5c8d08df72362368c1c48e1b0dce47028e8c8e1239f265447551cd840a08660208218a3971f943ba51c9835a105a8e3c6e7238b08148e051c3840a08828e0c041044146fe25080490dd2130a8dec4a100921ba426251bb83fe089a8dcc2050dba086a8dbc99311d146d60df8daea36720841e585f310a546c602282d7234237dc10291af84421b9c70d91ad870638028d5c5f3079946a630c91a78cd217528d2c98f1239468e4018366a34301048cfc27f233b081410c519b840a0124374821ca33325dc46cc98f11b1465e3ac80bb056946561c08e00a3271b9c4018367001e08828c8c74f0ef5463e3b2918d91d2264c4b9518b86c20d8c00786a504411df633086170d211de63bc86a30ef9462610080550451461e4cd88cca30b3714700838b1b4546068c291810afa15bc5815185a3022bc42b98aeaa307082c0d481ad06cd460657b8afb0aee2ba28bfc0510de208a28bec0bb0cad1a2e33a868b0d12220c328856292532624494517b8cea187c2d2869081df03bc8b951798cea16e430b8606a2ef093c1218dc6a2eb19d431088950d2545ce0d381d6a19319dc8a85051a0a21f0c3e090c8a0a3413c3de9050a2e345943d6516f883645b643388650d7d45ae89f81df0a2706c4013450d8a2617bc28651698942173c37284c6a2cf08143748220a2cb1d4c3a88656a2c7147432b87510ad545863138198a2bf06a40d58026a2bb189c0cd515b92a61c6e4cb89408e331c6c34c8718a2b314542945157840a081c14c45e18bce178443751558cee132c28c85870ac9454e153832b061d45462658568a29f132c33a858d0ac945364318886a29719d42cc86630d1d452628c8542a28f19e4414886311160bfc20c5145919a266c460441587de18a40cd419d90de23444ad89a2832706742f981928827105432a8412a2871d0c3b151418dde1d143c5513f82ba06bc0ef513d819a032c3bb513b8366076289cc6010be20264287513786a6107c1c95135893e16042bf84aca267078489651318f6e1ecc873512f8cda182c32d8682a25b069c0ec512b82a6073233fc6130cfd44a605780b30cad449e35b86a3224b01141105123825e0d92890c1fd0425) (ReplayFast.packedGroup 6 0x26a902c82724094c0633481c70292050c97fc0bd004d4bf633b84cb0c0d4bee1c483911f514be612a8f70a41719e440e920a81d719ec07552f789ea181a6abc5c31aad368633a86630b321a4248ecda11239256633a8958924b13248ac84e9124a24b297ac6dd0e794bce40e888d25e319e4905c863241525064a084e68d0719b434152ef8a32198c2c48542a5db19cc0a781cca5d715d496d52e9921e11da493c991124d4b9e941816ca5cb0fe485b523f8c2a05ca462c8c51322244423a48d191a248fc23851518f4645424ccc99b0ce2266443752538cf2494a971c85d0ce210e440c886ea4934924970c5df0bba067296fc82107de21528a8c67b020245422e3c5b70b8d4b76966847aa56319cc95852db899213aa96cc3d9063a11e296bc8550dfa181a96ac81d10a122a6004894f1151488e3399222a5a7053c0b852d184863c02895c673087a44aa8edc67923b5256e1348dca928b256c4a24931933624c20bac31d158105b60ba85df02d94b3e426927524054b360b89281122117462dc85d0a3e316e48f849879312261a965c5f32593181442852c7903e1c7442652c58c0e213439a84d6a5873d242358f3ca583243c23c52bf8b1e43228fdc67323f54af6216814f257711d48fc9216a57310ec0cec671033948863389220a56f19ec0b181b303bd0f1e28c8656878b0f1430283c6833b06740e652b5828e056c30e8196a44f19ec91352b381e204a28edc45523b54ac60e691f908f14abe04a915ca55b02340408026a35316e48d448ff874a101447f8907932e241a955c5b709521712954c03701b123f64cd88fca45f19a491747a58f4a4a92953c4c9128f266c4a385e8a54b208c41386bea34f16e48d352a38c7248aa950c6750b46187c347491786e63b0248ac91712294a7e4d08935931224d294ec5a90d294a5633a81e7252948a68b692288893069c22440f581ea455294dc5bd0cad48a6228841708320d6c91452998dfe1cf294bc081017a487294ac16308ba44b292cc5970ad12566331859d0d1d233648789131336256c466895924b20732911d223029e25740e688d3922e234a949c821252311441e4528f9e423cec1c38ec2a51b198c2cf8690a5170e347d35289919e4a1e1d2890193222402942c17125072554940c991118949fe40f881b0d7d49f6310927b8cca49c2906c99b241947ee8fd81cca4f3243c489899b12b623344ac81cd0c5e1a0a90fc433243e48d2899c67b02ae115c89951f78cf6115c8fb524ba496233293bc86110be1afa93ac5bd10be2022939c67910c6116c44545d58b72199c2ea52718b7217522e8c4b30ba149be36b8774a4db3c8c2378f04a4d7058c92f52698b721742933c95b12b149960fa8692a4c704bc1b05145a28a05c2930c14f242d497e0f1912ca4bb19e4231925b8f422222052c38b1d09028e051800b0149480e3949202a2871be436b9142a4b3177c3415257901e204492ac7a50f4e1afa929c7a11105494636c88128f330d4c84847938f261e6435f524f8c52065a926c3d7074949263389248a497266c4a8520d8ce24832224c67b0892058c0ec52498d0625444cd920d919a266490652018c524802077c16101dd03ae0d880eb03ad491e0f88665038d483e30785b7241d4916897924388ea49064ac923f92b6244a91ec6250e6a215290ac6750c42485291dc9512473266c4cc52378e6a1fea91ac671103210cc437513b836619ec89d841702ba058c1b2523392a244ba918c497107a1242917c147038d48b60b9838102dd48ae3388819087a21ba914c2b30d7d489e2298163227548560fb9214a44b1cd43fc52238c261a0a910c86f243f26644cd890f08e948760a2813f004d486e33a86650d2548662658510a423183c2db865b2421485e339842d034a0732908c13d2421485633288990d2525064a08925932e2492909c5b70c1648462e4915b225d483e2e48171118725044cb88c2a41b07342f3886ea4171164442520990c6207433c8891088a2212903c157032d481637c8882a407207433c871d0d7e21843c98882a403056c0cb51ff8b7220448b286bea3fb256c46851fb88ea47e6466899b121d47de0ab913a8efb19d43be51f58c362142109c035042547ce30c86690ba547c633384b30ba5453e28f914ea3df01e446fc8df132622ba383c7090e0e181a8edc86310522212892c2070e124492464c95b119137de3a780b105aa0ad2110c22111ad02e605c86569b8b189430340079bee001c6e2837f1c01475e359877491c7082c47151d58e8a46d2345c5ef0be21a2a8dac0a90545461600391b52309474e105880306c94736105880706c9247e4a7891ea3830d5446a51b18a66150432b51af8a62195a8d6c7430ecd465616782b4a327133c013518b8c32181a8b4c6d90e79450e3e4873ca24b01a411f4857808e45a2427c84f0be2215a70dc8f712db263c4b64e17836e06d40134e138882104a705c8ed114e4622450c8a1001137ce37187749ba71bbc6d1c7b90e2536864c7897692f7479c19344c7894214fc26348cb893e1b442e184b08a770814892452f8a7614bc32b48ad82e622b4465421f840a1b7410f49638dc6242e102821e9157019430346cb8942131a213c0690c0d0f9637c873c86af25d4110c99511e9086e3738203840a086a003c221040a0f941108203000e)) (q (ReplayFast.packedGroup 6 0xa52393c7270e661afa9f3c6df0e921afa96ac89125a94f6e9ed8bf2a7cb218c20b53e38e7621529f0c2b308314f7e2238492a7bb096482953db83e62b0a9ecc92111b94f5e39b884ea7ab1b8426153d389ae181a9e8c5350ba50ca60a98328925f036400581028b8b197c8ac892f0b8906c60d880f903ad4f3e44792d4a79b499c34153cb90c6222a9e4c6010a214f1e1178298a78b056c0cd53c38996158a9e0c08702b206529dfc3f7174d4ef60f6809503254eee40d8808a773010c26053b78c0a065a262c0430dca13129dac4c924b14ece314873707ee215299ec65b0c1615ec254933ca7631cdc1fb884ea75f077c9d6c0f901fa009a9d5c58b0a324d029d4c66b22be071a8a4c58b22914e9e22a888aa74b223440e885493131e8c4c440ef8126064a075c15701d603bc90e53a3903a220a9d0c35b10114e7e39886bea73b18a41fb8198a7371ba436553998c0a066a9cbc93512ad4e560ab819aa72715c492c5391886e0694993538f82b24c629c6c4cb0b614e2e3a48776a713017414a538792d2257c3c453858c0215aa0ecc46103b14e0e49a89a110e54e0602184c2a6ff201c891537d8cca45d29bdc7a30ac54a7e2a6929f10d94de605680d8a6ef18140ec534f8b1e4d3a9bac1a726e7058c22e81d8a6e3010c365536f807a02729b6c0db03bd0ca60d28328a6d7016404e536988c64d9e4318884a6cb04f490753638e1a143a9b0c45d23c918d631a886ca6bf18e4437535da25203629add18724724a8e951912aa2c7185c8b147958a3a1e542b153598e821b0c38a876512c225aa9abc66526854d560d981dea6a700e404e5351806e036400a809ca69f132c2b2534d8e26252c4b5534b807a13029a4c6df0ee94d1e28d86568d2f188444a869682bf05940af53458c424a329a1c621112a1a3a9a0c7a30acd456e8ad85c49287025c4a1523ba4761a0a4a1c6250e764c32497c92f12854cfe1118296a67703bc08580bd018e4cea99ec5c70e36254c34049418cbe12a44a085c6a67745cc99cc15d004d4cde3098686a66b17cc8b953338dca130a998c5190ac54cbe310932d8cca1a42194c85d086e0672110d12104420ca2995c5150a9d4ca63649120a61f057409a494d9152253297dc6db0985479611783cc846b08d48f25279845e0a6a932d18712a21a1a92cc5150a99484e07992b69187230c2e35203845e0f128ffc7810a9946d64108852a32b132c284517f807200f42e9517782ca45ae02f8606a2cf12ec93451638cc21a3a0afc15f004d451e40791fe839719bc0e5513783c64c3a336c66d24f1233633688cc9c3319ec8b5499b911a480a4cbc65b2425265633b9162932701048b3499188a2451a4c7c3d3226d26361c792fa82eb0c5c0ba49898cee4962109c6d50425260e33a926492fb08248ca497583fe46d24b8c24d22ed259612a917e8ce7080470c41cf8ce6073a112c1ff04491a1e3368686845307fc114422d83fe08b2151c20105450a7e100829e8543080415042a584020a92256c49f095912be24f84ae8963127c258454f8cde153a2e4c5b70b9117162db85c48d0b19b4342486f8ce221ba0e8c67303a121c6338887090db19c443648758ce221d22a9c66f0aa51536337854c8aa319bc2a84009931e0022459c98f1165252e4ca894a91432654450491b932a246a46bc99511ad25864ca8974925f26244974949932225223ffc9970ffd24b64cb892c920b266c482490d921a260a4a7c90d12e124f6486893c92432434490493b929e24ea45fc94f117d22d64a788b48d3f264c34f495f932625f245cc99311711ffe4c687fe8d3f257c34f494d92ca1a7a4a5c9610d3d17a64a685e89293252c2f448a5929217a2004c8a500114ae642e81a5257108ae0ff822aa64f054c0e6c67303994c9630986818cda1a02991c01d06cd4c864018131075a0d922e8c6190cce174298fc1a703c24c760ab81d890e719c443952058cf24812946c67525194b7e31492dea2a3163c8a8520187de4802931c20b24c547ce2dc91f2919700cc46551d584024752077c67b01dd45ce33d9172a347082c8d1514d8cf2453225fc4a1097d131625084c4901316f440441358b7e04d210ec205043908fe103823e8d2b19d434a46938cea1a4a348c6750d211a3e33a868e8bb316e42ec45d38b72174a2ebc5b90bad148625285208983128426044c38942130a2b2c6770ac91a5e33a869689af128c26b42b584120ad22b3c6770acd158e33b85628ad319dc2b4456b8cee15aa445c6791115220e33c8882910f19e4443436784160d9a1b4c20b06d10d96105836486c3082c1b0436384160d8a891c20b224510560ad841483bb19ec0ee512d8cf644b20ebc67b03ad076633d81d883b719ec0ed48858cf22212444c6791111368630f8da0a56f114c95b444983ca112293ac82324e937de1048df6a32f08248cb514b8c3e452a89fc67b227d4c6e0f680c7017a4c66013921d02aa065294ec6650cea07d494e53178c4a1cd4429531582c611740efc67b03bd496e33c842924b5497e33d816308ba497a989c14f027a05c2988c4cd0c0d4c3e33d80ef017a0414013815d22e5072e0e586370a9d4c3626585910a214c2e01c80a12613005c0a5467f8c2619b40b992830cfd4c1e07981b308ae19ec0f181daa4d719e4230926aa60b08e43855303806e) (q (ReplayFast.packedGroup 6 0x19e433d953916b654ee21d8bc8aa7319e433d842d2a6f10bc5b34b79887a10e45bc553580a25452a99c437187954c61cd91baaa5f23d4191552d81520a8aa95c051045554a61aa91baaa4f1d1415155258cee19d429c85acaa471ee4a90c6ef0e29547e2038464aa3b0154a8a551b80ba009a452c05504491ffe3ff88a4aa332ecc5ac8bbb886a2eeaa8bc055045154563798228aa2702a4a775511815a040aa87c0550de208a2a00c6850d0e18ac2ed854ea497182ca004bc3a49607425decbc3177e15c45de550d80f2542e45988f6aa1308a4a83c7152a0b253c473550380b2040aa80caad0ae22aaa706ce0d1ade351412d8d08a9ff188c34954fd8c522152a7dc381070a3f02706ce0d1aa2097c6814e0d84ae099468a43a38746097c12e8e0c87473f141348dc087430e8c2f383a082ef05dca2b54f9857253de0169120a9eb1b8c169877aa9e746fc261803d053953c627c91bea9df1d14191942f054553b602a86f129d70c8c8f38228a9d31a6434e8764a9cf01e4a72c921116d3a1ea728e8707163e7aa72c37506e6399a0f5c44b03d5538e26485750a9d07ae0f5946a992b040495b4c83990631f42ba8c94a9c304c41dd836498f315fc63c4c7b8ae615dc63d4c798af2160463c4c838ae215ec64154df8e921dca796ce611da60e1479654dd9d623f5c1c290c68f371e6c2688562a9b7199c28c858b0eda12ec2a154d98dae1b7c42654d78c2215d434054d58c221a1a436c5790f02535443685dd0bc61a049cb854ca9ab26844d1893524ce15342ed8680a9a71e048ff88192705533e0a386690c3a174c93886e5018e033405e84c3012a4e3c0ca5243a4861a0aa3fc03d0db613fc26150c5a18a41343df90c2a0cb0b4ca644df9828e174a4c3c9871f5a3ddc1288dc6930f261c122825d1ba9261e6fc82471fe9255e4c389569f230d34a3f4dcd837e174a535c4dd18f9297e52f825b049e099c6db4a5f94be09841248dcc94bf533c6dd4a5780720282526ca4d14ae3f1c1648fb494af0b1416390d0949b3e4483282cb20a9292e5258a57149a15fc5224a578b0215ec52b4a4b94d6292c2bb8a5ea9a3162434754cf84aa3db2a66cf2306da3b12a65c281233953263718202951b198430b8692950f2a342bf8a86a98f221c444882724ed531639c942ca987197434054c185ee0a5aa5fc5ad0abf1fec2af87f2a97b011402485d2a97719a49345415a82a1a0aa25d44b12a552e63349144a96f1c843ce87f8900b0d8c4038805110952d63208643083152ce15382dea9631ce428854af84661c2aa56c51f004d52ae2b485670c06194c0ef51f18c3247c2a54c74d0a41529e30c8510a94b04d401354a3807e010c2e9537f88324dfc20954a18dae0a5a980d15f2601144ea4181dd03b60584289549fa54a2222076c0ed01e2009aa24c0412891527693b87a5910a1e94443549b8c261a0aa4cc6a506c5525e0949137818e44daa4ac7152927253c46e54918af22662a47c85d133152363288542a91704a429a85a7277152260d981daa90f17cc301850ea7fb4ff4993545d812e51724a2d487128a0de41ba8ec2a90f394478b838b1d7d4bfe06392fea90b4f64256530f835e4c3aa41c15d225952060d381c6a8ff07cc24b547d83e64512a3dcb3306a62ce2a3cc71528ef01e4a3ac8b512dd51ce2af85b0a8e314542a8546f854e104aa36c651110d4ce60b09338a3ff15f428a84c923fd51ae07981da9d170dcc74554698882125aa33c44f11094a9e33792a6a8cb1e843f954338cc650caa31c06d0a1551860d485210cad517e0d481c6a28b06b40e349459caa0dcc72445c982a6451499343938b9225141c9545d8e72169c286545b85720b1c1629028a8b30afc160905ca8af04b40b3530980164c22a2ac04528a71b9c8e15451801a00740a5544f829e4514976544d8c5a1a0a43ac54b10e91bee37e86fb0c0d512e496852aa87b080415c8212a5170afc1629012a15342a4a1e928b213150f61bb837b1f8542a67f290a921ed346e68d943ca87720644ccc9990d01346e68d83772875512637182dd2385511e0a88170a87b3ceca1e8f1ea88b12a42e35443900a448aa20c803224550fe054829ea87b0dcc768543b871a3afa68dcd1b1e2d358e2c986949a370dec7614d059a36358c1c68d049a370ddc1b98d1a9acb347c6c683731ac942a61b990a8930719944c15439854e1062a1bc2a708350abe15786bea86b00fc0a54945928a23eaa19c59d0d2923264648170a863187c349542fa39e23d2a16c4cb0b1e1442a15c43102a619b423a53e581320fac0ad915ca3e706b49f244b9897205248f95429913e1d924ccc99912a1509e31287350a1150961ad8812a84702d401354218116009aa0fc1010ad537ce3a78df2a83b164c3d187f8a83705bc916817306de1012a0cc13d282f0f5c0b85415a6b62542a09c58b0acd504602e9302a81f0d9400e800f01b150362528656a8171e8444454098f424532a03c8972479501619d94038882124aa00c65b0d014ffe3cf8562a7fb492c89753fb8df249da9fcc60503bd4fde1178235078a4fd61ac8026a7e70ac411b8026a7e32154430885f0df21b6435f53efa4ee220a907c14f027a0f5c0b8920f118218bc8c3912aa7db240c48091fd27d7267c9515249834a10ec42e9248a7d31b8c8e24733845e) (ReplayFast.packedGroup 6 0x576e786868d20e15766aeb8f36a843050c0a480268e4f1c9c30f858d09961424288803d2841575e879868d21c15756390872d24ed574ea1a81c6a01f3e64a2c900ea13711644318e39835a50e2719ce411c660afc71c5017a02e40c484d840121a1405eae9902907fa405aae9c40307fe4252ae8c2b50d46470aae7c4a30b76181aa30c01d0b7e5182064c75f0f8d02fe05f80c9004d41eeae7907b0fbe4202ae7c7e90fc641daae6c2ed05d2222aae5cdf90c3a4cccad9538f8be64e3aae4c2e305c20f32836c15502693e4e82b8f93059641b29dbc5f1276d571e10582070795571682b905f0b8639f2ae1c4cf00d52dde2168b76ab83144428586db0d9556de334861d2b6d56fe02c95bd806e027a81dd03b214a100487249078afe15cc580407f933a241c202407d80fa000403f55bb8f464f0a8f2c15b01260fac0cd49d988be20a40ad83eb23c9275e4eb89d9004d2b162168431158956e64f489eb004d56de6fc95b30dca528c26155b585620a9c06c55b3828e469aa44c457291156ae3d190c8a88b197ca2254ed82c204b40134b77885610bc5bb4cb39966348aa67c1ed299d431612794eca0a34144862533b823e4cea075c1e301d525063068940aacb0494ab24b7988662de2641cc79190531ee2bc8c7aa9eb1d3ca7a54f984b253e2a7dc38929f5516615c9458a77b19e49de541184ea5042a68c66329a105de02d8176a99700eca6553cf8c424f3a0ecc16303b1084e0fe8212a2f719948bd54ff8c2e53fa911c1f12445566e2028909120e47f44ce959aa95b15a42b384d32959208e0d381e1038d1e4e413882324ee1e4c443518b8b72462a8bdc1f522f5481e0f09206a9c7017c27784d6a8d71454a7153bd8b76128c314881d0c0d49b6936846908d63c02531c1e3034e51aa0f5c1a703d5297e19c849090db184c3078a6281df12846fc81f30d721abc35388130c5256ac43693bd01de297c0cb873d0c0a214aad5c1f32b5656c61a68897093556ae06695ab094237e400986a712161ae440986b50ee6032c964910fa21e56c41c1838d1f5d56c685890f1070e3ef2ad7d0b12b5b0dc487855ab83e60d1cad4c44109214b265048a5b0ebe29d2887d0cd1fbe0dfc8784a5f8c52225c964486d894237e490a80cd25aa04dc5338a6f14f6443c52d865b267a2944ac98a5f0b2229d44368a60ab4f186ca5d486d8a2a21b26fcc6691bf1569630b866124d1568e25284a30b2a03dc2b252c9a592493aad0c3f5103a2244a7e558d90d2195a96ac3f50c524b52887c85d14594436886906f0f6a443a89ec2810439375635a86a72279297e2d3959292e3297cac689711eee09646ea559f8942128c313850eab3b0cb49ef559b834a566621d959790de56562f381cc8817102c32b4ccd9ab6125a52ac8291999291e52a85710af6291a52aca550aea29126fcc61d1bf1512e32e85710a2a512c92555938942128c04a86270a1556462cb84a509464ffaac7c5a70135563652f8deb1f2e091c7f654278942128ca13558b850646e2ac4c61b2b0f19a42e955858c36174a668c6290b76128c4108ccd82b6181a663ccc719a20dfc666558382ce181a19fd1c3067e242a4bec0b112f9560644693a2aaf3537c3b9874b110546562c79194aaef1dfc38687f2a9ff19842e954eb845e11441e6539f8e4a4e7a3a8c6f90ea21afa9f8c621111e20749e7888927e22212911c66529fd352617c82949a6f19dc33a8abf157a15d455c4d2f8c5a18e49114d03934a21c267fcd031a5e34dc1628cfe9a5f0aecabc4d039a92340c15f8d2e9ab711046fb4d558016005406c4d19aaee346416282cb1aa9346668182c91a312f265e48b5b087a2ea2263c0430dc2131a695cd1f1b1a0b146ad4d298f3a1e5c35f4d15845e0f2a67bccdf19ce0b2467b4cdb99ce33dc1658cda99f7082c104841a997f1d6c35f4cb599be339c1628cda92cb0154a7541ff83fe2592659ccb30fd634ac68f8247198532ce65a8cfb1a2a09546594cb59a5232d41248cbe9a53091c1308d28a8230464a084d5180ba026a6a2cd451aa155fea498712aafb19b423c557b84120ad435a8026aaf30ae468655779b0635241638d0c9adf19749244d259a4a35bc68a82451a5135be129825f19f534966928d6f04923422abac27b0fe955ce17d841aaae34704112556f834a4bb2ab6c6dd051255ae01d821caaa709f4aa955698f16257c4b45567916a236aab2c28f0fda0d3aab1c6790cea1f9444e554d8c92191ca1c4d459a8a32fc12c8d149a8b096caa64cbb8e0a08fa65cccbb1a8a340c12e8cb89a8b098c12b8cb299773514684825919755586282809e9aa3340c65c82611aa1557e37f823eaab7017402c830caa8319e433d95412ab62de4aaed5331721556eaa086790cf62dbc60e955988763032aabc8ed0de60154453822caaab23548db91d4aaa71bfcaa8c05d047d553e3a182a2aa9b099c659554ba31a4752691d54b1a4632e41238d02aa97552c121824d1965552e65a825919f555263a08764aa8f151c8a0542f8072027a192d42f0649551602680788653206419445ab89b216aaaa1c2330529550633d954116db10d4219842f16d9550633c867b2a8230542168b76aa8319e433d842b08622e1aa1bc6490c8e19e433d943708c954fe6738cdf08de338aa9ec65b249154e633c867b2a32)))) (q (q (ReplayFast.packedGroup 6 0x2b7ab3bc7e32ced5cee0ad83eb1a295ce62118c3aae6f1604571573587d653aab99c35920d95cc60449160ae5f14642b356cf8a325b3c2b5572d947a3174a6d857518d5504e28c9412a9b716e433b85190b161e6ca6d43c78cee0f1ab0bd0e5091a42b207dc0fb2c2d5cae1658fb2ae53539c256572784720c42b92c715095a5c8e48d896aad4314642c393c2a9b7536cb50529b8d7e45b494d57219262254499253ff8b2e4ffab8fc11f023a1feab8ec33d28c926262658988a00b0d6409a4e159c2a3f4c1239004a5670cd4959571b84461dfc18654b3865e52cab8cc32f2c394e0e2688606a4b31e049c19258a73317c49cc529f8afa47fc3c08515099224cc94f863112915c5e37086ca99f706b467d5533aab254cc60e571585823bba2ecd19d11d605242ec57139da6090c7735289845e4a22b88c06d05354e9e41493a6ae1f244c93394d4ae1b1604343570b884a487ab84c95129a9513ea2792d30c5e57bab83c90d11cd4cce0ad8464977710b45dd527188de3bfa2e9c5d3266649c2b82c4c929aa25444989392ac3b1144b0e5703a79a244ab80c04523395bfe920912eadfb082c10383ce96ef10d45bb4c43885a10d462155e5849a54d25f2d5e5062e2f92b7dc46908da3c0a8d4d42123515be69368f2eadef082c1048412adeb0114b14498981ee2622b79c3ab06215bc622c914caddf0c3c031823eaddb1b8436f9268add7098476956e98d561dd2b73c059004d5b968e882a4adc7053c0a98b32adc310c40a992b0adbf57945f58317181102fe04080beadbb1a9c01344bb89761762b6dc8632d2505d60ba95e515655b6689485208d171a2c3cf85930c7e19042b1860111054ed62b793b4adaf08bc414845f07995b562598df8ada74c249a956d1883e3132b67c5f50cad5b3622c91f2ad971afc3b4875b8a360acc3ad56c9921a2372b49c7a12d25591e2cf96468ab7156c30356c78f461fcab62c5a70ff55b0e18e847aa65715c499556c1a1360d3aaacc43d2ab145f68be8656ad7f114411783370621531604c94c4ad7b20ac98856bb85a24fcab5cc2b726b95ade4148455279512fe37084bead6b056c1f58198ad6737e425094ce88e70c5c23956b188a238e2b57c15b01320fac8b056ad862e2ac2b55c31b01915aa61178296ad4f187c2c6868ead4b20a422f8d62a2fb218c8be84192d471d6429056a1a2da195ab4fc58d27855a761d68606a8131164a04569b82060c228c9c4a323255a6618d842508f549ee30b94a324f55a5eaf48beaad2b244423c56939052117c44556919052117ca05568f8182057a6b1c89328151a2e449879f0b26358c345868ead1b224c950568b9052117c444568985723f0ab43c435086230aab42c4d50e154a2622883108b93053c2e4932706ea4a2247dc5912191232646488fa989f5a1461b8435189d5a16216843b18e53ec685a838b1f613a1e7438fa9210a0de474956838e0e08fab27c6a12c9d563635c86b5094a563228fc4a50a3e4872b40c1ab0c9e056cae395cf22ee4872b3fc2d128a9590e1409642acfb056c1e6567b85ae532ab3cc1471bf207bc1f88193013200f4ae5539b80924e6ab3bc7cd110559d6022890aace74fb421e83a4ace31a8c3528868acdf04bc1b356318cd217648d49631270159b69c4808b053959ae878907f058a3f7a93dc61724f64ccca7f566989f245fc2615667837a195aad4c33903e656a2b32c2c51fc1598e3a782b4acc30dcc7d8565facbe10ec21b8c2aacbf313c21e8c10a11f0dd4847565da0960dd48225655acaa1b8432b88670ee54bee27b92faacb71ba429d5659a246346ab29c3f32ca5595e0d6886308315956370874d0ee5594e1998490aca30d94854564f8d561dcab06c32d2c1959364008868ac97133c045850eac9308c414b56478b2a1482b22c0590135590e37382d70405590616c8778ac7f057c013963d846e0f32b1dc7ab0b614dc616793f2877b1b949b843bb877a0eec303563990522222b1bc2db0ef158d62f68656ac6719e48cb80b10cae218415a56318dbe1b842ec562f8676126ab16c4cf0a21530e2b894c2ac571b8c8e1522b887a48aa9f9c0b101b127ee10489fb27e558a6373890aabf719a48d495faac4f11047c853eb919e4faab12d02f20260b147c5562389a615aab10c47f1e79587e3348656ac3b0a9c187561ba9963f0ab0cc2a70615585e07f8026ab570e2c7eb5389a7120a722c7c58f2b555856266870a8f271e4ca0556138ed61afa8d5c5f123554e269c4809cac231134a05560f8b1e1fd2b06c4470921582e19d8496ab77163cadd54ed834e44b40ed80ad29d94e36287938d0a19582613a915b80ba027a340c57b0952456c340560788260eac18556058ace15ac26585b4ac03195c8b29600a2fb19e4431917d0831580e1968492ac031eac29055ff85a24712afec0432b6957ee8df85d8abf315ec57855b38c3a56ca52fc44714bd57de26795c0abeb56d402080370539297e0f98a5eabe734bc43755f18cba526aaf7d283293557b62f885f329d557ae18d909b158557a618e8ab4a5730c6c23c4c15829e4ae25bbc431085a30525b6cb6d16ee2e1aaf3c61f0b1a486285ccf230d1a42e2af2c31d06362e9aaf1c41f2579578621a91fb0c724882915c15102e217244608639247248aaaefc421257957760d2842d2561) (q (ReplayFast.packedGroup 6 0x419c801824f049a090c87e8e112f2a3f2abd5c80306c553b60df94ecaf531b0c37884e50f7a1c52bd3c6c703fe5e9625697a392362382bd0c18b01355dee36a891b2ef55e7e431867922f95e762ef85e509d554c61259530acc31d5c15a508dacc23e9484b837f21195986b308fc106da42d2b30c36b2cc14fd66778cf10cad0cfe10293f5067d503633d81a7281953ae41083ed29d5154649892390aa15e6e31086650d1d5e663148850af2f561440957958076087abc9c0a107f220844249176af23017413780a0af1f3e347d6824f1edd5e3675e8ec104ca3b2abc5c1a703b55e26bc4825b04ae3c9abc4cf0b04be3c02bc3ced11c92170c76357858e0e4f4a1d3c819074d262e1988d290fe5261619684908c6b2004b3888128c5726144c5893124ce1a14343862b0bb615322a9c5b90b7a204a2a8c5530aa2178c31a57838cca07dc349578183ce44b2bbfc86311055df6007800b06ca1ab411f577b827a12bababc6b306cd5d0627184acae670b4cb154e9d80c2019430381890c364c22733ce931d3a0e3473346978b521a5ab85c621111e1a4ab6ac81d111a4ecab08c435039d578e0ad88212bc557ae1e98470abc70fbcae352e18e5e1c8c93b4c6d834a21749708686839f48e48c381ce9893312421d842d18d931266198435189156fe96f88510db2536a8b3c8110c36459a932d2652add2dde1ef95e296db2ddc5b641b5836a5cca9d0c825274151163069444ab330414adf52c5a58e4b129fbc45127ed4c060639300a41f183c90749258ade249289dd6f7227555ce40e88912c214e169c28888a8c713442b5416f896612e48f88619018604dc0a1919328c605baa6dc80310254f7e1f493dea74f069491c918710ba5662731c4350f0221ca5e1c1532ead1786ab98416897b398c0f781ed035a19ac25e85e1103a2b94a6d87ab10c60f1c2dc8b070cb64e9c5e181531595536e58795eb103a06b44318b050af25dccb6a94db1596056c22a83ef079a0be420c570987ba2ad2b6ad12f29aa2c1cb6a8af2a9b710c4a6d4bc390c619e49e5842917855b3e1ee8ba697870f1c2fa96cf2662036c2b68bc2ab571eacbb954db92ba2454ad54bc397861a122f0d2f3097b398c0f781ed0bc22c4c33e889d0c522b9425e94db2e1156ae1e98478a9b75b5406b8acb15865c2c5795291a6b656aa25ec15b10420fbc96f88510db24a440ad84bca523509494845e19cc607bc0f685e129b62c4ab96c72910a5536e73181ed2ef65d0473181ed12ba2454a6d843507de20840ad80d71586109423a83dd29d62ad2a6dce6303de07b4572520d886a48322f0d4db2e122c4a0e7c1cf03a218e42f05709ae5a2544ba054db835a19ac6fc96d50942035cbbe9709160a26e4a6d577d98ee32446058c2f2e170f4c212861128555c26b84972d12a25df43168acb15860f4cb85577da9ae2bcab96d35b15955c2660d8c5d2e5a4d6cb84577b87de20840ad8629097b37e40a396d5097a06646b8c45129d60f3411b809e9a6f35c46848d6d059634dabbcc4cd0a114f4633593d0aeef0f7c1eb8c1aaeeb186c303577388b24f2a731c0cd1cc55dc63d09580ab2b1cdc42a4e639cc619f40e4920903f521ce8c3923910e221cc31c9594aedf1b9c409576d886a243c489866d2472499cbb4d44d0bc1398e73181c90cfa119cbb4576b87a6487a731ce63039219f4bb4c0cd03f5398e7319616acdb207c42a561783e62a3aad5c9510d09398e0df8e62a7eb004c35f53dba73e0a72942c23305354a0e39188549d334a0c0b74e639cc63a640f98c769d33398c5894e83827a4a12731c0cd033a5da433e81c903f6035c74c93db1cc63a0c09e8c2714ce4fd2741c61325a64a044aa97409cc70674731813d160d398e7418e631d5239a4247838706da39f47538e89058e200c7528e6d8dbe204a731c38306d60dfc7378e711cca123c4018e6310260b2436f8e6c9d07034c06b919d28a651248e18e831d4a1a9c3988ea91d46123c73e87bf27ea30b2741c3831d6a3adc164848f1d053a6633581c90cfa07ec06980d723e212ecb3695850a6a5dacb0b95ab091a3eac1c58e98aed72bcc2c08b0eacdb19ac0e4867d03f6035c06984bb23e20f44ac285d50a7e5dac1c0816b070a36fc7e1809d0146123c41c966caed75dbcbb68ea91cd2121c2478e7d058e5daabb6c37f2eda0b24738848f1cc55dbe736837f1d4912eea2984bb23855db6a29838106fe39c4243848f2ed54fd622096f707d220849fa576ba8a60f441f08493174e20e49c45769819a5da2ad5ceb121ca56ac1c79453222d5da60e4867d03f65d445659767833a2c4abb2c5bf0b7a0d92ad5d5ab21c95d8e39b83f8aec3202c4cb52798e6e49e2bafc61307b650aabacc8c12502461c4aa9758aebb455417996a0aeb7106432b82e505ce17d42b556238a32588a8fed26723fa5d66a4d862f25d90676309814f087a2064a0a8d2f0c5e0672babc8190339175630d85d4aeab1cd428653f58186034c0af83cd079208dc9fa575390720a72ba8c89707d25012ba7c14f03a15d0e04c9742a4834904343572788a25c9c914574d858a3f5aba5c60307995d2606e878512995d1e30085688e3f1cac38f574580825aeaba1c627290e066238fc71f0d7d50362dd940cae8344bc5835737ae6e2b6ab9fd0f1205a0af482f573d8aea) (ReplayFast.packedGroup 6 0xb248cf8ee8b16f5c5475d989d316e3bbac5cc2b7132562de1c18efab16b1b748e258b3856e62c601d919cb15f0adca6558ad8492624ac55c05b02fe026ac54c2ef2f95629e41b8606aa13092437880552a11629627c987b0139628e378805512cd628613b9298b13f1bc40288966b13b0adc8e3589b9d763b341618ec2b133170c7a75897b12e5c561659714b12f3be415f8f36b12b25ac4b7977b116a01eac49c6f112cd44f601d913cb12300f49ea588f8c022132c46c84d1042622e40d8364b1131c5ca3a807ab10f22bcc42c35503fd607e378981eb1075c8c38c58818d661deac3fc80706cd3a0e307815107b63a0c897513783da055c0759137032961f611b9784ae6b056cb9a4873886a21cac3dd5cb09814cb60f8932ca7c7189441083ed27c561e636a84af27b34f641095877886a21cc96058758bba05cac39c037013924fe49f9444b0e34ce43035169904218a496f916910a161be0a3861d033161b631483f703354b3e40e92ceb0d718a4c34c81d111a5fd4426586782ae07840799172ae1f5c3c23c493f927e24c49da5857911e51b640e9366a70b51b49c251f98e76615a37dc6fb0e7911c623891f924c15efe07997beb017055c81982ef263d5bfeb7f841f30151d4e3a98520b0cb0fdc956586381e65222c30c66503ea5c2ab4ad2812d29617e35086f910262132c2ec62525f9616e1fa92ad8c5202f4063985901024ab490e8155249d61669c7819ab0af189428858558dce59d420994b5100623acbcb58538416081c1e257418d8e5d02c28c1b310c6116c20c50fb8de61d1487d584f86aa46dc8c4869d12e961362fd85ef0c0617d437d828f09ea1cf27bac28d0e793856c268f7504aa3852c26c20d04c23852819c1e122e5259e4b382289bbf40cc2718ddeb0971b5c3b95849afea1fc2c23c4630202222c32886550ad6180c0ef55bf90420fbc31495bea2bb02648ae5845a75a0beca4152e7a5ce1a0a05cd1970e9e02e415a5843883e2e12c20c20b04121072c1fc5bd06cd07660d381d8a85f0174a17583d82ae075a0bac17517e62a9c18c8ae2b077040c18648778cf221dc89490e90cad01de49088b700ed295633c8a54b073069c4ef89dd22bd60de0ac916ab06b5b6432b5833847e05fc38356e98d425ba2c18c4f300be135ab00c20704120c32a2cc67910ee5802874d1650aae1482871c615288d371639e88211b894036806913121be1ec4870500da1c643a43de90ee9f1f3e3ca2d945920193e3e7c78fbd057a3e027d8d0b71f8609147ff4e6784ba09447b8498d9cce26347d84f9f871a3e7ac17c377211960b6c168371070e3e82c16cfa906f64212c15c12f224610fc1b35829810202540bf93d2b04f18a41fb93e2b04b1f4cbfa582384f6557ac10c02b0d8a138c2e184af303f5c8c38b581d831e05f43035819830a6062c0dc02d2a564704890581980720a2c0879644b02f19940fa8690a9db00fca76581582b60f22221c44303ca1252c09c57f0d09604685f90d506fe0e047e596751d59582e225960aa867226ca19580f88960794248559b90ba069421d959ab01b027c0cc407f90ba10e41a9807f25c54f362ee93ccb01710bc23a580987be11eac03c5932685601640e9803911e4bc2c00d3470d7d16262c4972eafff079c91357fd912a5fdabfdc27d013d5fe631097f78cca079c34957f59336217cac057f388be4fc2bf8c62b0f8d5fbe4479222a577107c95d57ed88c64c7a996c62326595db60fd8f48919b243cbb688cd24724d7e2ee935eafd7114c98f578182c65e02bdec45d2f795fa6225931eafcf0564044915ca43f0f6c90f57e5a1e63f0cbf1c2c1205d31b663693a712a149061ef8613248211d29fcd3f911151e6e21a887325d11e562c591490f2a1e6cb7dc76d0d7d5be636b884ea4db5be493696fb1e41397e22082b49c17382c4ba4cbf903a2222576c5bb0b7a192c3268cbe955f2abc72a8f3b07123c82557caaf1ca60e0c72f4aaf87020e3c7954a8995122abc0398aecaa5b1d0ca9657e18a4a137c25657df856e1dda2c1c7b30a8e160abeec5f3076a5f62674cceb19d2181a778c4011e5e0ff42018eee88030ff42008ef0afb7141c97b57d9a24a08fc0338606afaf1bcc1218964afab15ac2d74fa5802a003404f4e8f9f4a5f54beb838d06e63a3a7d2d7d91f4a3f041be8fa09f4b0dd41c78fa4afb3399473483771cdd5f5ebea8e8906f63a9abeac39107160de484b57d3802a003404d57d18f6a5522be7c7b32a913abe01880351d5d5f361db9552af97591402c931f02055f260c885070145559e017956700f15f1e05491d52f8b038c45f88eea207239c47890fb845200141514f45a1f63d143469102a957118c3d581012955511e1ed94468a17189c8c980270112142abe1c43d29a55f063d187f6835f06bc0eb57bf83c645cabdec16302025eee0d381dea973051c0f794b8ace72064b3951ad858246b2bdcc3a906c13fbe12382591fdd5e36bc697b7a71a16d27d3d7b72f7239c41ba8fa6af730e2c1b98e90af6f3f0c754837921315ed670484e321b95ece266850eaf63008400980d8af5f007c00880d8af5b1b949c0578d8c4a18842da52598f86139457845738ae649624c2c4411309559eab38212af1323ac48586dd0a1d5b76bc4978ca1fb0a7c8e891baa0070814b6e890a9c23))) (q (ReplayFast.packedGroup 6 0x4e641083ed120503d6410873707da2152037c1a301ea2fcc09c8b2d14062e9c1f1806f17de454450396df14be2dac0a795dd068e2fc252fca0301ea2fcc09c8b2d00de2fbc5d383e3140e49ac5614a0394062fc407a8bf300de2fbc09c8b2d07da4c4c5bb8b6a940703d45f98139165a01bc5f783df140e0fb4989834716d503d6561806f0a522fba037ca5f1406301407a8b6b02722cb41eb806e94bf03d45b58139165a280c602819d181610dc2188bf124122fca07ac0f50347280c60240f581ea2fcc0f58ac281eb04e459683d70346302c40c843314be03d48a88c0881eb15fc2bc858115862ff460080f517f1068e0d1842914c62b0a0d1c139165a454460481a317e2107c920857f1e59068e09c8b2d07ae068a89bc46314c51a2e449868a980705441a9924c940b20749e5413982722b0a474d8db07ee481a09cc13917e607b45048a0530b504e60f68139226e23a46058a03180a282450294cf1806196c30581ed282a2fbc0ad83ef24024abc09b80cd17f24cf45fe48e991d24792913c873246547966048a03180a28245028139299e300c32d860b08ce07b4c318b6b225e257448a91e51816227421a94151e9211445f751e58c52280c602886308b2207444587a70f5630042bc91e517de0fbcc83841519c23c94c188a54a3cb10c41e992d9277e3c8a89bd86316d504e609c9137180904e60f68138a26f281450491e516d618a489b51e597e22824502842d244e2fbca67841f180649148f296cea44f2fc40d2842d140a4ff4b598c02a3cb18a40f691e4874f054c9f683a691d345445968679103a2234b6a88e925e22fc2474cba707ba0fec20f90b71e7a36241f7818b303a2fbc704912506a63ffc84c824711d23f0a8a8ca03180a0f7c8a8881d111a496c037925d16d5486e4469690a2a3302c5018c0507be281c5f7819d16d610cc40c8a5f243630048a887a302022fe4a09857b17f9486e2b88f2d958603345fe4a5f82a2184c343924112a2255447e9281074a0dd4a234a079816281c5b5937503c62b0a503ca03180a10d40374a03827207d4561493788664d6c1ed92c09207188444a95948d2f4e9c97441cda6c254d209ccac32f0a188434b928d18122ff490a8665302e2fccb8585951816300409c878123fe1324a698573126e24d45f785e711a62684438863910ba2fc491381cd16d504e609c842f17e104e62149857181604e444c8bf3086a10cc5b597ff17dd04e6214985718162284bfc8b6b086a04e2450c621243518de1f484988a530fa452f4347829e184c5048a05103a5dcc3d087ab181230042bc868712aa4a040b8813d321a495c60141a3903a600c6028ac303460d1c0f18b6a868f01bc60241a3b0c601bc5b5413983ee2fca037c613289e04f46018669029e5d640b9806d027204dcc86861b2b0a49f4253890300de2e9c0d18bf3158607cc1a397531e59068e309814f2eb205cc036866d321211e47d983152ea501be309814f2eb205cca27802b026e281c501807300de2fe48f88bfd0cba57c44a88953230e24b40e681d10c6e068c45088bb0a5215c407149038c26513c09e8c030c36053cbac817300da04dc8fe89030cda210499f8ba700e62b0c5fc91f1261a2ff4600865d2be215c44a9892d22b14cfe1f983ed17e62fbc23a847906ea0c5499f83a0b21b04dc09e8c033217186c8d35909829e184cbac92d30cda0e2c23a5907b20e056c1ef8b2cb20f53acb67586d813261b2a66d4cd1e3164160ab9032b207055c07981d6af0b5e145fc590185e60bc4bc55785a2f62b0a9b0d1c129ed4c4e0b1882126c14bee1ef9312a4fb52f4a29459d840e081414a44f78032007c0819600884f109cbc24047a2c649f4ad286db008e4bec27b859d0e7963fe55d857b157163f628285b4b1f7206cbcc58f99dbe097c75c58f7903e1c7442a5161903e206c9f351398c0a44e404c885722c14f9e3fd93e70ff163d633b8606b1e70d340f9849a8b930f5c2e449179e2a245c79058f186ce0f22c77c6d927f55d06017974082cf006c01281672b9d63b630d88549feb207431292e110a93fa67fa825b1fd163ae7338dcea7f7207465f93fb110963a640e97f529f948fe039923e924b12a449258e79d72096c76f58e58b7e16e432795d2b1c7117c22683f8b1c300e40a558df808e1302c6ec18510ae143ac6dc15703c245ccacc81948b9310f440c815110ba0d4c2e458d986e63bfaa33c18902f2181a0edc1dd03b6181432a9466b1af0ceca34587d876a0edcc3e45d9843617623ccc42b0f3117260d285c8b1ab168c8b15721827a24fa47fd721276917262e488feb1a71b5c3e48774b1a301548c480e1117e2392b8ac7490f9e1dda8cfc75d2e2a467cc4d58cf8a6a4beac5dc6db27015f1605485472f8a0a928cfd8bb233e0b0c15b89931e6163360b5802b00f5632e30383b72d05632637898c8b10b1bbc38a988512d1632638a9505231146be02191af26b9631e3f68121069d01de026802f0d9a137c03b97e0b18b0adcc5a58c392be1e2ac60c837306d62fe30e9268aa0f0954a8358bd806e0464056959905e662a4b5080d8b177467c15e82c32e2a1d74c4d8f0331760904140828304d636b479a8ed92a0f1bc4271802f0d9a5e9c0ff875f2a0d62ee3ae97150432626ac5bc2b72339467eb8a82b71d7662dc7768eef0082) (q (ReplayFast.packedGroup 6 0x5c3c83390630fd20e8a093cf450bc6004c3538cd107de23fc52e8a5329aa2544498946b01b65afc4fe890b07ba049a47fc43502b618a441084a308a207b4674412799c635b4091812719710d36ab988970bc60d34b138a24869b225c33784c90c2223fc5138a31298625448c380ef138e053c7c88429088e4bb450686331032251a0fcc5e3135a3d144f089d303f25c1452d41f9912e0d342f18a450cba11040fc89cb264a2544498947101b629924e9c9e3148a294c519865d13a61a124f1d7051e3228dc51a49e18bc627822a7c5e3148e0cfc530877f135a153c4f0c9e32e0a27822a7c5e30a9e29143bf8a47067e3c6451b88ff146928dea6a89d390e625422a7c5e3148e29842a788ff912e589a2a7c77f0bc6153c250865d1bf219a4ac2813713a628cc47f89c893a719744e9895112aa24c494093b52726272c2ed83df25a5274e99289d28a9f1dfc2f187af146e3e7c49889512986492c308854e9f3f1dfc2f187af276a153c3d0922714a528de5198a37276a4e5c92549ad944e289430893b5126226b27a2c81d111a5dfa78cca2725e629725fcc3312c39149e9a686c70d86149a596c89d1eb12bc6312850e94cb0c4444b86af00365014ba883f3047d295606689bc94971e0453d44998e1e4b6a0fcc1f907ea1262524c81d111a4da251cc7e51eb1287e2e18ea493cb112c24b49df83ca582a4ebc619297527363138a54936b10ac96049b3885e2cb24d5c1632f7526968179061057a43ca4acd4ff28aa5692340c60b0d01100679784011e31153e53285e314910cfe4de854f067e29ec44881f3089a0ce424b454f8a9e28fa19fc33f136a153c1fd885d135628e44e489b30c2625644ef925f1422206421c89df147221ac5308013003660e44e68a350cba524451d85e3148e26924e6c67b0b76275a4d6c951298526ae00980250042006c4ac89cd135607acadc49ab935a11244d549cd958627324d2c65d133125664e689b514de10ec0d2861325da461c4698951134a298453489590d0d273619f89d2936f1134b01433f95e207bc1fa833f112e58ba19fcaf113ca287c7a283f507f6009435c839506d20cfc926835313cd0cfe35a86af15e226d44e689e5143e3d1496a87ad03de0fd41fd80250d720e541b486290d4e4e541a989e7067e26da4f3d08d20663e7cc1649b78036008408180130d721a9c8e1890b04e2279c18685b305a6479452589b717f2428c3da90a0a06742341c1982c9e8b12846fc86b90d4e204a636c8391f4d287e00d89cd00422bc4bf4810303de1ad4ad086af13ca31b43d683f5072a0fec50f8491065a0ccc15a823f0625287e57897e900260094010801b2b722bc421495a113ca12846fc89b5034a0e541948a1e98db12846fc83f50d721a9c44b8813109d2bc64e6854f136527964e6854f13ca26ca528c57915e1279e04c873b2b3d27964e683fb13ca279c4d649ef912232fa4f3c3f50d7200940ad882131e1279622389ac939b153c0778a3e937f0bc444249b58a9e485451f454f8a9e274c4da89cd0cea334450d49b5939a26d44df854f13ca5fbc1948a7a93cb0e54310867502ce207419489d4939b294453749b594a2153c4da89cc93af19acac649b593ae055c81980f31369275e1fd89d6939b0fec4e689d78c4219ec2dd8665034e5fdc447958c937f298452889e50a9e26fc53389e70036008400980250cea33444eb842b08ce0fec35a86af265a5fbc2b689ef0f5a11943c08f4494cf22549114a5194a227ac93c8c6d14f64ef40a69217230e254489784a11bf2299a636c42d14c231b42bc895992b229d293cc54f13a529462a78a5124f2274a528c67b0a9e0fec35a86b914f6274c4348cd114364b8c4d1926714a21964a064a5194c2535c52886850ada15e44ac9593161d49e60ab93bc92b329842ba856d284e294243cc621112a2562436c1f52519178e2d394268a9f298443c83fb0d6a1ae45bb92e910ba10bc4f58869034e503432c86650cd219ac4368a6f14ce296c89785710a2a2544a1d89991262286c2f1845d0a9e058c9b6515187da0cdc93c44e9899215d48a8817309d21b1c1f1934ca5d321e453d4a7187da4c4a534c85d0f0221c250fca7114d24ff450f52c1834a4ff243cc87916ee27aa43cc879143649ac4de51e5894212943358542a10f2074446925c90f310ac1ed908710f229bc20f9244a10f188444797f690f321e453348c987c65b0a43cc8c907f6009435c881d0c3647941b486790942119c25285bb034e569c3348657107a21e4bbb8a1b131f0d4c2159086919319e440e861b2b9e05348f292c1026e186c25084672fee569c405977714de286c4c7861311914b062509586a55f0f7cb7f525b835a1192926c2892f294906c4b989aa3cb19ec0b195ce81df0fd407751998c9a191c30351518c224baa87ec7410d9e1d8c8cc94f68f1f08bc1a7478d8f1a1a743c746638cc61a3a826c6a70d6a1dca824c76f2c253cb648688f09cff47ac9374c0b8c42223c4264c0985f6124a602c2cd22793006142962897fb14d4c3d47918e8a1e425fcd04d20b20dac1c090492cde39fa5f8c151282d2fbeb14884c96d752644854b2d8c2611d44878911122648e494092672ed205c2561d2e3133e240421c88191805297e37890fc940f5a540b94a038f0261da1a3c245209d068e32b852d26b9) (ReplayFast.packedGroup 6 0xe541cc91dd1a6129be52a899319f901ee5438a5519fa35045378b27048209ac13f82831a4234cc69d86c52cb634ec3788cb700a234e401784e30e2e25a44b78355116a08ac1eb807a964f2954b808cfc94df295467e8a6f234234ca537ca87196e33240158a5519fa16e42fc85eb07a205ac0cc8a6f048209ac1418d211a76014437886c5304234e48de84d9311129be5438cb702d6295467e82050c9a192c2dc85f50bee466c69c85c3164e09441348d211a761b7417586ff05da57345378d3f0ad62d345a48781168d2bb63738852950f295467e94cb14aa0b5c67e4a7b8fc61dca53bc03d2e2d29d636482490de21c52537c7e10faa2bb2532c7b70e2929863e9947294ab29541c68d3494bb0614c704a1189c6284252acd4114aa34cc41e8d4294b753a43894a5586fe34d22ddc0370b7616fc05696e694a7294c68b82c319f9294e16582bf1a79292e2f596349273149449c4a478e6e2ab2522c6f32a3a5c1c3c54a4380aa151c51fd51d11ca22fc0714a378dde00b413084e5292a448251ac5b92c3d28ce30692aa9463189c04c92189103180444085628ac319dc2fa85610cad28a686390e50706445a4c6c98d145253ec73483871d4d28b662e84a918dd279e4f3982d2119279ec1789e694532634a7d837f070639ba513c22523a219ca205c40d081524e650084df234a24e42c14a2589ba153a511c3ed06c5286e3329430942f1f84b1b4a158fb651ca466c4351199284e30297dc942300bcbd34a0d80625dea2a7c0350a9d076e22781da941300d4c3c4a018d9a5f824ffc6cf23591a0632e868089631b5425849fd857a54b2169c2d31be527ee40e8c0a93ef1d24c6949f585225f224f9c03b2f2127c6ad1807093d700ec60049e385ae562a4f0c2dd299102ee05d96a293ab199c8b349d3ab2201c24e7c0712589272eb009726939319c494f49c78c925a024e2c4512c0d270e0f194968977199c25d49c18c26513a4d8c1532ce526b6308970c9353184c96949a781064aca4a6c66124f523fe21a9558896300d42584875852a062c14b486d903e1bfca7e47c78d421ab440f87250f8b63b440947858b36225c91b478383de0f9c24846af84720f3233fc83d2b6519be43293a08c5705ac03d45e38cd619a4365454f8daa5214109454b800a000cab891208a93010c263853f294e4f52294c6cf2241149e1078dbd1f5a09547b743478a4e0d1cbc7824b04a63e5a293c5271fd2095c12f8fec8a4f3dbc7b682651eed0d1e1218249068d13a635185530cad139e2b88b0289571acc3518812893b2a1c54543a384064674351800d05690d3636794f68123189c0488194867f0c848f391ba83f33d9c7ac87b31ec907463d598468397187cbc140ef823e07ea038c071067e03bc0e58a31111e18844c189b0839703bc0e58a7a81df01c40778a750c4222544c189bc81df26f435a886b0d5e1ebc3d68a610f0201c43108dd503ea21b406580ee8397601403841a1a33e3c32077d2c91ec1037631097fc80e329bc19f8a2d137a4c1c52a8a5b067e28b452a89bd00e229d406e8a61103a5dcc3bf92090ae228fc31596ab01bf426c03740dd94c227ac19f86b50d5e1eb406e8a2914ee037c51d81a101de273a0d0c0df147615c432e866f0c26053c9928951230e48e42948c2d087a44ac40c81d10c6618e443a894681bf15c432e84350d0a23344a8961126b6036c61680df139e06844fb8335251106861f18479062a0c5cb0e8a0081bf11444108cd107de5cd46b483dd13ed037635a86af0f5a29844f5833f01ba068482685710cba1a144a880df1cc629ea06fc5710cba1a144a8893128e2036cb8284a10946288c5218a3326b6189450880df0ebe5c645f941a19496298206ec6b50d5e1eb44f580dd14f5037e889862b1ec21f14091936281bb29842b8865d067e1e04342862b12a20ce42a8935b01b6286c5168013004a110418783112c3a4a244fd92c914120c643e3407193d6298419f8a55137a178c523854f03f219bc1a68a2d1e8a03740388a33146a290c50884c90c22054c21e8819298625448c389470c664c9a038ca7b14aa26f42f18a470f5e298403880df148a284c093c65d2521037e2f18a4729aa25449ad8a15138a1974a6a8953125a29842508df9142e12a48ac4071886a1e0c3c2849d0c26053c0ce8d2f23fa5d643438a151352284c4d1895112a6255428a865d099257ccb08920d125a249c40b80df034213a4039807081bb3d142f187af024e184c0a783a301ba072c34389510a925842038c52700e2139c25597488397297452994c3099225448c389310396152606d96be81bb053c06e8a5d14a627f432e807307c619fa06ec14f0c2612743c28783086a34bc343866d23fa5d644a8895312aa268cb08920d125a249caf980db01be03742a585490c5e068440b88ff13ea27cc4d3852709d201c44a684ab09cd23fe1f1817308f201cc18a83172c3a27fa1d1c14f0c2605a400986a7003628cc51a84c90cba530c4a88955230e24c4493833d0396036cb5f961d13e2028410e807325b619fc0e7c26504be36ea093c5e300261a9c0938a33146a27243088cd102b60fbca6194eb12aa0cf44f88927121632e4706806d0e1a4b6a093cf450bc6004c353801b024e272c4ea94d5086a25440e7833d08a2036c944961d138202844e1821d062e))))) (q (q (q (ReplayFast.packedGroup 6 0x266c96785bd27a60d82a67c52d0a6e195aa61c18b1e79529e9c382dea7a7005c0aa93d2a943228c16f549f87a62cc28abd49f1661006600c8207002208148ab829506960272a4fc3d9165149563d5807124a9527693b93a2a9332764616439da10a3fcc1ce90aa9fd7412c82a839b1fd5525e18e8ab0a92b04dcbb05491970a10ac5ba4cd18cf24b7caf18cd108be63bca13548586064e8aa23c23324ed12662bb8498918b0f6c46294469257053caf048ad893201cc456892aa8f305640cd54718f7e3d42a35c75f00dd516e40e94d92af1513e3288653082d26de44889b6a877213c40d8812a8670fa4ace540d890e5032a18d0b71d5234ec1c491a321ed509e1f788212f31505e2468f2ea81b123c82a53fd8ed25bea9f6c59b013247e2576c6dd15d94f762b580708aa315e42a853d98ee21fca9e6c81d11154f2e080830ea77f41842468f02a18f10cc3098475277e487a514ca2921ca431c1bf83811fae5bd475853bf8c5a5c0a1a4c73706914ef60f08f3ca76b056c1f795c8a74302ec2054a69887629a224cc61500e612629cbd3d90961384e104820b1c254e560fb9432a7270d9474752f9a5f236fa9c3c041043d4dee10582051d1d4db61248ff2964738247e1826121d92c8659183df07a62c82591cba907ae2c8a973c61325cd4da60c898289d23031c04a862726365accafb4d3b9d220dac69d4e91a1320e0474853639ed20e44730536180a21bc4a3c53599c360c9a9a6ce7b06154a2e9458fb31f3a098c6e5528ba51637f412b8deea51709749ee500f8d321a6c3c54f999f32403c15f82c51dd1403e75e82bb1d753e667618eef05723c0a7c7d6251f1e5a248304f8fa5160aec7ce4f89894612942b180709efb3e3c8078f7d05760b247c44f7d9f320b0c7be500f9f1e516c165900ea6970a1c8dc533f89461294038859726f54c9e05882b4a64b17bcc4753239cf61fe26a4cd490fe54c4e0588e5e9467197c51952f19cf61fca805d00b1f52406415c904aa0174bc480582c51efd4bc615f82bb1f194bae3fb86f90ff54ba63a297c49cf71e8c0388d289cf34ba473c8e7aa5d3597473cce7907020dbc8234e799cfa0dac73c48098d7620944048026a5ab0d741e7480986ba2022962d7131e2518de2238636a56700ecb1552aba75a144a77cd19f1df14a7e01d956d28a6213a93ec03b04de4672934d27d24d14a3e41092cb07994a3641083cca4f7026439d829ca4f31a8c35293230569497e09e933ca46f0d8c1b086b3003a0ad2906cf5b1e9a13747a94f1f8756104a775c1ad0831209e3d388272ee53afe75f98f91dad3afe75f8f27048a3b2a75fc24904a63b02729ca8d2446052a728c9171ca248244718e489ca33bac48bc9171ca63c5c728837f07063afcb7a8f1e9ca70db41b8836b06de3cec76196f51ca9245e7908f15122e0dd41bb8e532dea3caa728cf151e2e0e0472851d18d521aec40951cd8826473420c4a5fa87e4744452454b8a96297a724ce491e423b0c1c28e549c933924760838b1ca539261bf83811c9148269479209071a0e0c76052099e560dfc7684ef1956615fc5554eeb9cc62abc8d1800f2c51398e022966f0d4a242a200c4011de2398c1ff8eeaa3cf42ac7da91e7070e0e1486988e31d41479e8558fb506da42428f2c81d1109300e467890118051a563328694a37b0564b98504f8cce186c9344fad9f5a09741318f969f5b413c12c8faca35b188434851a18986175a8b3c15703c2065220ec8630839263e1e9898ea2b31ecc3dd8f0ca25742bc827846b217523a631488e8a147058c22e93ae8693225c9eb834922c22152850c3f3273e213a846c7b12a91418e3d89358a09b222c3ec888491bf01d446f9534a0671b2413091209fdb154c4264fe980e252743d64f9f80a207fc272802b23dd3dde15e91e113f93db642f886124aa527a78cd5af212939be3788e0a9cc73bc478b4df3a1aa4264201902e92cf1bc436489669a635bd46984ce999d2373a6eacdd513cd365e30d8d97102221326eac1831d1d335e1eb8cd69b3f17cc69e92ca9b2f1b6c36c92689ae7578c50c4d6d8c1e2c1a6b5c00f013d350e21590d49a831b0c3a093870e2534fe40e8621279e34f636c88549a770dbc7544ce999d23fea69cd257107a58e21c9c13d0c1e0e4a69ac3051ffd34ce2168431182534c647586e72f2d34b6022821e9a431b8ca504cfdabd22c3a674c2611ee1338e2df983e99af0d4c8424cc990ba10bc23a9221279a244a65cc7f5113932de0c580a2981713e49a54c0199ae367c2e18d96969b093ca8745118b7217d42f59717097e00f42884b499ae6170c6b54b478dde1b141328da2964f16f42dc976e94df00ec14297a094ab247c4bc896f29d21c52315d7230e290ee6086964480f734d4327864d0b7a16fc315841908360d941ca83b90752348403d8d2d1a6611bc1258a5519fa512469e82c914de493469d87bf0de20cfa537ca5519fa010469985b90b7e29bc0a58381199129be2fc85eb033206fc0cd462b8b7a16fc1b38d311a6a295467e85b900820dac1ba862b1a6629bc6644a87850e087a537c3f7029518ae52a8cfd06ea0ddc66496f51a8101ee52a8cfd05ae295467e807b04362a1c65b8a5519fa01eca2a8cc900560904135827f050634846998d3b00a21bc45378d3909c618ac45783550456) (q (ReplayFast.packedGroup 6 0x1cdc9eb80192e3a1fe436f8123250a49da598c1a523f64af40a98b308f1310a418a82ef05c60ba423b8e43205e3ffc487805501521d1437991870f1226044bf88a7239e08b49c882a4970358746088b8a96a30ec461c8ffe966f169c74846379886234c31b833b1e7a07bc0f993df242a597cb108b3716a20ca45644b1b84b63f0a31bd21517022e7c19d863703de2c6c7088493088e2e8a708c3e9282e10e45b946378c6e126c5b983f515862c6a621d57311a530e61278243049a43b4b778fc2982b2bbc0398ab098231194a9990d497232e442328b6f16f2435259bcb3707ae30425a8cb5107ae30aa5d1cac316e52e361768ffe96835d6c59a48d391a6488c5858b1f83da3cf2469c8d3163e3cf259ac77928d643ca58fc1f703e62c2a469cf3d11a62c7c0fa8b9c91a73cf459a8b1f11a607d45a78c4d085a4af486a83db08be30a259acb1f130631c258fcae5153e2b645bb8a8e952f46042d790e491a7234c54b8b1783ea3cf24c1c62113052a5ebb48f3d152e31d45d08c5116ee2d4a54bca9721e62c5c708906095cf2ddc56c4a97af062c5c83090d5152e2a7463a8cb115ae566c9d38351121e11d40df8d3a952f11941ca87b521ea0c1c18182fd1c863ffc817805513fa23b44538225045a0c7437a8a9715ce2b3c60a8a82962f2e8c8798779056e2e3254acb1f162e2a542178aa0962f5c0c58b4b1f966a2eec621843500e62c7a59ad703168210ec59a4ba3aef22e8c5c190d505c6555c81782b72e1e0b041a78fc3037e4d4413f8ea91c1205ac85b4ba3862a2e34b82875f2f0a32825c6d55721aa2a7cbbd8c772c4e2d525c1cb83187232c25c1cb8d174610bc5c14c39886a10ec61c5785988a1a5c5cb5779aef20d3c15b955721aa5e0ebc18b85171e10bc5d2578396265dee21d84351875555e23282e305e20bbc1748395205e43d47218fff2aae4752bbcd3e308ca43541958b6d2e0a2fca4f9ce091f8627cc7ff576991a65d860fb8f3c91a7234cbb49760aeef07cc79e57698ef23cf41969061195a38463bc8d891b1a03040e181bb23da59c436b865721da1ee43e190f51c224392bb0d0f328d65d6e0658b0aaeb30bb47d8546b995a51ac64e48d391a65d4e0fd8f3c91a7234cba8c0cb0ef1234e46990f29a071efc361989291a72d3c5ce8cad18e232bc6268c4f24c21a5c42e88d30f6a340a8ebc6a523ad1d5e3ab8868ae932f149018c2cae77047479e5731a33e3cdab96c03727115c9e1268f7aa2d362c48ce8045032521b64369168ae3343dc8e99098ae271a94c4046af90561abab87cb530ebe2d12b86cfbd06da4252b82cc750ebe3192b10d705282f505c2409620ae0b3c8485b848721552f0e21e8bc2ae072a9c0398adaa82f505c86a42afa2da0abab7dc48b09123cf2b77d24d1c115b9e240848520954f6619893d8adbf1d1402886f304525c1c3c453e9856e0ae49f48ec28aa31e042a856cf9dae091c76056cba772441a05fc0bf02514d36119934cad870d44a3742af855e10625fec04317f90e9e21e83a6a59f2234967540da81a3cbab5fc6f30f1552b6123981a9c23192c7084187830a061a9dacf8929591d6e433875aa11b20849da4a158d86423249cc02f1271045608a8a14aa8f1edcaa356ab8c7a6392509c5f914255a5612a97a8a343128c8d05033805a40ca6cfc6051b3d34fe4478d3e940300bc50056898086633ab40c6772eb555660608778821f043cc5447958a321e529edd55927b559ce0189894acbb0954c42565b83126372b1cc88d31d14b3e7c49848a55b07b495650e9911a4b3a708c63f21d1271e1208e10830f061c4e3563581526342a84c6c92a11418e10498449a531bbc8314b3ba2da34a4b654b1f967610b458f562f8a8e29129d7c99312b1385699c93ae83a338548c241b5905207420a0c1410369507e2ae8606a3431a9c35c941e9edb128c25293dc8f4b3db43d245d58baa4682b13cb7718a558961ef89a8ac3f186c408972caa5b0a9ca96515798520ca46264baf975e455ab0ec46516da4352b09c3512e75582e4468cd08ba345dc04d4599903a0742259c6212296166425985d1101e20e4bbc8666a75f06cc22b93aeac0f1e7cac053afb0824eba333c5b913aa199c9c1d16d30014d1e40f927f22da4d1a966c3c710ce45b493f93828bbb488423a85e70bba4b320f4c1e9320558062dc96ed23d957de2b28070abe71d7cbf84baf87b60f8c5d755cf8e3a1fe2adcc2c121e556be8f58774ab4701c4076447387ba11caad0c2fb21a1531631394c4a5270fbc0ad92928d2f10d434b559fa092262aacac451079156462c997c0ab1b207c40d9048a7db10cc21a8b72a273180439b93ed2271561e1e983dd175d507e73d84a5283e01c203ec71928ea01f2938c5f30c0a21328cac7350c4a4652603c3ed27ad2fa6603831717d13c569388f14aaf32084c0a50c787b6431a06ac8212e69031606280d526724ebaa1cc1b308ae50e2ab8c6db0e795566103820505255526858846d21a10f26410815b07de56fc1e4552dadde58624a0c4c90ade2502a87d0d508da42da826c82910c6115482652c3a5863c4aa7dd13f06c9535e23181dd290601c495541dd88c60744080860503b949ce72a8f310b863cea22dd27308b618149aa54d59daa3c2c12a8da893370fbc0388629111a207433c87351082) (ReplayFast.packedGroup 6 0x43cc4d28abe963f40bc83082410cca0fec15b8abf161b43cc580c2b7048206b46c48d8d2caa47b486e82170dbe2b567e190f7141206fc2e18ea8957f19cc3df88ed152325b438c49df89ee41841208665152e151431089df0ef243cc2ce89a500dd167617d82fd1c8643d43da859c93bf0fec15389df151643cc0d68d891b1a47b410b86df1f8643dc0df83911d512a2e81782b70eba19cc16f88ed04da0a1c14288a71ffe43b40ff8e0893bf0a9c0d683fb1b1236343c890f323d6612c8f686df109d1e4685b902f056e1d7416f81bf042e46fc7548791109e215440d97968f2346fc86e80330ce623b4459824104e20a247ff8e0900a205ac03a459d85fa0bd428ed0f51ffe1d0452244f7848219941fd879109ee2a5c9f18d8d1b1206b428e8a9721aa0cac3bc90f304821cec876859d21ea0b9c8b884130d5a503a2cec7b10dde30b42198d408a3b218c8be44f7adee0cac3bc90f3259206b427b822f0a3a53ac94787c71b3e48a228ec22f1ffe0e54146827f051616748768fc31c12541c16090dd2bfa40ba27bc32b0ef243cc12086650c425e6c27b8273051a09fc1458fff21da3f0c70486c303fe0144c4988e10f62235c87a903305ce5f8a27bd6f721aa0cac3bc90f3259206b485b84f71c86156417582f32d023ffc87a886510ce0e6c9cf8c2d0f6243b227bd0b72dee0cac0d680db09ee5a044328867273e2154300856b05ce503c20944f78a8a5bdc12086510a3a155ca27841921ea0b843a08fff148a1ec48768283273e3f0c1af84f68f230bbc17882e905c6390c87a8fff205e1d14a8e80a92dc918de0fb83f30935152e140828313e503a60748637168203a400c81ad0f225fac2298163256e1124b7b91a115c2277c5458a910a964184b568abe8a975bdc1ca83fb1b12363417582e51ffe40bc41087350c4a213487696bd043648a47e186c10dbe0924adc854a9523114cb7b91a1256e0a9c209835901a24eb24efcc9508a60e543d78241045e3ffc4ef8a9109b21ce487686f12376239c4a78a750e2a3f0c3638a9b93264372548c5ad152243924efc3372dee4684a1c82a72c3221943ce8e7b20922c023c8cb4101d200644ef8ae108ae4354a048c29086632ba37bc2f71f1d1676145827f051a09cc7048fc321da3ffc36486f1295903a600c80e916161e44a04833d20c231c42ce845121aa543c1f686f7086a032c5f446f788a2543c5b0831718722da47ff82a71e3d16766388b0b173a2a6c37b859d216e0f7ca4f459da81216741e88475121e32bc9ad8c28959f183c97d4a9b963e2cc237bc1ed01260fdc9cc93b280af1bdc02b822894ff2d347ff4791aeee2c2a345c8192bc113de1c3836d2e3103a659a80cb00322cd484d80e920c213dcba9868b15361e4486a80d50b391e4600c845120c21a2c5648ae107ee0f4c85b468b9612525c57044f781d2110424983f3166a50cc27b83fb166a0adc2a282a70882124c20980f5092e07bc83080d10772382434583051ffe0934558468b854e54b4350964f12160b7a07ad02f1c860c3c18480a9287e0eac47688ef11b222fc07a8cbb304609e413690ed1c1240cc7e140f58096038a074cb3521360cb4ba980f521aa03a41758b9d0b3a056c1f7928c81d32cd407a8e390ca20a9c20990d5065a0cac817909b09ee151415b83fb1c865814054943f05da1ea447688ef1ffe229c45f805501d216741ca8a5f045a1bc4876868b2b6e0f22345c15b1b12363426586270c0e37141d786dd1f611676b438c73087a306207acb35065a0a9c81784f70a8a0adc0d683fb05de0bc41748e4321ea58147ff80a9287e1bcc3a2865100aa29fc47688f11c16106c07488a7121a0d44116879107aa26c200cc01911a6006431b801901ea2b3c4ef859d08ba43545708ad5085e2c322cecacf00322e043458f3d03ca16725c0d3bd00312d4615b80d896632ebc9724a8b9516028c60a8e08965300dcb224b01842e0b7a567c019210e03d2549c2ff0fe52a4657c8b010ade2bba53fc745117a22ec45391cf2a2a0a8c1208a7d856e0d3a442c6430c82118c44249f3af6a43b2442d3771109274e196849681eb006407a88d383ce3cf23c4cc7b190215f464940f581ea13dc31b801881eb006407a863783c63cf22ccc57d15f103d62cc80f502026414bde86370d172a2c6268b0d10ba487c564463782026414bde859d986e306459e8ac318e513de58485b121ca241c57c40f583ca3cf200cc8d30c6e00643329223253a4a8427b868b0b3a03d409c80a31c122a5486a878916ee240e568807315491e265408a9114fe274c34b40f58cca4a8494e9223027203d4541459d8cca4a8494e92230272028c704859d14f91a2e27b96a50031167654c8073152513de27b961d18222e4227bc0190cca4a8494e92230f5e21ac34587a100e243d43108cbf08522a7c2ce878909ee5fd49d283d108ea243c8c396e3242e2b622ced77110be207454180f51206288c84c8acf06a6306a07ac0a32e06382200ccf3d161607b45ce80191702313c19e90d520c231c44e980f513e62eda07ac821067a1cdc1f680f527ae08bc2ce87330be60a6c3738d150246200c99149f396ee2ca24e9c82116a242dc91e82630496095c4f940199e7a2c2c0f68c712d2220745ce9253281610a400c8b311899006619e87a113a620741e88baf247a))) (q (ReplayFast.packedGroup 6 0x12bc40b885b06f2182c3ff44c185ce43d410490f30ada1ecc4548f8909da437402184c131764dc43f8811d179e269c98044ed915243d487987b30ada14945008bcb18fa24841a587f1116e4dc436d803f1d5108067e186cf1c1219f427690e502422da41a6820111aa2374b44804312be253c8769371205e2e0426c8b6121ea0454721984f17192e06872867d0b6a16b43d787db0a8a450487a4b699f8638246c48d8d04822c8c123825d0fda3ffc85b85b10b6a1bfc4258a130996629a5b0c7b12a411b6e13b828d1ffe42dc02898cc8403437487281210cfa3824367821311ba253c27d85b509b20804ab344fb8f5e1fb43ed90ed21ea138ca9044ed9f8638246c6856d16d2437402186db04822c8c123825d317613ec2768fff216e570437f8a13106e462a36dc6cf1c1200b41a688db11ba22d44a78b810db643b427287bd2d2a1c547ff86ef16c12e06704938109b201e4100c04d00a208025b4cfc30d9e382426f85251402153c48f824712f23ffcbe78b6185da43d25a0c03b2e652cd637182d922792cc63e69472963f04541768e431ffe0924c2788d504252c6e4a7952321e92c5e17f90f4961b549c8174b0185d6390a56ac2b72c550446088809e957f1374256455f807601642af8289013d2a5e17b8e42925f24bc2bf95f894ff0bcc7214125824a16d250dc3371551277e15b8778925f2bec2c08ae8914b439487987fb0a4a2292469c6e1270122a627284df21da2296c5d90dc8ce7390c2e8c1071e7913de08b8f3c87731ddc3a78f8e853f047c79e42019c860bac7ff41cb906e5f6207ac4d9051e09d427c90ed1ffe43943de8a7481d30e6c452401981d22c5c07492230cca006407a81cb0f5e4a840518e09053e080483085d1174e13dc4f08f8f2446028c70485d12b6a00fc021894d21ba0ee454445d184b2098c1338fc3216e4d2c87644f7a1e641841fd8ba711a6277a100c2010fce5e6a100c29f2446199495080a31c120fec87984f70ba23ffc17582e905da0b8472190f5205e0134054874104020a9447788f1113e19cc8cd985521ba256487b849f005e2a2445485c3025601040a58ea88ce71ebc7e18b230d9e0b043f698bb0eca439431bc52521b9174612382551f86278c87644f7974e13dc81782c11f8646e48cd90ed2f6a2f4227bc7af05c20b941738fff1c8643d437987412a3a29144738547129e43943f690ed0d861c4a14fd2230cca4a840518e0907f60cc41539061205e13dc14f825913c23f0a14fc2b70f5e477c1aa91b7287e0a7c1508e43000a1a743a282290b3b34d487a44f7a05e418415b92230cca4a840518e090f5e0fec8798673236e23cc31b832287732aac2548aa88397072cbb0834f02ea41820e5c665035a36246c684f720c2072c8f583b909b2286cc2591ed0b3a43b43718b1a8b3b0adc0d68d891b1a59548f690dd0dbe1b8c56a43b98396418491180a31c120ee412c824d04ce3f0c7ff90ed0dc64a621dcc1cb2446028c33281ad1b1236348f5984b2caa47b487690dd0dbe5ed487b95a5179a170c75481bf1e79072e83082a7205e0adc911866507f643cc16f867301a223b4453859d0c3e072c50d868f0ba224bc70483b901361414721805d14fe43b2497c2a720c218de13394a721d91746b4b8bc68b3b488c0518e09156a09341338fff21da1bfc97a44f7854e0fec19682db205e0adc9118d891b1a43cc33988ed11b213dc30f8a1b05ae3f0c06881bf1d5200c41c88529070a3e9c87b90b710820fe459183af0ba113de15b80a31c120b5c7e1834d1646091c12e8fff216e21041fc83ab215103d60748665003206b46c48d8d01ea0cdc31b84f70b3a2fcc49789a51f1e47ac54b492f866e418431b8bf311a643cc33282b32542488c9a8877b2b6a010c39690ed2f6a2b6a469c2c71f860104ada459d803203a407a84f7066e418446982410cca06b41fd8d891b1a16748f58abf205e1dec39686e10dc6507486e8fc31f1e50f446a91b7287e0a7c72180a7125d2afe33281ad1b1236348f58a970cca06b46c48d8d23d60cdc3bd872d0dbe507405d8657082242a254bc6e30ef51676074801901ea0cdc830866525421ebc12083fb21e6277c2ce950f152e3f0c8df828504da0a1c86e8e091ffe43b4366989e952f0fec12087af066e277c8799061058e56d401485291517235ca9749dfa1e6418481789a523c219ca3c8c0ad1c8516766c48d8d274215142ce44f79e7a0a9c81782b7066e418433292a104820fec310979b0e6e43b427b90f30f9a43d43778745054223b44b68da30d921b1c7e191bf21b913de545879081eb03a400c80f503ee0ccca3440f581ea13dc79e832b054e488c33283fb13be43cc0d68d891b1a47ac830902f056e0904580965523da612c26c90dd042e43b47e197b5287a03449b5809d00ba2354721984f1ffd277e1959061205e0adc1208673236e23cc18f44f797e61de4b8290f281eb3cf427b906101ea11441f6950e81eb13dc83088d30cca277c86a950f152e03d426c806f07f60a9c5458b0c81eb234c27b906113be435454b950f2446199407a806e952f0c6c6168431153903d654b8545035a0fec6c48d8d056e0a9c71c8a8b0826219c87980f52caa2c04c2580ff21da034404e97b493bf13dc83082410cca0fec6c48d8d13be1364b5393a1205e1cec8768b1f0ef2) (q (ReplayFast.packedGroup 6 0x22d44a99545125a390c2958b310a2e43d4a9395e5040240ba027c019009e0a7cb3d8037023243cc6c48d8d1f8603d4120822b21da097c12490b71ffe62aca08805d030a0644b4183ab1f4d08ae33e8fc304564394120803702324dc481782c10d9e1d0c6c4947f21ba00d4292834109b2141c256891f12f25f3c3b290f50af25d6457b98ab106e4bf21a0d47f21ba149401b811926e240bc3a1892f2b321ebc3ea8e430eca552c87a422b8482046401b8d891b1a1474876825f049242dc7ff98ab282201740c8809f2d0613cc092c3b70c0d03d6879803702324dc481782c10cfa049487284c121da0d0407a8ba706623bc207ac12521ca00dc08c9371205e0b0426c86db21ba1d0c145827501ea026485b8fff12d225ac378835511ae1744294849d00020f5c1154341a1da4394879803702324dc4817874331fe24bc1a087f12b320bb42788e42898351fc86e86db09b21302092c03702324dc481782c10d9e1d0c28e90ed024a136427c90dd163e084c87a88dd129e2d82092c51d21da00dc08c9371205e04943ed90f50dde1744acc809f1c8601747058ffe8ba300dc08c9371205e09d41a08fff01b2382c3c8451d8fda1414092429f809e00dc00c9061053e1474120924d21da093c1328fff216e01742e880cb233917465378f3c806712b40198ea88abf62ac04f84f30a06632a28ed06121e619f428e90e50f82157c065956d21da1fec2e88097233618dc5ea45d1a37e43742928a6a8abf43cc830867d0a3a43943e080372d7640bc4d287430abe13642e890ed0ff61b0c2ce8ef104de3ffa2e8d0e521e651fc14490dd0a4a2aaa2afc67d0a3a439449787fb114a0a24555451da0c200dc879811b29e2437436696bb205e269428e84d90a0a17448768e430f7e27f4c6488ed236e3ffc4b688f300ba3cf4a91832114de43d4181950e8a3b046c87985b50b5a15142af8e432d8e1ebc14485010fa6017428e429fa0c2013c6c48d8d1f860a7c120825704b6090c85b90ed1ffe0174aa997cd07560ed4bed8037014206147d34501806e046cab0429f809e13dc87990611f860b1c0278019053e136428090e50f821b6c86e947f0ff62b048798fc320c20b1c14f84d921ca1b6c86e947f0ff643b43e082df0f0e390c86284e71ffe0be48644787a0c20b1c87286db21ba51fc87687c115f615c458b86cf0e821bbcab495228db714942a7450189b20b1c27c850521ba43b410987bf11ba253c38c429fa1e60a7c87284c10ff624ba260d47f21ba14945558737125d0a7e87990611f8600dc33e85b50b5a1514b6387af058e51fc3e990dd21ea084c3a088d512be5afc7ff805d2ff5013e00c804f00820a7c16b84c109f709048ce44c193c6081470490f30cfa130427d811d02421434250939b0c3258b498044fba1e6278c87682d700824dc406c902f015a1d0c72184fb0a023ffca838a9a8a030b5c020826b233913ee5d3826b09e339bc7ff44c18982048408490e51c86013427844c1a37e43744f190ed0d860b5c020937101b240bc05687431c86013426084f121c913062da85ad0f5e1f6c27d854521ea25a437798c2853f013c0208e090032418414f824104ce087c876429f8082130415b89a527e66314280829f13261432280d0f321da1b0c83087bf134a38248df90dd2f6a00bc9b08fff05f21fcc64744f1a37e22a486e802f29ce2802260d0611c1243cc33e84c121da1efc28090e50ff613c4286939b0c32486427380cb0d3f2fec2b88bfe89cf139c57d4501a1e643b436190610f7e140426c85d11c8643147bb8fff205e0be487a95231c360c8a2e8d0f321da1b0c83087bf008202b408580d905a240bc3a1859d1ffe0c1487a87f32a461bbc2d889690a8a630a2cec6f10e2a253c8814501a0c243cc87687bf237e5ed42808e43218a1a7c7bb8fff019640bc17c87f317ed140608594bf0b6913068308e0921e61b7426090e50f8213c42808e431eee57fc81745018ba24394280873b1de1140687287f70e722aac2b887a3155913c68df88a921ba14945fa80cb15d1130683080411c1219f4b4490dd005e0a7c26084d909e2390caa288af236e27f42ce44f18cfa3824260850109e25a2486e86cd0082298487a86db1ffe09c4bc446db8e821ed4af288e112c21d8a260c4c11c861a7e02085b50f5e3ddc2ced6bb205d130636e8041021616d42d68a610f5e151487a874100a63ffc138890a80a75794b8396be809f382487980191f8600b4367804f20c20964163834d11b6237445a894f00a61364aa28e43098243b43df952314ea1672260c2c704b20d3446b88f5098213b687287c10645130601682c704b20d3446d88b509b25514721867d0216298487a87b521f912beaf2820185ee3ffa029ce090032013c7e1802d20c2096487982c7069a236c48f88b500a60a7c83082c704b20d3446b88f5003219f42da87af0645014e83090f321ca22a4500954521ba390cc5d8f3d21da1fec0839258809f3f0c70490f304020b04817804f048e014a027d0f31f860804160902f1c12013c26c82c1205e0b9c87a802d05ca390c0268079115e0d54a8e805385c23ffa027d0f305ce43d43a086cf005a07f433e8d871b161304872812126e216d42d6803f00861ebc3f685451d524374876849f09f6138c377896912d659cc34f895f1236013c02987870722) (ReplayFast.packedGroup 6 0x13945b0896912de0d5449d95e50b06013a029c241269609c47ff95e500a60d542a388f31c860c9c17d950e89db382400c85230a6a437427090f505f23ffc50898b521d9138686e86cd1c12006429198b521da099c257d7b52e825c8c5b040f5a1e6418400c84af21ca1f0407a84db0ff662d405544db819a2b02257d0f30156382483080190a4614d486e86cd01ea62d487687bf04ce5ed452a974085474184a87849317e50a4e3a186cd11ba227c3b3420184e24e1a055ce09003202ac8308fc304b200b429185390a7e439486e86d509be153c2568f8f124222dcaa280791c86014410040aba0c243cc7e182c71c1200b412c852911ae23d427680190a4641848798fc30d9e0b1c704802d04b214a446e889f2fa243d446b88f511b6247c46a88b9236e0d546c38d8b0ada14d486e84ad09c2136c07a82931c8601344fe902f05f23ffc17e9517044a0c7c86a86f5073e10c42f480e101ce24d4055854c85273f0c83082c71c1209645d3802d0a5223548db835505fe0c148178fff05261d0c02883f3054208945f983071a8503d606b80188167551c580404f952e3ffa00cc019009e03d405982a3166a3f0a151c0b305b603d401b811901b212bc87680ad26e240bc15184f10f9e58da278c6c921ca390c87a87b70a8e1d148a0898112da13c4120825f2fa6530c85b44f18dde291438a8fff09b209d47d244af8fc25562151c0b301ea00dc25740b3a89203d427b80b2844341848178f8f2a2502ce07a82a321ca00dc11093f301b23e3c05680b331fe2aec2b8857f157a4d3c560422181ea0a8c8728fc320c200dc33e82b705aa030481784f121da1f0c12d86c90a3a1d2431b84d90a2e437425084c70dc2178c34f8fff04421dca34fc25b0ce5088615b820700ba1c148af8027209250848d488031d52071c836930f006207ec23382208ce71b243788a7512d225ac1aa88d70452000489045178a2e418231bc25b0f86624428b90dc8ba31e7c57a451da1da1b24830825b21ca43d43fc892f09b2548c4b4896b236e235ca938003224113c616a902f056e00dc6c48d8d28fe437427890f50f9224bc27a85070a3a24bc26c947f21ba153c2bf851689e300dc6c48d8d0f7613c427a85070a2e14761208257048642dc7ff97cd3156181a28bca8b287913c601b83b90482090c04f805d1ffd0ee6a1e88d506aa46dc87d91d51ffe390c13e959885473f0c83080370cfa046c15193f3205e13c487a87cd0ef10a8e33e811b077243b412d856d0eba0adc16a902f09e243d43e694730b6a390c26c84f901524374a1e8a090a9e235432d924b236e254c151892d0e8e14aa278c3b921da1b2412d84f109b213e4a9190dd12d6235ca1e44f1877243b43dc825b0b5a62442a290dd22825b24a1e43b98fbe63f207ac0f505b60ee402089e113c61b8c120826b21da5c5487a84af21ca1edcb9d90f51ffe0104b5d80d9205e02b43a284c1ac5e390a257c2db02421f9caac80d8877303d416d8e091f8600b41dc90e5095e43b459184e50d9213040848e43009a01e445888b71236253c27890dd0dc25c5487a86ef14c913c627291350e31130625790ed16460ee48728e0901ea0b6c6c48d8d0982143402186e10bc64d743a5877a8983139450d892e895f285c07a43b981ea1f9cb1b40f5a89203d214fc02f0d8e08aeaa294752a4503d68308e091b1236347e1802d04b203d406380bd019608ac872829f21da1f0c27286c926c23ffc10383b90a1a128426386e10a92178c30184cd099e464c8af9421235247ac09a88030d7d0ee614f90ed01ea38247e1802d018e032c11590e509ca418412c86c90f864d847ff88d321ba0ee426086f71c850a7e07a80c7019608ac7e190611c121b5c278829f0dae4394257877727161d3487a93c30f761a7a278c6d701ea031c065822b1f863824c5d90dd053e130687288a920c20964ab3804d0ce508ae70490611f860964016810b1c8608ac87686c907721b849ea84d90b4e55149c58b1b116d0ee67e186c91c1201348308259005a4374bda95452ace22bc45b8f8f06aa253c5a695231ffe0be487a422b9f86418436b87df2d121ddc9c590dd0e9e43d436a902f1f1e5554a7c40f59c1241847e18259005a36246c680f521ca08ac87687c309ca1b249b08fff040e0ee428684a10086131c37085490cd2133426584cf22be47ac35f877b0182464c8d4880128c10ee68768e0921ca13944978ae90ff215c43d18aea845741847e186d704560ee436b84af29be439425786d71b12363487a87bb09ce4f0c31f865323d912be26c8259005a1ebc3e4873921ea2e9c16a902f29de0c8c002950c84571b5c83090e51f8624bcc5d88a90f92437487a822b07730adc14fd1911f1d08ae36a825929ee559c55c88d5000a0b548db8b0c81eb38248308fc30cfa03d4876822b09b20a7c81982b71f1e5ebc9f997b101621d3cb31800f007e06b47548fa7070a0e4485b90f723a61b7c40183ab075e1ddc91483419cf6585214fc6c904b200b446d88dd116a253caa295231c862cc487a422b9f861b24704906104b200b42da87cd21ea234c86e97b52a4625a44b5896f06aa235c45a82132a8a3e3c2578e4281eb3f0c83086d70fbe03d415b83b881eb5a2486e86d50cfa1f7c2da84d90ada0964016875d29ee28242a788d511b6196c9258355236e)))) (q (q (ReplayFast.packedGroup 6 0xcc7e180f5205e475472182eb1ffe092487d40f58032148c50a897711b23f0c8198e0912da25cc1aa87b1006608240278fff049229d4294951d042613640188e4321ba04640588ea900b2128490e936e80a7014c4f1803280a743cc87a80330032014c704828f1f861b3c3a085231b12363408c80f5205e07347ff86f30442390c8ea8e0b11e23ec444f89f52f9e4394114c5050a02630405142218d9e0164acc850109b213fc87290dd2f9e00d448e84ac839b0bac0558e4321ca47548c697ce81eb0a3c7e186cf0e82148c1678ba705ca0b847218fff1f621bcc02b90e50f665f3c2a398c312e5015e08c828f0a0a631c1fa80a280a73f0c36790f50066006402b902f00a6148c1758e4323aa23c444f89fe80af1b3c02780539ffe091c0e6404f85c200ce02990e501ea43b402b8033009e006483087c30a4614fc4f090dd048209bc36384dd1ffe0006378871512d225ac1aa891b0452000425640f589d6015e02b805321ca00cc83080191f8603d487687c304423e3c17c82ff0a7e3ffc72190dd09ba5422110cfc320c203d4876825b00a6439401980190a46088207acfc30066015c07a8293856e27da07ac019009e00cc02b80f5205e41841498fff0486148c29f90dd0426153c46a88d709b2613c47a91431c860a44183950f063d0a4e3e486f90dae1d24103827d22860c1427040f580ae00cc027801904121f2437c86d70e9236246c685330a8237dc16a840b05fe3fa415191550522450a02bc05321ca00cc02780191f12015c15b92b3056e43d483085231b1236347e18f8f0a7e437401a86d501ea43b412d84dd095a5c8ca9140f58a8214cc6fb840b0e9e082405880370a7e1b5c07a831100b2041470b91b12536219437e926f0f2a1c84be540f58dae082402e955305ee03d202bc05321ca418487a87bb0066013c00c805709d643b4149902f0e8a14fc4f090dd048209bc26e86c70b3a3ffa149c05700662d04027405780a6439401990610032148c7e1805721da096c110c53f144a437202bcfc300a6439483090f50f76015c72182212fae3ffa110c05321ca41847e180571c8600cc36b90f50f76013caa9829304420c3c12b83b1216d0a4e027805d040e014c7c4803301eb00dc6fb8e171395015e83090f50066013c00c852300ae3ffc121853f01ea4374817854f09b20ee207ac2d5174e0bec14882a280af014c7c48033009e00646c48d8d04fa554c37f82070dae00dc056959902be13d42838dc50c0e1da4412871e80a7014c019c03321ca43cc27890ed0d8641843df8057009e006429180f505263ffc12786f106ae0adc4d282ff1c860bf45a688e706aa253c4798715064e1374a8790dd050a466a1abc35709b50a4e8799061060a390c17c902f134a0e6207ac4f100661fec872906121e643b43df8057009e43d47c4874101ea0adc4d280b124fa3ffc127962f1c86041402c829305f60a14537849702e90a4e85b803b040a418402c8c0905f6009c86a950f073630b4ba483592ba103d6879803309e21fec83090ed0f7e03d2019c4f100ae013c00c90f321da1b0c83087bf0a4614dc29a80330526269417c82ff1ffe390c1dbc24f31450e7e3738e7a8527046c29b86c320c21efc29182931ffe093c378839f205e0b441db8285174d0ede16882fd05450a4e01d82051b12363402e826f19760c14382809f0136056c2cd858709e6140c4e6830300e2181c8b890d51c320edc70b8b832b3a0a8a019d0dd21e643b436190610f7e00ec87a87f300663ffc14982b7134a145c142919c8a2f41847ff90ed049e00ec10285173146390a28bd0b70162046c8308d891b1a016417d8c0921aa543c51d839b22be009c616974903460d64b304293849e1bbc36187bf05262852019c11b007643cc830805d04de027c04d84d9316e1b0c6948a1504ca25dc85b91a5030a00ca278c05709d74934027411180b2044226dce4305fe40bc1cfc7432852440a149d1e312ed015e879906100ae43943e080191f860b1c367852305263ffc121839f21ea0d5c72182ff205e1d0c3b2897312ee46dc46c954f000614a21abc7c112ca0c8c1ab94e8873f090c16386cf2f9e25cc4bb835511b254540008528852743cc830805721ca1f047e182c70d9e00642918293060a0be4721902f07331d0c8c789fc852743cc830805721ca1f047e182c70fee03d600c80d709b5015e87990611f860b1c367804f0032148c29a90dd006a015c87687bf04b614a446e889f129e296a02bcfc3006a43cc83082c70d9e1c340558fff048614a42a7939711aa23743068355113e5f4487a8057052640ba02bc56d00da361c6c582ff1c860154a8b8057044a1bd42758923128e0e7c17e90d48157017413e8500809f418400c8e090156013c07a82b700a64394291853f13c2437412084df073243b43e184edb1065d021ccc02f04824d2c13890b71ffe014403c88af11620d5448d84ad0d321b44a9590f7072a0e648ee909881eb013c07a80aa89c345541818fe881eb382402990e50032148c29f82dd13c2437426f80f50a1a033455c40f5805e09041388fff00a201e445788b106aa246c25686990451014e29c8018809f43cc0558e0920c203d415b89a509da439402782f91ffe62d487681ff2a0a5a52027ce0909da43943e080190a4643d43a084e12336090402990ed0d86) (q (ReplayFast.packedGroup 6 0x9de35c84a524aa09da4a6c119006e456a4a3d01921620b047d4493b927663ac7f9493b9276091c7338fa8927736fc1228df49247120c9204883837e49023cac795110642bc1228fba92433efc160902a923f247c86c84e51bfd247e26e84df1c05205e40b90e6923b0614a7e49199b7e38141608dda919722ac7d0836f1cd122ae1b683851d1122a641086470c9a026c051862522ed220e44187948ecb1d9487048a5a0423ed416090d09107094c1248fa890b718a41fc47db8fb633a240bcfbb0582409a3edc7db049209546df480d9c620b0471b47ff8d920984abf90328fb73eec70182471ff51f162dc97748f2b3fec7b8825f1fe51e4657885ac8f0f091cb174765a04a0b047dc476185823f9a3a3c4e32a111bde36e86f68a3b1994b85804101ae147443f93f12696514c4fd4721837645942af471f8de21c4a380c18d02f6181a37bc7ab00e2082417e93fa8deb203c8fa439f840a0e7a36dc6ad0e02617a368c18303f51a663e3884e8093189434c80490c4a5ecc01d86988d9f31245c446cd837e070c2a997971002015a34fc67b30e11a66b1492c68c6f4ce48b9462baa8235da2f4cec31c563cd4a848ed88b074ce40ef455f83865b6402b454f951a15360df894c8a975cb414e451d8082035c0dd81a28a2f00ec6a844ff82be0f2a27dc04101ae4672278c82107f101860818061115513ae2fb864d11051386984809a89b71c2c9f744c1909e4e8c40e885f0f8912be04f80a30c5260da030c061020512862f7884c877307540fd43999b0a35e42e18cce86af46dc87d434fa3d257920e5c6ff1096072a1a6c2c721cd0c7e02e80370236157a16ccec3058e3cda166c6ef0de63fea151c18b1e6d0a7ea49821284ef128c9ee422989b2130a07ac4e3053d02ce26c84df3176436a053c0bb00af070c0dd865680a708248b69660809f42541bc8ea48067047c79b40198066013c0298057166a0b64704958b21da006412a8b8c803300cc029805700322cd470485230a7e278c4f090dd21da09ac2a586c72e82607c7ff4057809e00cc02987cf1b1236347e1805704825d640538e0905da3ffc12490ed0dae61348a18507106e181c01b81193155029e7e182471719015e029804f00660064053902f05da3ffc7e182db05e6390c4fb90ed0de202ccbd1918880a7013c019801921e6014c87680571f86010416b84fb00ae3f0c173902f0e86148c07a8e0905da3ffc37882d70502466c86e964321ee0bb47ff82e7205e62f41788e430152462447091cf12360a9446583fb1be6398c75440f580ae3f0c16b852305da3ffc11480f521c908a629185351422437207ad69512d6246cba08a9a80af0bb47ff824905da3ffc37882e7205e0b043a18e0b14fd014e02780330032014c02b8ffe814f00cc173804e80af1be43ea90f30a46278c7e182e7205e1d0c16080f504825d641238e0905e6390c02a80a912ea23b4053805721b9029e01a80a6827727d411440f593c63f0c173902f05821be43ea82f31c86613c46a834d0426382486e828f00af13fcab84053809e0bb4019404f8066006487a8053009e2cd4704805721da03d47ff82550dde382429185390a7e439486e97b50f6e1b1c315974081eb00cc029804f04d6278202bc03300a6013c16c958a809f014c87a80191f86015c876804f1ffe14e429f80b321ca437448f87b709ba25bc53a40b38d92148c29c853f21ca437401a8abe809f43d402b90ed1f861b2402980330032148c027902f0a7214fc87290dd006a1374256891912be02ca02bcfc300ae014c87a80330032148c3f086d704ee3ffc07a85390a7e439486e82a31c126134147933102763ec4c5e8e430a8e0732151c6d5006a091c02884df2f4a545213bc6d70fc243d42918d891b1a0bac13b86ff3142390c26c82e1205e02a429c853f21ca43742a380350daa12b448c88b904423824c2695532822056c6e24221809a038a0e6c0cd155904ee08c834f317a11f418940f58066014c3f080570e9e49ba053d1a503fa127c25880090b8204ac09d8a5d1d51015e02982db0065014e87a8033003243cc02982b7014e015c81782c12c35015e15b94cb21e63f0c36782e505c2390c7ff805500ae43b43d898ac80af3f0c15b82e11ffe1bcc1728e430d9e1d0429180f51f62015c87287b30a8e1e2c4bf89610ec103d602a86cf0e82148ca8a88e101ea437411085350f66439207ac91b0de607f40e640a780a60adc87a90f3006600642918e0901ea01044f190ed0d861ec415184fb014d0a8e4f190ed233614d413590e51ffe043e272965c81eb382402990f521e61d0401980190a463f0c36782c1205e03d47ff8247021e43b43d880a7044314d417284c121c9043e87a86f3048e43cc02982c1205e1d0400c810f1c865474470822121ba14d487287b32c5d088648d90f30d9e07f43a08523039b127c258894b0b8220343fe925121ed043e172803281eb43cc0298fc30582013c81740a79c1212bc86e4053a1ea43cc3a080330032148c02990ed0dde1ec450a897312ee46dc4af91a501ea073470482810076088481791d52a4e1e2c72180a70a8a043a110c281180a0b3437386e921ee437446597011d51073607a90f50032148c50a8977234a25cc1aa974121ba07340ff8ffe839b00cc13582d7233503d687a80190a4628544b991b706aa) (ReplayFast.packedGroup 6 0x354237dc81f0c4a4a0a2efccaf22ae2e722e4c115136d11fe7ed90cb04ba3882226cd850df510de32e865b19310e8609e92e686870e2c75e41db8cbe4d9208ac1150686076c0f2889713c9076e06581151c6e0fa41fa9215153e2b645478b0b1596184c2e495731625045608a80cb07e62ad208ac3a103d6485458583a103d60fa456583d11c6e0fa41fa92150742079406b81eb15b204545618b13089e274a08acb33168a1274a3d865d022a2d5440c92e30872523c4cf85df250d0456227889103b620144f7849705fe045481d43a187d238dc22681f3091a11fc2448acb15b22a7c1e89391086e233c4e3890104460d4c1d04d6f970a31340ce8c52889b032c1fa921507d238dc733844d1add399e90a83f507d238dc4e98d6f951e035c7338c251852304c6178d6f16e9399e7338b9d189a0ca46574e679cce2c4a4e9c89113a53846931945f06c12dae79987c31e6929865308b6a97172e2c7088da504ce3b2a156ce69055a3fbcb934e61899a13442d74e3788820a9c20994b5065a384c73083f303ee06b406581c701ae38e409780d10c9a4dfcbc083e7075a0ebc1d58e372ba60c2403291789cdf5d940818061002e622a734c2ad1b96090c6ec42ad9bde3fbc7ce41b7836e00741564e6181962c2c22082a71c72104ca5a88651cc211240f29123228939861f48e609c6f0a9c18480ad296a55340138e3720061a9c8f682de9cc3032c84d8e6116262b2c733c19d153d398622082a7296a38e44328413224645140f7835121360f4458e8b3313622d5271bc2a72c320c243d18102935357bc4d44e1b8a6a1baa708cb8b04b609646d84e0b9f6a0de48484e0186ca279a6fac613029e3a64a4d427780e203dc13b4dc591c6468c0cc8d6b802e35aa6d1c4412c0509de353827692835b9c85b4809b04e20249d8493f927e55dc4a04d41868a35026c5d73d15b5361e42389709b0b20cc97b4b7988962de26bcc7b120e5354640f93109a8744fc1b342ad855a47326a0c7352d8934e641e8fa69a6b5bec9df410f8f6e043a1a7c24d069d0c7e13c831e8ce7092433941cb84f6072a694c03d31491a66392869897cb0adc5f24c83819a320a640c5f7190131f63778c7c99d359a460549c38946270a3c4c3f724f515be3c4856e91570dfc45540f584ce03d25b0c6c316c1253613a894c835f206c0d7451784de145a594c1051651284e1f795788deb206c37a45ff8bfe284a469c53f11a5333e33b92cc999b17dc9a3499b8e3a266a259c675096522b630a88ac9947117c69c4c9b905e45824e5cf6d13950d261f98348992716fc9e94c8b84aa4d82641d5931d2132062f58fec98fb1ec46a04c7b903e4b5a63cc0c32ab111ce212847290130fdc89c46b98d722022639c2551f3d1e6620f879898cf4e7c4294c5f820201c49d64c5990ce4f8262bcf21281a0e6c76c4477886a11da627c57518bd233621a88cc988748ec9714c3983c603cc0638c38967718a4c7b9799109e206c3948b3a987302f431b4c37867a16843fb87f90e3a4ff223bc477119b243c4669187247218bc3169596984704045824c1f95e601cc55a4c1d8c3621325d7cbaf180a01c260cc461263d305660f8575184526ae23089aa9823467c7b24c0988c61eac0809384980b1eacb454bff91862c1a5fdc28b10a911c62168470924b4adca7d460d8c1a2492461c61511852fde40a922097eb21742ee48c38cbe04f425488c325f52fce73098991ed12fa6410815b07de0f2a5e6c8212c2521b6410815b07de0354228886d07992f2e46092d2976f0f7cc3b4baf88be1e9247fcb6d11fd13feae3951b09fd2e8e30b917f174602723d4c7a9295d2e9e2198aca9747016c02f9178865f31dc61d8b8f0652306a076c4ef231502fe19780ed017d2e7e0fa934497230f5460d4b8398ee2e0c59f4b8d85ea0bdcbc54b8b9b523c2c1308ebc96b72d6ca9d8bb297132bb48e24b8398762b0c60d48ff91fe557460e4b6f96de31da5c0cb8f087a306a5b7d77b171d23fe47f8b6e96f3520c9554b6f96f22dba5b4c1f108292d061ef92dc883b116420e4ae795ce2a7a492c65f12492cc66d48f0709c63c2a591c66503ce4cd43484b1f809a4ba258dc57f15b92c5e6668f8e961b003c01f939294df247c5374abd8182457c0df94a4876b1a8455e4125876a0492580c05d25be18a411f86a131ee4b1c2a98aba95f7285493f923c95834e740fd44e789ce2c2255fca2518c12af6355877a957701743149832944b28942bd857118ad2ae60669750953717bc30094d8952f0b54522456f9906322c64d856f19452a2e8118e750b8640b253fc13106c129be86f8e0109c6435a3c4cc790f1129ae01d890a94cb028c981862500be14220d7c61b101e21320aec15d035d12960d3925a8947128c25295f692cf01544b34a61801e0d8252dc559017529562058310948b02c49544a3b8e6e1cd404f48818ac6220426893ee944b31642b78c6689b74a9426d4a1b8022008c0a544a189421c2a50ac6df2df1138601c84e09413030c90e93a893ff2a1c005982293ef0bd465f49f584e2141401d915a92f725ecaf249cd82d63a92276c4e309d926fe17790d09303047479b497f80b645aa4bcc03b2c5125de08b8f3692e720dc42598ab25ee12ba4b7c81d137e4e8a4b6c5b32c4616d24b0c2ed05d232fa1f2c6dd07c9))) (q (ReplayFast.packedGroup 6 0xfec20f846521223ed48f3837b107a434a011c41f0d2d007e195806e8023004494a8a188023008c0f380110946394c4a0898f0efa199458485b9034e19d435b801f107a110c22b964d03460cac728401f80221df42018395040a007c10589e72b4e0fe429a832b01b1263e01181e7034e1994c0595d2928304240908b228f3348bc8e88d1a8c2f0484c0b443994da100c104820b0852104c21c8a41145e1e642168a1d2f0227b221cc209041629b421484130806185c51084390876283c94a89dc8c2f08241058429082610d4219842f13b64a545054445888a29b223ecfa7107a3a3a222c4450412081433282df08fa06fc9bd86bb0d6e1aa44099797107a14fc46991630b461dca23ec6650d761aa423e86230c2e1dde4098940888b08241028a6d05be1ddc805806f0d6e1aa433280d70ee611148ba494194364dea222c2050416111223ec6b70d521a4423e86928eef29b4102820905be082c4f388cb037e06f43bb48cb840a082c3c4c78911951dde33286b70046004435481c71ca647443be847d8a7229ea16fc2df1efa01ba222c1bf1d0d110e104820b0826263c515443f8e6e0a52201c07f00de0824105843f0826111435b82050d52110c4d78777080637cc7d082c12396405a221c07f00de082410284431f1d11162118a2a88870824102807f00de3df435486b7112e1dd221fc07f00de1adc10482050d5210fc7be8775112e01fc03789410846384c515443f937a01fc03786bb040a1aa4105848508fa25044f38423102629b451594b90886111421f89d113d229e40ce8a18937b1aec10286a9041626f4241847d13ce204c2428a8c937b01fc03786b7041208143548f7d0eea4e543bd494180fe01bc104820504163f0c84c902f1f1e0db415c847d128126be104820b08260ce44d744038eee01fc03784230412082c20982050806479c24590d48eef01fc03784230412081410590151f020db480c848b1be51af6060806e8d6b0564416883d306e066a353ce3900dd128e33281e7290109de4889281121e48e48c392ed26be4b4a0f5c1ed002661920b3c641291901c600982092845009600992ac8043054c218860b1811006e065806e802726f40668e9f0d6a1a9c3b989bd0196004c4de80cd13e23a7c35e8277259222747b2811f020e128a009c9bd0672006c012807f0042004c038957b137a3a7c06686b50d4e1ddc734806e80e326f40f581f300e219dcad4844107ea0fa424b8849106a059a4f8c9f113793a7e99f89bc9d331994c034e91af7a07ea744c2cb1f3906860d097309cd3470c7be49a591fe3d2227ec4fd134a404c16190808d0b0dac78a8f1686d70dac79083771e550dae1b583711e7510de21b86848cc714e43314e67a33e3cdc77793e91e05241685e8eab0702434a202c42b06a611d44878913120a499c202868298cf0fb46334e659bf219a42dc8679035a218c91781ed235d38be2d397549c3f0544a0c4e158082471c25d95fa9be3233421a84749b5704bc68d4c678cde57b46334d8b88a21abc9144d878c16196c341895525022b3a6bcd48318be5e2a6b7cd87055935460a98d3b87a64aea69ac85d083e5daa1f3c15b07ce4a32657c4592ee60b9cb2b4cab89220ccc7284c098cda4b62202c62f0c5a10120eed4ab03ba1a3460444b98972464c8c54c03856238525f3c90f122624c49339400936f0c544db89c689fb269415d82c9208513be27784fd0c0d1c7e129871e973b5f945ce8fe105863e2a5cec2bf0596410a5aacdd51a352c260a38822957f401c1238e1e847b08f4b424a33946641bc83b87b320f128ce51987bd0f6e41f2519cd7920e1271e88687bb0f8244624dbc7b90f86444a4cfcd8b157d26761618e2e8343068415d8ef885b3122c24682d91327264c16282cb1e19264e75e82c91d9926167249495241124be78082671b550b6616c8d349213264c934407f819601fa480c80f0cdd22ae07b95a28b3324bc577859916111e2674388ab07020dac73245c99be20dcc6de449da86234ec6a841278c3a23aca5e9629317d04563168bc280ff0454093807f03ee58321a4c62313de4872093c07f08922a7c0938b0a834b19a406881bf0ba505be068968e824f26e44de8127029e184c2e48b13093a2b6492481a5274e10ec42e865d0cb623044a891fd15fa2c1c34389090c3615b40b7941b15e601cc2c08ab506922c3a24ec07f104226f408a843f0939049e03f8115024e2a3a24ed85328de0d6406880c12c7d049e0f7960c816f02dc51a407fa42a2b2c73481270b9232bc5ce843d103201fc5a783d7093a11046268c032add12761948d6f2d8626c2196d71102d901fe09385c9195e2e7421e8153103204540f7832d01ae261464e8c4d034a0d4c971807f133a267c38d8901074a0f541c18be71cce1e246538a331919049e7348a9f024e1724bb34127824e0cb42e481c9022a26dc0f78e510922399c214849d06524d6c9198c4a893b314c9608caa824f172408a80d7130a271c0f78897093a2d540938b448f131cecc36878901324e6ca434e69822a0cb4c074e6781ae59e24dbc9b7166538de3de905a9c43279c931898c9b471c94b364d51a11e3a7a157d43b10a906de0db916d1c2e009c20b835f055d27be043947893cb1bd4408959e93a7168c05149c7822a368a4dbcb5516720ca458e48058c4a) (q (ReplayFast.packedGroup 6 0x2ddc64f8c8f18a2230c0d680cb0c2e32a4b00806f275e264a53dc0c1195902fe05f806e818303049114a1b88ae33ea067c0cf00dd248e90a8cac91a3108c00c477998be18da345d6b100dd18d621295ea8a7710b4468921689d31144b1e43e787ce31d2060c3e700223ecc63a81f10cea18a42748c2d07de20845b492010a763394c1b8a7914120304058806f0ef25cc229dca7b0072056c0f8841f084a314403780c114f25f9c6b844e9afde13a4212806f01962c3a274c3d302a61a2c65843e787ce0fd40f793b70c5201fc5c48e4887cf07bc1fa889100fe18a40a2814700220f9c2428441088e13a429d919d15da59c44f785f70bfa29e40e2912889d301fc710863509d2475c73644e980fe01bc4918d19037a07144f8919709d10f9e0f783e707ea32aa1f3c01103de0fd403f806f0922594c8b48a1b07ce08dc8468a090ef2490250dc1ad03de286c0a2813f2ca601fc1fa916909220044314937f26e20ac45048e6902b25f9c02f873d082e279c41691988e7b474c1b286a50d5a206c39e89409f672e8498f844b17423eccbf6889c9fcf00dc5174a0981a628227efc145027e317a7d9cba11f63641425180f901fa004453c4a8b9e3e214a34bc4210d2d0ae603d8a8b05760ae46854a8b9a8e0afc6804a1fab8a2a2c15e8a1f21b53e964c98f031d7a37dc15f8ee89f4300fc0de91b126b9276e65d89da86af0d541ab4f9f838a599a7cdd0e11f720b1c82c499393263cdc76182c71e053e5e17c827b0fe53e2e1078fae98cf20840af83cc8027004c6334d8b8026362a1a4c0130691300e0098c0282df004c0b741b7802606da4f2c01313c903ee00980fa96f3004c5bc4c37802630da59dc013167530e60098c3889ff004c27f4b3780262cda05fc013017d2af60098abc89b7004c26d4afb80262bea440c013110128260098a088a3b004c28e4f898026511a7c3c013298d014e00980528d3f004c34f4637802618da2c1c0130b053dde009949c9edb004c9c14f6980265632062c013018912ce00984b2999b004c66646678026199a667c013199d3d2600993fc9e3f004c93f4f158026428277cc01321451e4e00987928f4b004c3d24eef80265fca651c0131945326e0098c9a9d6b004c8244eab80263fd274fc01327f53a6e00993e69d1b004cb1c4e6980266162729c01324ad38e600993389c33004c8314e17802661aa709c01330d137ee00990e89be7004cbfa4d73802660924c5c0131315142e009850a9aaf004c9704d4d80264bfa69ec01327b534e6009929a99f7004ca764ccb80264e3a604c0132ba92fde00994208e4f004c393415f8026057a3a8c0130ea12fd6009939e96ab004c9f84b2f8026385a591c0132601144e00985129643004c9fb4b0980264cea075c01301d52be600993a895ef004c98c4ac380264c6a53dc013252d29e6009921c94db004c8a34a4180264a9251ec01324ed28be009915e9457004c8b64a218026386250ec01322dd1afe00986be804f004c0134917922e4824a208e4894370fd450cc01300224ab2507cdb91ed609447bf4a0b8596282c6fd82451bad282e12e82471fed27e64fc8fd9057e40f24fcc2cb05863e1a4adc95b04be4db24adcf7104a63ea223fc47f12b6097c1308dfc92b7256c7d9434d93f23eec1a6905a93f327e416282cb20ed27e67ec82c91f2d27c603f931293db04a4aa89553076a1fd24f4cd452fb127767e08fdf05923e6a4edd55f0fe50a9e153806e93a32c841ea83dd07c22cba491c2df00fe248c03749bd884a2f1a4d7c6df29b5263eb9b8ae0928318a442949078186034c46548e99a9a355c66548cb80264ce4896485980fe01bc3cccf3d1da60afc77e47778d66562440944e789ce1ddc845837d21991dde273838906de429a3b9d5a70295139e75a8e8d06e23a6a076c61b2b1203b42e940d999c603649ae801d30fd11c632b8a4b0bee34f42a9446189ce241c230857915f111864838af6888b4c3c62f443fa33e3d4a008c011065510e61fb843e883b184c1ef9242880720841e7435383c2055c33d85b90c3a56cc6fc9207032a23a441884ee80231aec10286a9041610742018a2b002227a45bb89d1028e204c5aa4011883a28ac20181370022107c1a98a191ae6208413b816313a25bf453c83df08522fd21a9c41f040a081c10583d306a642647f88fa1210a22344238a7921262b0c12489d107ee27e2201c205041611f4201441d883a33ec42c96f7088a01bc212976b0871111606589b88873114450c441d887229e206bc0d700dd00462308011145606b423889e90ee6107453c88cd086a11d41ef83d308891076104820b08391dce35b82050d52109403780d70ee652cc4dc447188ae298c4dc4461802211840d3847113a207a44dc4471883e184c1ef8405143209dc0b1845d14f25bf442e842f17ed11864f48b77085a27446a88d72888b35cc4e84011802229b213bc829040e082c2308163079d0046008888f04ed10e64318cfa84ef08141058fa700225fbc13b81bf1519100e102820b087100462018011147910e64658e868657100c51e42778d761aa43bb4011888a29b400889e914f210e4222831504ee0caa221c3df083e11c213bc3df040a082c23c8277026e3a3c69c8e868657111453684390022100c102820b13a2488c0f895e3065628ac0d687988657) (ReplayFast.packedGroup 6 0x3532105c20b10061afa28ec2050a391c860e18720918f081c7c4413b823604ea2cec24f0b3922b6008899a9103034455e4873852225ca344c8811f0d19c613c8aba8c6717f466645778aee22b2318c82d19351326217885d07be04f420f85dc82731a2444a866525424a7406e8873153e2bcc0a786151d3204e45828acb099219c43198631178519c6338881912924faa439d29d24462a3a344c895253a488c54788950d1221ca460c425066121ce94e80dd153d1a2674c91cb112a488c33292a1253a028c55a814f086a225433292a1253a0f8c344847923a22442344c895253a1994950843523ae5d3c1f1814f0cea2bcc30a8073247e36d46608dfd1182231c439935b1252151c70e92db0d12093c6ec987d1595475e1f1814f119e4746940923f15e5472e44a929d16093df635482050d6e1dec7be51c7854e0c328e2ce190c6d470e09b84a29a8f01ec6a382bb0586354a6a3cd47057a36028dcc6ad0d420cdc9a64dc39b86379a893c06b004d41c60df898ca03f06b48e64faf88a2614c274912708253dfe2128a83ae062a0a4a3c9471f5e3dfc165901e9f5f0afc1618fae9f2b10443ab4d1794a63404685cd170592342a529ca53058a0b2c6a94a539b020b1c6a342c194a601ec6c082c11a153dbe2868509260618044bf4ded9ae2015a6ded0c91ad64ed26dbcf091e1a149478349879f2a41c24adc98712b636dc505825504d23dba6dbca0b130e36f41298db69b7737b48e191b91b75470e16382c91b7d37b66f68dc9058a38127cac2cb1f2946e61658de49f9f0b147e74dc3858a370a7e6c2c51f9946be36b877a816b02d4104807102be4b52889c6e3222546a65398ad5222546963a280a90549018e0568063004d468601790fa9b2701448f795e4965f2cbc20d4d91985a0f5c5a94d69850a62ca202c41f0809359e41089409abf155c3a94a3f80aa28fa688cd911b26181a1b6cd111abe0db46b44d0f9aba359c1b68d0ea33b23fca66519b8cf245949d1511d82c629fa56ec80710d1216e427885b1099028626c80a095b72c1c56d84a915b9230e33d88c2a10722343c94eb39fb63acc1c8911c9d0b3e74742839121053eb631492069f1b3eb48c082611f19465e0a28a79306e39a28c8c4d50c0e0564033829707f1156e33b855aa31f200cbcb4d9b87560ea41854d1387223962669cd1319a60e446cd51638316048c0fd4a57a2c60c3a01cc0392b1e295a8c6c83d1086516a8c4c3b107f1441608981faa13f20a41e7437ba20a3f2c1bd909ea303099c7d6517d91fe3ab68828fcb07223ab28bcd3631da545be7648f1b06f63d5a88bc4f30d3d3ac631285ac98c71e8c9e54b1b9fae445c1c88eb095c32b8458d898e95c32b842bf8ae2963745bc8bb96a11636318a8bbcadf15c545be6568c612d422b7a8b6ca412ee545ae13c955096e760740fd4adf95c215e456f4b71985a2dcc2c08b7092733b3c7638e251b4a24e4764516985ca0b8cbc5444d99c618a48d18367089a5e628b1c3b1061945863f287e125bd457e01d8aed14e511364a086a50899328665080cd1625455e8f586e10ef5455621a8c529c271e8470951538e9e1dea8a3d23d006e12ba8a0c61324c93a363d08e8ca27b04d40135139829216e45fb863700ca1a7a89ac755056944a63718774a24f0d640134a338af22f9a4e3c2b50366160a4dbca33136e1efc4e349c381e6270a88cc7370fe9444e36e87f4a21b1c2c35f50fdb172150a87dc6c709ba1bbcb9250f78d8e138c6454c39802230e2874d6ed0ef5435e21280de9437286c25150d383ce128c0b1917302860524056917900ca009a7d0d26311c6509a15bc2b71f41433615b932693db0adc4f64e65856e5c4a70ac2b71c29036615b80d88bb30adc732416f856e1762037c16f00dd06960d2806e92130adc48441b7836e01ba4f2c9e500dd432ea37806e9a83350403750bd856e45a203fc07f00dd0ed615b83b4a14f0adc9bc4b89856e2e22851c2b72dd12af655e806e9aab0adc6aa4a45856e2912850c2b72ad5426e15b91d680a70adc0295099856e4eba848d3d900dd2fe65fc806e9ed33da403740c5818a01ba847c2b72b5d422ea1c806ea10b529c037507da94201ba83cc2b7269541de15b927892b30adc4ac5073856e49f2831c2b7253d412615b923681730adc05c5043856e49ba0bac2b702e90e8e15b83a29cff0adc73f4eb59d6a01ba3c7c2b70f1d40f615b970083470adc0d1503b856e62f2817c2b7235d086e15b821aa05b0adc8e24e5f856e397a815c2b72cc1262e4c5806ea04b0adcbd744bb856e12ea811c2b728a5408615b93489a6f0adc69b5013856e4fca805c2b72c65401e15b95d0a0070adcab64ffb856e55927fbc2b723713fd6a1b806e9fe30adca644fef856e51527f6c2b7281d3fa615b919a9ae30adc8cb4227856e089a655d15300dd29ee15b912685bb0b740374215842a01ba539c2b723850b46168806e85af0b5c03742db85b601ba16ac2d500dd0346068806e859f0b3c03742ab855601ba154c2a900dd080e15b8202843b0adc10e476b8ed601ba1a2c34500dd0cc6198806e8ee31dc4037477b856e1dea15ac2b70569085e10b806e8edf1dbc0374775856e1dd2461c1632d79032e4918cad14f631d45a98621161e605c0658a7316122e82065c62122f607d49a286650cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe643468bee8733193c2fc81fb03be351c600839911d22d2466a8cc50f7e34225a4c381071e0dd45a48d6107520fe26a3c5b9160d34263a189fd11e2227c3b14d07ae8a351a58bc2050b7e17ac06b8041043240b436e964b122d285e141885493db342468386569157263409789e690b314342638549099e2c8a1f4c3e900fe0cec4ef448186ce3a3a1f4d44900fe0fa40df8b1707d2216445581c5037a06fca24807f0902285c3a78f95020a046c81f87cb0ef60c4436f827913da0eac68d4a17a8920ada455c3e9037e01fc45584970032356c75d48ab942e0fa401f81bf28920adc3a7801100fe277c3bd87e30dbe04a46d588aa942f0fa40df803f00fe404c73340a5858a02921f4ca171bee1d3c42c944900fe39943bd86df1de251f4747807f07d23fb268ecd1d058a3562778ca1700fe277c6ad81c3112e125a53fc3ab2aa1285ea24807f142e21642468f8e942f216403f83f313c23e6242cc07f13be285c42c819314fe53d46ad91a094ff216450b94491de1216642c94051bed2166a248a17131a06fc42c482b90565d2c3854a178dbe01fc4ef877b0e9e1d343a58a7f037e00fc0de81c52b62292c44b8d012d72126c2fe8a1710a934062f585f71b1201ec42a82bb057e1f8439b89e11a0129fe36f807f0ef61d2c4ef8e651026154c3bb88970cd2186ca519381280e17f4c7996b8875b212c30383ad14fd423e56a90fc9d9b08ec38541cf84d2073a15bc897056d3afe0c9807f0376399a15bcebf15723afc778819300fe40843a582b919fe3b3415b89df0a7e426c36f9796a0633b348474e7f9d9a06f473f4ef19de2064c03f82b919fe3afc818919f234341c4248519f80fe26344f381c5056e201cc155031891a3e160c98e6700fd3bc60c9807f03e6399a766c54113bd399e8188e669d7f064c16f4c579d863ce44ea8f30941f481c79a49178186009a44cc7e52481123e2d88f84891733d466c82cb19c912160088a0884a729e431489ee84a31edc8d0419380fe0cec19c8333122e226450782e705ca094410c819284a315b423090c90b31064e19d8ecd04a230b40c9848b090a283c05880d318cd094603f848b091e094c719819306760ce41998ecd15660944242831518ae0b2c762839b1d71094e507833b06720ccc7668ab30326123c245807f0e9e410c1294a0f86760ce41998ecd1566064c242848f091601fc8cf825104a63afc507903b05260c4a507c93b23a25b3c12e8a0e84a7094c03f4ecd9132245c19c8ef09d7f0ccc7f8807e84a73fc475f42519e523b841298251048a400c7664ef1961615fc2bc858115fa2c14bae8af2929b3bc45584917866601fc48b8ff1122e123c245894d122e0cec03f921f0eeb1d3c3ba521f891e245c19d807f1da247ee29c89de9da33bd479982bf1d91245e8fd8916924719f4491425384a63ca2128cf291dc209446d942539dc2094c7ad491783260ccc242848f09163b4405889171c9200fc633521d9d923d4c1658f32a42f40ac32b51278bf217d42df9126a07317bc2f9806a9c673b0479482cb1e41283e75c82511b4926768f09370914b3e0c452480d9c662034165899c9417251c49d8a0b1b72283c12882c31ef13e1623087658eca40e416182cb1f0940e681c82bf1fa93b462478ed09b7336e41618dc8933b26747194193891e064c170807f23f64902768d24100fd275601a825f1bf9064e245848f06662784724807f091e0b84199819306761214245803f037a428c4ea89de98f33bec15f8ed093ab3944209937f125204bc4ea814a8327122c24781932fce081c19d8a092c6d253636f92088327123c245807f066625340c99217040e0cec63c8a79046e245a90bc6e3008a0872903cef7057e278476551fb86662af28f6c41712f940fe4ef807e9fbb40fc87782bf1fb927e64ef9240894733ec251481793f2205a8f4c74f0dc61dea8f1c74f1291007600e800f16a140c60d08ebba0620b1415d94491d7540c677482bf28923af27e3c2c31ed513f627e8f8e9f073e0c16182bf1f8d3e0e7c182cb206145162a09144a3c300dc01f8192a3bb294c68051d78dbe14fc8c7493992723b327d2d2411f4a1f943cc51d19b4e0afc6d244fda89213f2489c43308f2243c489923924ce513491a51cb8e6a583a666cccd145546e679e8f6505963b4a8cdc2f905bd4606334864701ae25fc67495890d7a2fda8afc0bb29520b7a87dc3e3247d43de8038992a0c7004405e80c701e618da7fac88d103a199431093431ae621527d7c2e526a9351e15c94491a8d3e560e3803f20251a263a797de8ac7581c328888d0f3e4b3c34485629537581c328888d0f3e165c9ff92cf0d132a6c3444f898b4e48927c3c88f2745397e1538fae9c3f1974c09486f9aaa4c0a31cc14f086a11e4958890f122218e491c928130ea21ba5d1c6611745340e1278d029c3b21848cd4dfd8f6e43ea699cd33292137666b4915e8943207c25041a581ae0692633d85318cd2a2e0088a8a8bab186c2ea47778d461dda601c20918052c360208b0c8ce30fbc33840498e460122666c6b1237113a601790f682cb05942744cc1862a460264dc60f1c3d2af610c807e957735a4831499b80fe3fd24b9c8071f29018e10380629293397c03f43af875e510a494c4512dee28ac20b8c5906b61afa046c1ed011a020451781c7027e) (ReplayFast.packedGroup 6 0x3a34314833d301623fc3ad81ad08263bac78f8a8b239a4dfc105864702621e9c0cc488780220f4419b833b13a23a3419882030f120cf444388a5003a602c80f88fe910f00441e88337067627441988203067a35544ce9371016229e40e18043131a463c2ad487f884a2e444de47a7858225fc40295bc8f4b1fb43f7884e8f1300443f087e5067a0cc419d833713a2285431494fd0f120abc30285fd0e961da43a68a3530de35547f3478993a23c7ca7e4761886610c45504725a7da30aa37ecaa30def10cc2188b668db707ec719468f933e028c54191848743196c1d044f1909a13c442745c980223c7c1f7885a82df19a40b7457787a227440b1928c8aaf25c419887cf05ce205c107853b0aae09546dc8dbe8aaf3dac16192f904c209246e7453b9ef23f6412a8dc883bf077c492911c8a3b253c38f44438d8e1b14361910887cb1d847fe439381620b8c443914d2055076e2d487fa829b0fcc55e40c5a42a076c0628011111e188433c86652f365c2c0a694d1072634fc5aa855305de14742ab887f00ad0e4e310881d111e076c911814d180a0fe41f288cf0f561bf4444414d83b60314008888f103a18840a6853b0db61c94a6c8d3f0dce0e4c447922307f2188429d97f703b66184c0282f105ce007c4528d3315c90e4e1c980111ddd0e4e447853b03b6488cc3080111a0e0f441f6896f14fa21fc4b080d700de427c1a88a8f03b6618444791db0c425fdc0a68315018a202c572844330862e5c5cd865f0725110e2218ad88a770534447922303b603147c3885f10265dbc7368d3f103a2224171868f31c50536332888f0c425fdc91181db062a618406280111a0e207433c85b91b2e203c3c488892efe3e1c7bb86f71d5621546d18c7b17461bfc698814d29c25a2c4e8853b154e2a0c2e4893a8a7715dc20f8aa519ae14ec49d8b568f1303140088e528def223c683986103b6488c062878904e62104332970b2f36188440e86f7037e4f423c4c3f90f4e5a2a392ca3d12dd1bf6171868f973a007a2adc7891d0d0f9613f8a1684370a3c5fd41db8cca223c00880c507ca086c37e8e5305be02c490a986105fa47945aa985720565fbc42080d103b60be4120897111520fe20edc88f13f60f9410d82df0dfa188434786db0e4a0bf48f29861103a076c0a691990ab660c417c829715691c9637e83e504360b7c0589805226a035a0edc621103a223c42a83d10dfa0f9410d82df2e16031440582fd23ca615c42f81bf1f4e288c5f18bd703b62caa37ed70b0436223c40e977f2d1606fc06297ab111e3e9a37bce610e1514767c3865130c20044683888f103a188469f88551d563ddc37e97d48437223c310868f30c203140088d07103a1b9c10d88550a3a3e1c7bb885f10c2204c698909904da136c06b8e608a3b1eac062888f0dce27ecb8580110a3a19e43d2887f0e4114764fd888f0c421a3cc3086790a39086e06286e713f65c2c44786210d1e61840088d070cf2086c392873b1eee5a2437b851d0b5d1bde2ab86cc84370314373888f00220f94698821b210a1ab437b8f769207240c54049fb818a2c9c44784eb07ca0b7c32682fd23c90f96683888f0c420f92467c88f0c42341ca68945a8eab05cc59f472398ba077620f8c4082e7107c59c40c5911e260c9e789fb0022341c447881d0c4219e439180c502e60a1c392873107da3a7c7bb874917ea60142de927506c20eb400b84d705fa53440ee47498eaa1d2416f41dda8b60b7a0b9c0c50e4627ec0ee886302e62b621f2c66328b505ce062872313f60774bf7817283bb341c44791e51f0e450c1f282fd05bd05ce4478d0713f61c8c06283fb0c82193432a86210d1e05ccc7193ce82e732fc8a183e505be402c3d580d70b5d03169e7888f018a25bc320970b09122b92062c88f12de218cbf78ad90e46223c4fd93cf051a341c2338a7d12de190432a80c502e62a3a062c88f0c421a3c0088d0708c6077465f85af05e644fc0624173911e188468393cf13f60a34233896f0c821a3c3918a7d15a61a8402383d101ae16bc6028ad7153e49844679281183e35b40b94ad782a2053c5ba4ad3a79e27ec14687230022341c447881d0c423a7c7ba92050dfa19048cc970b02fa638a552d5dd163915de5478ad715a22a942bb8ad28e4727ec008888f1aae25bc68389fb0e5e1c8c008888f1d3e3ddc17e873b0c42452ca2d8d0305bd341e447979b002235cc4fd8ff50cca5a349118879103a5dc43d08d6331c6217c19b87f30a9e39b2681c8a3270e27ea24ac49503261242680c059004d3356327897f145d33165388ab4980319745e5c0d715f90f5e0a7861510320f5c9538bca93db0e041c589ec97df1f946804b4980a2340a58bcb170f7e1f0c6cc4b179a9e1ef46a9407b80f6242e2dc939b3172035a474c2711fed1a363d78ab515ca0c7458745bb8d7a009a1ccc64f0c9a16f42df84190836114c1b2407b8bea17ac1cc807b13c60b5cc57850e873301042dc85bf0bea17e42f5814b037e0e6404c915d050e143a1ccc5b90b7e01040a582050bea17ac10c97890d7a022453c407b962e17d42f5807b00fe086481686dd0a1e025c683407b808217d42f5807b0a1e1cecbc4407b962e17d42f5924d0a12046c683974500f608142dd94490082193c2df85f70c7a071c35e80270112592c451890b0d82)) (q (ReplayFast.packedGroup 6 0xcc4920848b05c619e43f587e50fb20cf419881c72016218c20b8a81209a40bca2086ea88b702c40dd81fb27f2116c81547a582c21f9419883370f4a069c0b1931511520afe81d82be8f4b1fac3f2820d067a0cc419d83370f5e07ec92082e505c20e7405184d9118217a23c4c2cb1c5a3b84a848f5a873b36946d682cb1b65083644a80c5066e0cf41988879073a3554981866506764a849ab87e7041a0afc3adca8302721d1e33f8af4857f24646dc82cb057e378a33fcab70c8b01cc547420da6ae1fb43f3887906620cf433292a10a9e4ee40628337073a3554981833b05c227ec3228a8302722adc10687da8c8b38241658e228a4f17c42f79304873b4cb43f792228423421c0b0c39d067a0cc419d8337087a1914108867f0fd61d1c17088a902c20fe44e889bd2606149a3a3c7e506620cec19b83f913a2251a33fc64507aa0cec19b867f07f2285233fc67f0422191421e839d06620cec19b83f913a210944a3973905c63eba33fc645087a0e7433f83370bf219ec1ea86a10be61814bec81610d520cf419887af173a4c0c05882e51c72010c39487468cff18142f994d907a90846322843d06620cec19b83f913a242dc3f782110eb51916c05839c8aaf18a481e98b3032912d60ab81d705de4c721cec39d087b0cdc10c8330873b22241ea86a50d420cf41988337073a1f3c36f876d1aaa08fc5869013214e0c4a1cec3d5073a1b9436c864511120cc419d83370f5e0fe441e8557087a083c4de84b51b1a2c0481d8924887b3f0c2128c77171e306c21e8ec48aaf2224198833b066e062c25a8557041e1fc42b6867f111e10945c08c76896b26f45ce82e114150e76322839d11120f5435286a1067a0cc419d83370f122294569888311fe06b43208e8f038e07ec0c587290dd6205c8e68fed0a6a005c25a8765047e1e9c3ed8919154e139437b8baa8f13191444483d50d521a8c19e833106760cdc17282e112fa02c40d6878900860fe4809866b096a1e9465b8dd5224e25cc8178cb3137a2a9c37e8d768f4b06b41ea86a52cb2071a3c4c7290dd519161ea86a50c8a1c4e4558e008c8b0cc432287ef173a1fbc17082e507aa1b64198833b066e1ebc389887f137a5cac7c547138f2a24947e1464587aa1b9436c839d11121aa435186a1067a0cc419d83370f5e1e940b38ad305ce0b94170897d0fe24eac56b883b105a1e2400b800f0cd62be42a181fb0c8a324c26c871310fe2c748678ff91c7a54247da471387aa1b043d38712963b21fc3ca8aa72b0e1bdc25e8b5695af51040de841695a7229477588fe8f4b00743c4803f037a404c9bf88ff11491e268e9855a8e270b8485687950f110e7644a979b073a1fbc19d833724460fe21cec7ef0fda1f9c43c888907aa0cf4198833b066e1e943738ad305c229144ad833706760cc44de887907aa1a9419e92231fda2744389839d17512b4e37389472446274255fc1c5205d2a960e181a291130f54352833d066222243f286df0dc61db400e965091130cc419b821905de0ba4171842907aa1b0419887af101a2a9440b8b9d0fde1d943d38889041e628c1f24aa58fd62e72540c459035a31648b6491f8fb6247c5544a679d8a0b2c87f90011c8a383c3c390f880ef43cc87290dd1c8601dc704474793f6282c1658e231c8e402488d87472215285e29a804326e1282e87990ed21ba3ffca838e0893f73f6c7e88f7b1b96541c7f0499d9f964354165910092771094b9c49259c8643b44b38ffe924321bc29f8a64841b0b2c10682e1157e09841248dd6841b0b2c15f820d102e09846f14713818a0cf419b8139156d168e2d197548a3f147c3d78fa90cfe3eec7e1883d0fb21f947e08fbf1f7a1b14377874118fa1c4c4b4835512be1e2c2a38e3105d60bbc7b88fb5086646ea3eacb9d066114ee17282eb102e14ec12a8fc68aaf0bb43ea8556919f108454148a985c60b94bdd488f9f063f1476282e103163dcc12a8dc08cff3ee43f78fc287ab0cec19e83d515c9147e19e833b066e2a9a1eac3d506620cdc101851f0f4e19fa444c33106763f0c7da87d90fca1fac17182ef08ca3efc7dd8f81101a0fecaa38f2d234919fe19d833707f20cf433f8a67161519fe19e8331066e2224583867f1f86083c55a48898c162b2ca15980b153d1e9e1988425067a0cec572451f86620cdc10183d5067a0cec28f8211084a2b92108c3311f52083c1088789128e1f9485b47898f5e0b9c17282e1216638ec7f980552c5e624c3a090af0fc242c228fc331066e080c19d875b0fde42dc19b833b0662080c3ad87a50aa61fbc3f6851f05c2004419e84252e7226f41598d250a4e3c7c8a3475ba15a3eac10789bc8a3f251c3f390ad1f560afc80e43d5867a0cc419d833707a21e24101875b05c60ba417782f107aa1d943f78b9c87ab080c43f8887101a274400883d10ada151c1ea87a72826159c95f8d550a3e56dc4c694db0ab50f561e883dd14160f5401b8dbd182d221e4908fdc8f4f2efc1e98bac8eb70cdc19d833113a218a4101833d110e1e9c3ad89d107a2034c44481bd028e223a3adc7a705ce221c19b833b13a218a4198820300220f443c48e210eb62cec3f58a8a911f510440986b3100247b2444c98d0ab6536c8e991f1002e04c4c0647a787a21e2419b833b0662221c1018b9d0fd61f64452801113a2) (q (ReplayFast.packedGroup 6 0x30c2ab8a7d13be0b7a1ccc13f028a004453c919309aa061c5fe8a2b09f614e43754349802219d408580ad01f639bc030864d0bc10c4e9bf82b114f20c4c326976523910c4e30384d300d213548b883130622048453e82ce8337491c0bc813f028a07c41fb80110cca45d450480270d7a02c42ab89df11490366008802515ca0f540f880110732188c1ce819b010e009499680d91aaa42f429c899281b307c41ea926d23c20d2409f8011073200543bc8623073a066c0448087037a0094bf7866522ea0304911867501ae036439e84652b6a106c32686b52bd25c247958403a08a0ddc82543d5a65a00440128399002a07c4311839d033602245fe91e1069204fc3bc805900be021c0de866522ea488cbf7867514fa0b6c16782d701ae03642d7873d07aa25fc35a899510661bac78f43d58c9619342b5841b05e223fc687439983e247841a4813f0022199450480270d7a45d44ef80b10c46399c1cc9240873b07c48f08349002219948ba86230cea17e43028159232e282435e80b1171227e21a4c01103e219940e3924f02b228ba19bc1f10c46199433a8185006e33540e34187802e134c8c985ae81b307c4900813f07de20845b4815b066e004433291750cea036435e8e5f0692113427f40d983e22da49008821030e1994008808d066e45d431186751f2a277c6ec82df14fa1e3c06a80d917d10e665c498af27310e4e920801e867b3cbc7a182cb1d890cee7cd898705920b147ea41498cd2002c0a48330866f056c1f78145249d0cc60e394a3145d0ba6554857b1561026eaad809a857f223465f40af887a02ba13bc0fb276908460d38ef8841b1164b2b41618082429a057c2110fd602bc314888d02c220841f7885306621f9410689472bc6056c40b87ef0eca1f6419e833b066e1ebc3d388870dde09dc17582e9047208dc40688a51426151c401980b23060afc1fd8eeb1b1619448cc86c10ace135c26c871112d246dc4af91a50f161d0481442bf9b8a4afc3678c4907ba2d7a13bc33104221f643f2820d015e1fbc3b287a7110e1fac314888d02c220841f7885302b60cf419b8be9079a1e541778451101a37142a392bf17bd084613b821122c202ba13bc2110f9e02bc1ea81610d521b7c70b42118faa0836057908d06620b9c0b0888d072502be106833d06620cec057821103f646e4057833b041a0cf410881fb1e7a0cc419b87e10f9e1f9c13b82e51bee0afc1cc9013035a010c7ca850d0c7e159c212868e873309dc15f82e10fc202bc19d820d067a08440fd85230a7e3d3c7af8db514223b9a15fc7e70fc20cf41988337124109de3e782770676083419e821103f60cc419b8315057e504481d831308a23e9215fc2bf0a7e1f9c3f080af0676083419e821103f63cf419891d10a1a0e6215fc33706760cc419e820d015e08440fd87e10fce0afc79e90251aaa21bc8e883990a1a14442a480430bf628bc2f1915687330cf4198833b066e3dfa15fced1141e3cf43b686e110de474428684e52dd62aa213bc0af0676083419e821103f63cf4198833707aa05843d096f1072649043f087e70eda1b8443791d10a1a233c48142118422069c1988163115202bc5ce867b02c6117419d833d041a22a4bdd827726e6070c0df8337066240ec17982eb2f7a02bc3f087e7057e20841e7839923d60e7442684a10c4a0f9440386bf1e921b04347842521ea43947ff90ed021e38221f2c1c323d646c42af439d90860e721ccc39919c50e7636f81c3037e19ec8f5820b1186234c8c742bf8fc2263441583c50dbe2fbc8f5820a84ef02bcb48833d06621adc35d90252dee5bf42fb8b9d10d246c2057c20d067a0cc419d87e5015e0e7402184030582116c0fd867b0bd24c5422e81c3205e0bac15f8c5f0d6e1aec13b96f710d10afe106833d0676116c0fd84030bd211740b18395066e0cc43ec87ef0fca1fac15f81bf0eca205c27280af00da40142bb893b0662205c3d787db110e1c6428f82cd12d254a41f2445b880622641984403873a010c19d8331067a08343f282bf015e01b410482e305ca0b840589371224e160c33581fb0fda336c0b0902f02be40ac2088402873b02bc15f806d0fd61f943f787d9041a0cf4198833b066e1ebc22d84ef04120b8c17282e10162160c0fd839c89df116c15f833d06760cdc03687ef0fd614345418331041a1f94057924103f617a498a845d05d6429c45281671dd65a4c4818421085e1f6c55b445b857e01b43f787eb0a1a0cdc198833d0fca002c277845b05ca0bac3b2881709ca2aa4130853b0fb517a6446816088b7083419e833b03f60cdc19887d9015e4c541ea81610d42118c11f845b062513be19887e524820b94170833706620cf43ec87ef0fca1fac15f806d0f5e0e76286921d1272247c3c482cb241902be0578655057e01b43f587e50fde1f6419e833106760cdc3d781bb035a069c0de924104120b8c17282e1219a1a8c39f83d52d260e7454a8a671e5d0e76286804316a22be40af95c2857f1fac3f287ef0fb20cf4198833b066e1ebc44687a5057e13bc32981bb035a069c2b3839d243a4904a0880a305c613642f487891d9e3b1471285470d9d13be19b83310fca0afc19d833d041a22340b0931503f6122c66d839d2606028c02d87f1104213ba3f8c337067a1fac3f78a64857f0b9415f47ed8fca) (ReplayFast.packedGroup 6 0x16fc0989005260600641a486bf0df616cc37d898d0ab6475ca6d861b18f6331c1c08d3686931a8436f86d9047e256c55a41658022009c8e9882102c9097612e84410732070c24a425d835a00441a4855b131a200c12e801d066e474ca7584512bda367c62c8da30d7d0d260df81c50726097600c8425066a046405796372e0a26f47f0834904ba388a1c9c1ad015e0cdc7ca89df07250e6619c83e90882007424a81bf0ab6263440191d310422e749b895c90086367cbcb425384a611041cc849484a7030c066866b035a02bc008833708e206fc12996ab24120f1c4339021237111c633581ad0a3226342ad867723ae11c41e7c41117390e6628c81bf131a156c0e181bb09065a0420891d71739073e0df898d100604740c98839066e073c8d18363002e007409893c72eba5b5cc3980c11139073e0df898d107620b441c8011038606ecad581cf0186034c590976523a604c444e8ccf0dca4bba0e7c1bf131a200c00881bb003a35547f68451192a5cd49e38c5903f661cc01b8727214e453a052c399037e156c4c6880b05be34648ee84ef0822015c0e78519014a20e441d83cf161d13b6bdb938d0b320cea1e7c34d038606fc0f6811f022e031c98680cb16a60cec6dd85d32422139464340a5837e41840528f9c839f34641cc91dd037e156c16f84ef0822015c20380b10376457c06694cf0676073cbcd849320c210948bb41cf873234648ee81bf0ab60b7c277841100ae02c48af85311f26148c4c68839069a0f3c6dd84ed039e3e321e7c1bf131a20ec41688390386156c277841100ae02c48af85312b0a06eca6780cd01a6101c4bf83cf03de13fc7b7809c879f263441d882d1072156c008897f004e04c48028c2d079e3fac14a8347084a2f121e7c82d107625fcb4184270132364463a842520950e660df855b131a200c00881bb062a0e6416f8d19016213bc288840708220acc1e78a4d1a7a2fd414a8733022e00dc17c82f7185a2a942c1833b0a3e20b44458b11086631d228fd46d2f361d8457043cf862a34640df855b08220e6402b8407016205d4066811f022e457c28f946d079d147e18a8dbb067620e441d834d243233042728bce8a2306fc2ad8411038606b44c6880b03e607dc0f7902f195a2d4cac29211160d13fe0df8441092607bc5a981f7195a07940f9898d101620e490895f5097a2e62277c0b11ae240ac02b43cf83ea0f3a21ec1bb082e37b21e7c89d00320b24b32439994a6342a0e8d6cd2015061e3d689b6830704f4547417982f20fb441e920b108220c4062818307ee210c008803f037e06f40e296ab29ae061c06b801b10ae07448c683cf073227ac136938d0b3246147848f531ea22d2476e439987da031433c82df07320a5c17c89f6873305dc4bf987325fa0e621e7d78d0b6216d40bb985c83a305e41fb8183107a482c0df81bd038a5aac0088e1d030e1af41f688411062210c33c97710f4251943fc88010dbe512473686bf17ee46048c84187a016399a0c1c179015e007c13f883d241625bc4309021037e25f41c94179908619e400896f5018a20c441e8841241613bc057896f12c21904326865110c220041e7818502f2051c09f8145233239b4409897d0dca061c53c91931d3a134c0c185430ade07448c28bd12d96138c88841878d7a02f453e4183828e060c0bc8121087a061a1e7c83d09de258490588e3106200441fc98e319460f3ca28803f02bd13be41e920b11c65bd400884ef07f2638c5d78ca32d161b7ca2882df05f200fc27f44ef908220f441896f5108606140bc8cd109de25c48929199290a4792277c145027e051c0bc8185107a482c4208831018a5bd4421801109de1904326865510024664736881305be5194372900b0162035c00d91932f1a166488a907522221efc5f544ef907a5dc427782df09fa035c8c644ff82be427a277c83d23ca0bf49d144a19e623ce46d68f351e0603d4715445b9c320572226c5b10731100e05792f087ab016402e8309226a0c421cecf131eca3d7c7738b491b690e662308f58869304747944337815e29f218ec31d1f920ddc7d1431d871a0dcc84e41878022051409f8a5d14f201ac06b818686270c6c57241f188060e0c1b8904683370c745724159840a082416f40d992e6195a060c0d907de3ec4bf7831308ca23fc008866503e245d499680c1066e05640cd8a2f008203448fd88a4866f488c06c883d062619941f781f11c223ec4bf788ff08ca03041a48011106a0cdc8ba932d0c4619d40ca843d0c0e051435e801b01ae061c57b43499aea35741bb8d94818303641f78fb12fde0c4c23288ff0022488c41a833707ee19940f8917501824cb431186751bee02c41a4801b01a2035c1678ccb15ee061c303868d1a950d2610c83d514990c4e7d880d90022488c41a833707de4cb431186650cea06b41899247028a04fc1a48399054e0ac417a82b3081a449c0d1964708150e6606c81ad248e05e40a283130cca07c4911883507de00448ba932d0c4619d421e86bd0036035c53c8399073910f61fb855723f60b7c1eac12114f90c4ebf78623265a03641f79223106a3ec40d69247027e19940f88145069205e41fb801122ea19d4189439d830e106cbb2860687330364bf783ef094a491c0bc81f1244620f441a884707ee19948ba932d0c46466420683990d7a)))) (q (q (ReplayFast.packedGroup 6 0x1b7c3ba46db8c420aba2fbc4652d3516be98787788acb07b406380bd0236065229dc5af1d8911a612c82431ba10f561048f7c825b2cfc5c78c1b18e2067463b405b806e02c4522866b00b6071c0d6814d025a0b8c6fb90f6867b3b841648ed4825b00dc0588a450cd6071c0d6820915f20f5419b82810516392202dca450a4605340de812d066e0b9c140828b051e0b8c02d87e52ac614fc29c833d19f233cc6708ced19b22754677433d9bee14e4335814d0cc647cc8d6889c80b702c401b8209029a06f409682e311960cdc147828b05020b9c522866b00b61b6c19e80af0eb2122c66d8523299e40bc90e8ae108d2315c79a440d9ae2485a02dc0b1037a291433a8da100b635c48158a352da5016e01b8a451b42027402f805b025a05340de82e3066e0a3c145828104ea0b9c33582090566103429d91ad0c4214d48cc8f1f105a1baa29dcda10cea533c3be96d2881b0acc10485eb0bee193434895c90a762b5c70d412d825a103467b8993200604b42068037037a29142b28da10df64c2404e4565948a053435b866b01620bf42428d710a5a116465c44858816485a206ca450a6637dc206944903a332d47cf8cd919ba0b14672412d806e02c40de8a450cd608240a68485013a009c6d085bf025a04bc39881d10aca37dc56a91c9196a219444e88051e9115966d0866b029a264c847859b1139121602c805f00ba02c452283d506220acc24285330a721f2c2b290a30f5a19e432596ab1f3d121624289928d6f1adc66e4485948a016402e8311090a0a14936814d15c91d66325889c890b62cc0a68993196a14e43e5817519ba39fc49040e581ca00140734087810e121239ec89b12451cc6a278d708e4f1fa42d946cf85920b0c73946b58d9e1ad2392ce7705763a02388c7110f8238da388d0df0f7e416237ed05d21ce1ee487746fb8efa14d44ac46b5ae7e1ad483f46cfae7e0b2415d90408d77287c87846b585864042324c3771e2112463ac8f9e829b064c03f8f850c921ad44c980410162053424889490d4629ca324cf85032601fc35d8fef0c92264a35dcf8503261aec35494491a351aee05886bb092201fc4c983f320791aee03f91e3129229ec4c946b799ea0b2467246b59bee45141f446a9a8920ada346c7dd0f965a147a4464fa25e2c2a16cc7bd0f86417215bc2d90c9e070c0df82b723ae0fa215bc64f037e0b640c980a5056d13b6547807315de12f454c42b780fe064c68b864f03e6070c0dd8d19056e13bc208902f03ee0b64522819300fe20e444b883b09d9193e0c9807f05b20adc4c981930c93356c91842d9856e192403f82d901720fa4335812f038e12344c6464980fe0b6405c864f07d219ac32495d3091a41c2327c2d907d2193c82746639bee10448d8464f8a7e0fa2324c2d90c920fa40c9807f056e356c6fb84110c9e46c40f78cb48c9f064c3c197648c9301fc75f80b98caa19243278643081e02e2319d183038e04bcae944478c6659aa16cc07f05b2111a325c86320550e461c783911f7918ce4ee82cb058e417a223c19305be111c20391a0888f064c16f80b100fe345c68c8d71219a40ac3598363088e015c2484623901e642a2fcc03b15a917a61f691b28bc319dca0f45af9cae0e447a340d999c603622bbc01f07f1155e7ab8d131d910116c5c812f1fde01143b945438e86167229dc5f50b7a4432297c017001e16fc88b809c8a3f14bc8ab451b81ae16d2202cacb080a2b62288d4cf0b591016309840489ff0fbc6b3419599960652241c28b066d11c602884e3005e621c03c43cfaa6e2d6208ad2910c5e04521b6c6790cf65504232836c87331fac1468a7c802b005400b975705690e4e520888a8703055c9994353a1823a5c1be908886934adc6a143478752547a129c2e72799073e0a38352814b200c8c180d70cd6475cc4e8d171a320b7c0e384ef082203348179585014a1a84a6d40a59006460c06b866b23ae627468c882d1076345c41e81c705be13bc06180d302ca04c43038359002e20e420894cf078e101c52680cd09ae02943c287f52ee20bfc17c913f052a0d1c0e6c6fd154d0296401918301ae19acc4e91d710720d3441e8d171a320b7c0e384ef0822533c0e680c504a602920e6c66b1006460c8eb80d7313a034c0e38839107a030c0e782df1a3202941a681cd112225cc1298d17299d094e4db8b17078e45c20e6d89d1a320b7c0668803230620b441c883d113a094c866816506b2218cbb995ab0b7e533c17c833b20a20a541a381cd15be15e4ac341cf81ae064c066866b01a6408c41e855b1006460c0e38337107620e40618011039e0d2429a85b32e86592c0fd80270cf629c42df94cf06c6218c44e434981ae064c066880323060cdc41d882d107220f40699023018619ac008889d0cf2094c35f86e50a86059c32595cd053225fc01381312dae32bc1b142538cf2218428d8a350955086e0d6855b01a6030c4c681650b7e033406b834904a60cdc3e3821b0cea1884bcd8663079e533a10dc337241602bc0d6855b026240142df898d100619ac0e3801104361a8c36f87310dca1eb45ce82e505c644fc4ce81fb2e8616cca6e898f0a3e1c9425e8b70843718cc7b685ed0cf6086c560434984ba094c06180d3019a19ac0d680af00220ccc90a8441092a31640df81ef0ab626344018165002e) (q (ReplayFast.packedGroup 6 0xaf481380b1313a43ac5a8836b037e3cd21b5d8b921b212ec75185c3160d0cf6c62944921ce416c15e902701620104803989d21d635f46bf833d16a219ac0d681a310c625cc8498f35037e0df4751433db18a047c79a4251808262dc12098b9318a6274a2482051cce02c419e8f351e623cdc2238f33134e149401382511ad22abc1b5812f1e2d094679981291b5a0bfc17b847104a23b8a223cf311e6a042c08d84a11b5a0be42388ed8867b01045398e670162401ca24989d088e1a94c5b824131726314102833d1e0e3c2c786848d0216046c7138da916620134017950700f23b5445b82f9129e2d84787448d934e009c1bb838f1dfe1234727433d808229cc73380b1200e5124c4e84470d4a62dc12098b9318a08141648f4d1eb60cf44d3802706ee0e3c78e8e5d091b0d64891433d8592042c08d8e2d1b6611c407a833d05f23d82223cf3b1ec60b247884417840a19a45918909046240e2207cfe90a190cbe36c80530416105a194c897111a0cbc44a888d0bbe225c44688ff06522e946298d51185d0ca61948b851a6a2dd2194c897111a111c2078328888f182c32d9249282a304a207c46511fe103c6f883df07a62ccc60981472b360dbc750440f88ca23fc20f8c1307a606744d8875506ea56cc0a3883d1d290ca6613832918950f5e54f8ad906522b2a1b4c0af20b90736246814c80ef0da405782df1a32345c22380770ff6225c1b480af05be346468b844700ee1fd43d187fb112a223405891350f3a14440df8e8f12e6103c16f82fd149a02c489a82f90e920bfc68b8d1902b2070c390902f01a61bac4e3892903f621d40c58971039901de058871d0e5201dc1eb80532b4e06f455f4511815e264a223c0af0f8e26321ebc7350e5201dc42585d7008617521b4c0af088e0b7c68c8d170cc21bac1b495a70c42189431483d70fe621244c688ab28690f5e05891350f3a06b43d180530a210da63e382df0162198422386eb02b23a3c4c685f3003a0da45269083311a225c1eb83ed15ca2e9c58943d79d1e111c2f9801d311a225c16f8d190cc21bac0ac898d01620da48418973149a29146dd8b511a2e1d1c1eb91950b6d1d1e27f91672efa25c45b28bc9086210d45d845f39d1e0b7c68b8d1902b2162c70989730b6f168c4c94447888e01da165c0770596111eb4495a685971cdc2f988470b6e3fdc5ce874705960b9c223838d1f3a0b247f047478efe1d6a2dbcff721e63f0c16380af20c101de057807685973f8c165911e86d30ea420383690d660ad22b2c5972f8101de39b8ff705be345c68c807709db13bc4c940778e6e3fdc3ea871d0e5217cc41b884b108e1cd416f8e8f080e103c68b84471a3201dc2768f910aca24a41fc456582b215940f687f72f820bfc9b4812889db0b7c68b8d19148a36ec1eb95bf07ea5f6415689bd1d0a12067e182c721e50f5e60f8a8e80ef120416f840702b2420c20780b100a6345c68c80cd0cd6034ca678f6d078e12bc8178929038e1fdc1af82f91b760bfc601807715121d1c00c85b709da0e3c5658bd117be2d941eb8b2a80ef05a41fa8d6f137a01da3eac7371fee1f1e0df89928be71cdc0088ff7131a22ac2f98833108a1fac68c82df1a2e1f1c05881bd038a06fc8cb95d28f8f1c7439480b100a61cdc7fb898d007e004445580270e6a279c00a840f146a569c29898ba8be71cdc7fb85f323ea1bd441087128be71cdc7fb898d007e22ac2f99427029517ce39b8ff7131a00fc455898d0e2663ec0a5418383062c1a0ebc5f31096075c18082ef052d1ef600b83608f73186c0a546c3815e519228ec6c30e860994378851d22051e9e01b80ad1a011e9608b91788f2b046419b4325864a27f23c7c28514d510161ef84048f17058c89647859be61fca3c1c52d1abd1df673d8f1f295e1afa1cec1fb07391d6e05787f68be31944b4f425d8be24f2210dc21b04b9198629a80432025168e05881bb00ae533cb5140139042004a2c9d2150181120605781db8902164c44a8879242a1df4058803f03b61a9435685bd0d66399402990cd0f0a56442d185a9131a19bc06083f88b53200c63645a3912a21e433a87f30e424df20edc89509021df402180370b4616a42e08593018a48543308d170f0a36ecac8878310261ca40ed80c10eb51e0e44a877d008600dc2d1803f0016188433a92c70f063a3c4c684d70f132084b4e4661890216a42e0889510f218843a78e6d0f121dea240c5a90b82164c43c82df1cca39b424045a9912a16a433084c731aa234a330c8790b5239942c988950c421e2c2408e6d0cc237345464481912a1e3c24081bf26f9120644a86211d1e26341b2988d09020ea43ef94b526851e3e43c929d00391e2e43c85a91cca2254310874f0ef61b7c3c4d4d910421e0e586877c8b53164c44a82df0efa00fc02185a88efb21e494e90128b53164c3c28895242a53fc3c184ab0efa16a40ed92eb10821ca4105855a8f0b0b7c44a88790e6e1e146a44783a9fe0b7c44a8879131a1e0c39b87859f2e076c52282968f07225490a929d0efb0b7c43c8a451b76168c0608a888b27086444a8abb3172168c84c88790c42485439b876104fe627481686e303b61fec2c9974526fa06fc58386b5143e0e3c3b9c42518d6319449f8c5c8ecb109463747618e6e0abc37393d68eb31af45fb83308df7) (ReplayFast.packedGroup 6 0x3fdc16842558be6390411090ef2a3a1bcc82e896506aa23cc4bb825520f242c412e8f3684ab0954702440f908e42c2197d05d065e439c20782670d19103e110832f0dfa439c2f98e4120ba43bc034840f09d2161470280f521b646fc7f4853504da08bc87090b1098730b427284c28b0b01a408d826f21c22f3c7f484dd21b513a6110832f0dfa103c87390ef20ba17cc720806911f613a47f48bdd21b6151c07a90e102363812274c4d904421bf4873905d00d2025c136822f1c0a42c461684c380fa1c641ed9358881f0884877905d0be63904168951320510cbe1388ff7003508861108ffd065e0804873905d04423ff41978f37022e381413380690606434408f90e10f861394261846d216209b45e7840f0035130e8738f37022e381408f90e109ca41743e1826703e601a43aa8bc4865f08848cd8ffc8443088479b43278a8a1eb2110c01b04421be419382df0e92433405882fd072206b41974391a1e20e441b4c1bf1d490d2e36c820a864f6314110425d822e381403481ed037e27345a942218be6390482e90e7169a1bc412788e706aa253c479822105be3cdc08b811f1c0a438463984e50f863a9438a83231fde1ac212ad05d21ce093c11bc6e90645088679b90e70442045c7024221a0ba3cdc2f98e41169a239c4a7824f0de2047c8708c730f86139475295090e2a3ef4362967f21e1044e12680e780a2237a034c36912ee381403490db0226438426f802f04aa0d2c2f98e410442039c87942219c0a013418a90db21c2137c01787af21ce14343fa82672a8a0c0c17c87a1115e43448148bd3117202a4308843501c1039e02687af0fa243bc2a384e92a8a22bc45b88b51172257c49e88f901ce08843c68585064e02a46f8846d0bae40a2089c06921b625dc702874721e6439c3f787d720ba43bc07a8e4102263cda099c26704b2439c7fb8fbc80d302bc33f90e7008625dc7028255040e0d2c82e8267026601a401987fb0fea0734182870519760c0c17c87a10bfe0eac8688a210826405ca8c4069826625dc33f825506960334034806704ba169c08f90f3029a010cc3d823707f109767028d8304b904ce4bb8e050cfe09541a580cd1b02360c099806900ce00cc12ec25d1f7a16dc16f425da37e4e6c12e918a8267010c0998cbb047e1fd435085a7098504ce021820711d60b7c058802702be22ac42b97ad077a156c2d386190b9a04cc3fa870714d919fe39a87c689d3098c12c90b11f7a41e416897c7205109567fe868d09d2093412a905d0e1a439a274c34b0f4a19fc26c84e921b61f1c87387db89ca1f5601990e08f8f0334c5d44e98f5e13a426f90e70e8e43823d2c02f005a1e9233fc05106961ebc03c88b7129e19fc87384e914ea1e9686d88eb1f7919fe33f870d8fd643ca33fd05d1b2619fa1a5c34b0e6e439a1a5c977069518c613c8ffc86971c342f98e41069618c416f8fbd20ba056470282970b6e0be408f90ef01ea436ca45823116451d1e3f490f28c63006c318868d92ee3812318c68d21ce1ebc3a390db09d218c47fe47478e8e1a341a580cd0f5e46fc26c8755a1ce41741208327152223da318c68d21ce0d2c82e8755021643cc72087d70c611d56017868d21ce138c3a3834b20ba09043d787f50c220c1472047478d1a0d2c82e87af0dd23ff413690b108da3cdc868811f06061fd2374d0e709d262e486d46b18d8a43c2346c34b20ba09040668739200609c4c5d8e051ffa436c028802f21e61f443f490ef21c2579426f91ee8cff43bc3e890f28c6303d48774611864e542caa245f3820e3cda2efc075115e22d41aa88b912be23e4a8e80e50f1a0c9c7fe84350baf0bd486845b7805a43843d790e70fea13943648c8b0b6d1756051867f1c09171617b8ffc8b6f0be47fe45658bf619dc6bd91f90add043602c810d30e512ee4f88496847708ec7f784bb13be408467f82b90a661d2c7cf45258b7a0ae4104874f0d7d08ee11d8fef09763e3a11dcfef097633fc15c8565047614922b2c74b0e9a3e7a292cfef09760ae467f86df0ef614cc7cf880100221afa11dc7e30d620ed431880c3047512ee104874f0dbe1bec3bd85390a66150425d80b1219a06f40df80cd029a20f4318823b1a7254fc572423b8d5a08ec288cbf71cd912ee25d879d2b9d12ee0df80b11fde014c0e8423b84761a32238c7e30f9a1f7c08d8447a1ba418472190ed21ea03d470444178f9a518c2d6436b80ae3e62046c0af06d6111c351801b219a105c36f86d7011a1f34085811f2152101c18890a90d4a213c1d5912322f1023600884170d46006c86680bd281206b436f86d70d4a1fe417c82ff0f4611c408b80cd295234ac8548973146a12ec0e2808d0c6512ee351801b219a06b436b87f90f46105ca0486df00220be417f87a508e112365128c55189e3182238c0bd018e006c09491271a5642a44b983e4888f111c39487fa888f105c00d811f1325105e00d86a3219a4a7406686e30dba1ba410c971f2d8a15943fd87f331ae15b408d810b05f2105c5058765084a1dcc6388c6518ba31ac1c78611145a17121b5c4fd00350ba61748aaa867b0104c4e98b7318a43ac19e827f215e3cd40df83891d450cf6c6298b921b251248738041316e090419e90df06d6094408381171c7e29bc701802f14025394aa2436ba8926314873804120b6))) (q (ReplayFast.packedGroup 6 0x1dfc6c08d8300d2030c85880e51ffa364cb1784e509be1cfc87390db056a02cc29e853114a9039682e90e10f7639042a3877f006636046c180e50ad2159cb9784d30c7e19443298f9505ea10f481783ab21b6608c07a90e681cb2c0caba8aac80d343843dd8547009a177a02dce41001241740258e051f7a0964016804d05be02c40198d811b06016c0b4811300ea3ff445888d7009e198403490db216203d41c390e721e25c341c286ff0db23a941a580530921016e720800920ba012c7028fbd04b200b402682df01621dfc0198d811b062a3c02d866121b603d487380c3216201a47fe95151b26238426c891b01ca00fc5a881c5037a14b4242831081cb436c0198ea5027a2c1c25894ff0a4643cc3f485b4818705ac052cea5037e3cda034c00920ba39040258e0500660b7c33090db01ea439c7de825904f601a43a38ab280d300cc3d78175039a43ca02dc56d20ba09640168033009e236c46b88b511ea551419184d90f5e576428d404fa066084c873968921b5012e004905d1f7a1dfc03480a5009601747fe82432a2a238446b804f00b6084c86d8f370a6a13e4bd6839080b700dc16f80b1006636046c18b510a6e14b418890f3090a06ec02d404f9f7a002482e80a500ba3ff4121804b2a2a238446b8069009e1ebc01b82df016200cc0448bfd21b61b541098b510a6e21e48a490f30e4e624c87340a580d2013c01b800905be390482e8fbd0efe00cc3a390e70fe61bbc06180a50139030e12d86c9006613642cd84f92a46291414f90da814b056401b8a2f20ba3ef412d82df0162009c0198a791d4a41b401880c3265201dc0528b50818736046c188d506aa545c7fe838501570c7c8584069809e00dc004877f00661fd451d8e4100124174870877f1f7a0b7c02787f500d25cbc019854700ba3ff41218a4680d31ebc0198a4500d20174beb8ffc80d300dc0198a3a809f00dc004905d1c821dfc019804f21c2151c3dd8b03219215a4b97859909a64cb404e404f806e002482e8fbd0efe00cc2b680690482013c13e805d04f2439c37e90b10d92030c06b8d2921b6084c46e894f2a46136405540c385be02c40ac80331b02360c5a88a2f0cd60bd411794cf081a43446168411072e4252027c069048200dc00482df016239047de877f006636046c18ffd00aa545447088d701ca2d44330866b0a5a436c18886d5090a102c06181bd03525ee402740e58ada00cc10990db0a6a13e4055d5d90b6901a601b800920ba39047de803300d23ff402a82432a2a238446b80ab0426436c27c8bfd014502ae7de800920ba3ff41218e4100aa5454470891b05be02c40ac877f006636046c18b5102ea1984291866b0a5a436c18880350daa12142568a2f09b248544b64069806e002416f80b102b200cc6c08d8300ba456c98180270a0613cc0aa96831042181a004ce411f7a00cc6c08d830012381401b80e5059e40a48ea88ed11b2229c09590e100d20a3c7fe80ab2c120c7c87384f921621b2486d825f006a4482034c24104ea01a2147cd811b0654741228249216204ec873412b8012381407282cf205239048ea88f1121a551c87388ed114e00dc7de80331b02360c879812b2aa65824a08815b0a0e3612095ce411ffa5474122840e81cb1dfc0048e05049a39047de879501ca090413a828f201a3ff44b390e681cb00247028e411f7a07f40198ffb0f2a120c873824104ea42c436486ef1ffa547447091cf0186291400e8d55205234a43a291a521b60fec24f894b0ffa0d9cb8640c3848239047fe951d11c2246c85880371f7a00cc6c08d830a46030c29a852d21b600d425684b109b2170488783852e1a0044752812f10060d9c8e981bf1f3e5b4c0138409235627ba004c06d049a38147de802d1c82013401990f3065e13a419b8241001204ac026803305c23ff4a8e88e5116a22fc03a80e502d207240fd8f36825700b402680330a8a151c87087ef142e16cc2d890db09b2148c095400984823ef40168e41009a00cc814848f0a4600242a2854721c21fbc29a85b321b61364095c6d52e5100260548241006626ec7de802d009a07f451f80e31ffa22f445d82730012473c858812b0b09123e7209029015209040268033003a123c51f80e31ffa22ec13991cf216216168d2970d221e0fec8d1448f806615142a3848f0fde4382274c033059e035c81497c70a8a151c87087ef0b610cbe0268033065e0cdc16790292f8e151caec432f806603045478f37037e575c752816b21620a3413990e718e63ff212ac337049b064c8794221a162211c8794033930200ca034d51d1ff900ce11090ef20ba13a412682df044243bc82e85f31c8201a412a89771c0a0cbc01990e10252151c0f985b70b0a31a447d972f0166316a2dbc24d04aa0cbc01990e11f7a25dc702802d04820884877905d1ffa364c06680b28b0b0bd413d9548865f09347de825512ee38140168241044243bc82e85f31c82439c36487db045509561268fbd044243bc82e85f31c8201a412a90e704b600cc870854717ba23ec2b485672e5e2f3c2f7863f17aa13942bd8e05195a045c3484255844209544bb8e05006643bc2f98e4100d243842a38bdd11f65cbc0598bce84ab09347de905d04b21a32126d05d065e3ff412a824d049e381492690e684ab417411090ef04aa13a63dd87d484bb) (q (ReplayFast.packedGroup 6 0x3ff41808e41009a18a403a8199115e0bd430291b720522bb410191d4805f021c017803315c900be02580090efe030c01786fc81870024061802f84e23ff405590b11e6e0004702804b20ba5a240df90db1d4a00bc0b581128187012c82e80ab216211b486880011c0a0054004803321ce0a6c1808e4101ea436c29a9745205202a4c5c94ee81570004702804b20ba0054004877f01560a1c13686fd1ffa57941aa88f3046d02ae00a80331569021e79b90f3039a42c405280011c0a00cc547816b06d10006025905d001200cc01d800100fe400c87380871c82029428b8ffd21e6073404d90b0814b07bc0a690f2810f1dfc00480010066016e03f803b040a02b40b0805b2d42540c22581e51195016eacc936b03de021a000c0090076012c00a877f0066016c81480a501563ff437980c30512439c37e800126d62ff486d86c701ca0d5c8ec40e580120814025805b014a1e9c019803b00024dac0aa877f015602b402c8d811b06058451780c1027e14dc50481a321e6208c0c695030bc20c2c2c5887d11390006025877f0012030c14486fd21ce02ac7fe80a520ba016c8148745002a00cc26c84f90001030e0558ffd014a0164025905d00b640a43a28009007600543bf80330222140426c84f921ce1bf4000d0db0d8e00042ce852302c102ae00482050096016c05287a700b200ec82e8015006636046c1826f0a2e456c18f862702aa13cc85896830c0e0c041e090d10826405c2368bb2814b012c02d9029001200ec82e801500663904054971b1ffa09bc8ad89f509b213e487390db0d8e548c4b491b720e6549a02dc00905a2002401d804b20ba400c87386ef00b60a1413790b11ffa026c72080a521e22d1c4b483552a625682052c0090076408a04dc009169a239c4a78b47204643c202dd8b30011013e140825480970054004804f05020a0c1358e0521ce3ff4166804b2a6a239c4a7809b21b61b1c02d409bb1720022027c24d001200cc19b82d680970b5c0044015801200541208033009d0056120800920ba005470282670266439c1689084802b0024020905d04821dfc01980150a2e3ff412790e704ba026a00ac0090482005410c82d0802b012c8588191048200cc00480413156417400a877f1b02360c05290e7049e3ff402e8a572d05029602590b1006600240208d811b0621ca025c0090082417400a82410efe00cc6c08d8304ca098c12590e71c0a3ff412e85172aa6456c187862702b613d41e18606802b002400a8e05048200cc025905d009f095416b404b8482099c9c390e6802b0024120801520ba02b410287a7009600f4873404b8066090401d964502aa016404f86271b02360c132824f21623ff4180818b2d06520c09284cb2a0500f69c38008802b09343ca82d680133ef4004803d002a012c7028059048236046c1850121ce092412f80ab1ff9012e12c8247018500c60c590b0802b360c6c08033001200f401882df015a3cdc00a8e0502b21e9c025805905f643440278ffd0de641747de80d71a52436c36a821311aa23741aa894f2a6242c40c5810d09b21414a9190e6809700dc0df8a45037613bc5528411261e41b4a818587021900560278ffd1e6e002401882df007a3ef46c08d83009606fc7528379212a00540728101014a13ba072c2df006636046c195110ab202ce02b841109dd005607f8015014b10442d1404f801200c417b82de809700c482e803d1f7a57948e0804e80633ef40188e05007a00240fe803305d60b941778ffd20521bcca9a8745015a238446b804f0096436c24f86d512961ff4008824d014a443c19b90b105325c341c286d91d4a00fc89188e32306057c3578928814b3ef40188e0500120bac7fe953511c2235c019803d009e012c473894f0de643cc86d803303260e6487386c900b7138c38b404b8a6a010c85340318012016c126803d00123ef40198d811b06606414584831d4a00c417582e51ffa40a41ab813b11aa4ca4873403d80123ef43bf803321c2012c7028059014a02cc073824d30320a2c07284831d4a439c80680310d921bbc99488dd129e1c5426c84dd013e00f486d40e78012012c70280a501ce18c400490e100963814052877f016641743dd82df021e3ef487386c902b21e9c01b80ad00b200cc6c08d8305464dac26c867316a228bc29196a10cd6103417d80012a06436c67d930f082240ba087c29101cf0a8c59440b39f7a02cc82e82df04861712059cfbd01ca439c12480b281cb00cc6c08d83006e21ca061d05d01670bac7fe40a58012012c702805ba1623ef4b86838500223a9409787a6809700247de804b20ba016c05982eb014a3ff485886f301861b0436a86d321b643c4b86838510063a9447191230b9e5092061d4ad073626fa059d0e10efe439c80686c9146d029602d804b20ba00247de82eb1ffa02941729028814b091c1ab88d529ee1b4c42090f080b7012c82e805b1f7a00241758ffd048e00b401980e7018642c4146825480b7012c82e8fbd21c200cc87386c9049a0cdc0878ffd04e642c41c280a4809701b487080091f7a1dfc01983150f76096416f804b0fea5304559404b80120c5416f85c51f7a00b408980c3044100267de8e410012417416f804b1c0a00b412c805b21c2151c3dd8069064623dc47988d912be403ca7b4069a0ba43843dd8e410162) (ReplayFast.packedGroup 6 0x5bdc1fd8ae50cfa032c001800121de0a9c86586a72052201caec802f05e60bb400f8e411ffa1bdc52f402f800243bc16f82d921ce1b743a8402b800a00cc00a9215018a2b9433e80cb0c42000c00090ef1b02360c0158465072a2084178830706060bf40ac905d1c823ff4814831b00aa02a403782250c0e23844728703239e22fc4ba80e30e7e0c9a015c033002a48540628ae50cfa032c3328003000243bc6c08d8307f606b48b282f1060e0c0c17e905d1c823ff4814831b287e015405488ed11de229c45f951701c61bb41934005800a0052001c0150cfa00048778033000601fc01580c50196066c82e82f121a200bcbc181e7320100be00090ef002a19f401580cb0066000c03f819b20ba0bcc72082ed1ffa0154173902901520bc486880c1151e00bc1f190b107f650fc47688ef21e6229c45f884701c2439c21886f1045900be019800300fe2b92015c0150056224c879402b800601fc120801500662b9409c80c10cca3cdc01592a10baa2bd2001c00121de00bc018800320b900c601787af002a00048778033062e2b94052873d03ee1a5401887d321cd00be00a867d0196090400a80330632417490a8336802b43cc00a81cd216200bc15b970c805f43cc00a81cd014a01fcc5c802f1fde011478c402f802a02940198ea52b12060a00acf3700662b94017905d002a00048778033063600f43d08b0e807b00cc5858015005e417418b803d0066012c0b481fb1626431c6628aca80972a3c0f08a9e807b000487790f3006607240fd803d21a221ec00a802f20ba0c4c44e87d121ce1f5c870830706060bf47208ffd205202a40df8ea500960e546398b4d08ca381447088e707f6062c8e7894f054a42c434d871e80970004877803d21a20c1c72082fd205202a400a802f20ba00cc879887b15ca0c0c7fe8055062e089447288bf01c615140e481bf1d4a07ec3eb87d121c2439c6398e0500962a8c5648465013215c425e8c14809705ec0c5800121de1e7417e81bf05be0c0c019845100961804a7183cb1bf2089c35d8b068097062c858818d000243bc6c08d830e020eec4129095073e56b201ec033039207ec017905d002a43cc00090ef009600f40158ae508da10d485887a10da2062c0c78ab72d6a2b32025c03308622b9201ec17515ca0c6c21a9499162100be00a90f3000243bc01987d9066e0bc486882e7001207240fd8ae5113a2764b2b8ac480130004877803305e63904173902901520bb47fe8055066e0904b1a80e10de222f487388a70732002200ac00121de00cc01781c9002a417417882f305da0b9c8688e411ffa40a402a80a901c222f445d88a7239e25d4a1f869d045a10ac5724015805e078400a824121e6035c01890e7107200f47028263081d00f68788033014651fc86d89d7160e170c1b440318066096c133824f006100ae00090ef00661f643e8905d21ce099c127825b005600c67028ffd0a2e3ef2017c01521e60004877803303f600bc3ec87d120ba00ac873402fa1e6227406b800121de00cc01790e10f561182017c00121de035c019963a802b000487790f301ae00bc87087d71b020052017c033005e07ec06b856d006216644a684610e7628c2018c033005e07ec06b90f3000243bc3e890e700620344c3d95cb21b62c1c56d84dd15322ba4577944b244e17445754031800243bc87987d121ce1ebc01981fb02d21364018804b007a2ac2025c4d902d200cca80803d813201f4702403183f6531455a402f83c2035c879800121de070c35e802f007a00c487087d7113900f60d3800121de3604a2c40319c82000487781a70d7a034401990f30062056482e8583113a1ebc3e890e7218a0c0c7fe40318fb2007c4a6402f800243bc01782f320b900be01990f303aa4344572846d216206fc752883d3216060a015c26704ca00c470240158376070c43b889c801303a4858400583ce3cda001c7d921e500060018005001200cc000826b04a90006000801520b900060018005000200243bf88e90fe9005600090e10f76000c00a800900662acc137826d04e208bc70290b10986439a001c0050002438400a80091ffa00ac82e87bb005e00f4702897b0006434423690b1050e1ba2001c003000243847fe802b20ba1eec00a803d1c0a25ec233800500121dfc17d90292dbe21ac879804b019619f444e404b808246a2001c03d1c0a3ff4015800121c241743dd8005002a3904b178a430e8a000c0349028807b3ff4015802f20ba0014004803b20060a1487390b1007a026c720403d80b21dfc00080050012400c3fa803b21c241743dd8033015a0584335805b15c611b48688f3703aa040c28c908e805f00240028fe921b60004870802b20ba1eec00a877f00662acc3fa911320060874702802909be364a015c0050066095400280090056381400090e1050644c4374402b800a0024019804e800b0004870801500120b5c168905d20521eec00295131c81001600482d720ba0b44814800121c21eec02080150efe00cc0028e0500561fd4017826f1ffa0d5c8ef402fac8a035c996894c80570024144803c800b002416b905d05a240a400090e10f760054a7783230006001447b88f311660d5c03c8ffd09ca080487340019e6e021c0008e050096417400a8009006602ac858802f154e11b486881bf1d4a00ac0b58a8f0226))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc6388c6f18d604f499e857518ca1684872414d80262b9209dc01318b9000e446815d029a04ec3b880028277004c008815d029a158c31280c5133e04ea0aec013018a18940088a9b019e05743b7876b02ce1f34246813a82cf004c008888d0f2618a42f795811be6130426d88c7231105761a2888d00221e843c2414d802235cc31285ef111a2074062814d0ede1dc4b3b87cd0ed61e4c51e84db0ca20c0420b414d911a1b0a09dc0130c4a186c9dc888d21ca441c391813309523192099c01318dd04ae0b7820f1f510496212801a822716f435689e912e1044600886290329043621a810c821f2c244e1410d919a11e207ac01307f103a60ad815506c9039ea3b8b6081cb107c1ee90aa81bb2b2c4d88b128153107c625813d02e5021e48e930a80ff1a041c7933c80fb207433c80331eed004e03f8013010e07cc220807c80ff0ce4009407d829a125a01ec02b0149004e009803d056e05340e680dc807b02a403e8013007901f604398d7002601fc8dc807d002601fc1f4874f0eea148c82184bb0dc247ec17382e101c901f600980a900fe01f47c7403d810e06b403f84891f1e00f469581bf014a0fa43318fa6814b039c24080a52cc9039e83080a5210103967ac8f5f1dce3d3c7b38ed3049200d46fe40a981ce004c15b80e501ba02a2073c08728060396043807f088212540c98013037e086a06ec1bf0ab5004e0098abc818727840d0401380261104043401380260ccc1f984928027021c03f989d289205340e68193037e004c2099745240639e427382c90186425c753836f2169030e03f814d03de079490a81cd0326225c0df8e15313a5124c5c8e7909ce0b2419e87bf195a364425e83531d26170c5cc4013912e01fc0a681bf1c2a6274a2481ef03ca06b481686a50d461a84c6298b9242a224402081cd0326081406180dd00265d941b28fed002e03945c485fd01ce1044a2481bf015638540c140e783860f1c552818681cb189404e829b01ca059c4db82f91dd503962f69765037e14b40598183015503766568b530c261a1c4aa928100263fb461684bd19362e62061d215029a070c0f281ad032601fc2b680c32eca3fb40b383c70f5a26dc06e8cac818707341ac8821236a08d448b80c281bb3fb425e8a9c8187225c31285988137108c6264087810e026c0618b3901ba0fd472840dd87e20ccc05440c3813601fc21180e48137021c04d807f03de234459c409b829a07bcb0b40878136030c0a681f315b222440a68087039a01fc0f9842303922c4c21d959b07ae479c1a892030431030e00c80c300fe108c56c80cd07d1030e03f8423018603740f98ad881bb46e403f40c38082004403f8a73204662dc35186a51e29026e00880c301ba026c0f2804116f1026e03f8b850846000400c8193039a010404d8a7320461a9483b86b52cde02e41c480aa81cb053479e40dd818601fc06e842300fe038c0c98d8d1b122e7427791b881c70b7c68b8d1909d9037603f8b8503ca264c8b49240818705a400883e90cd603745c2867b03ca11240d38907089e030ca2496ab1c2246c4070d64d1a35037603f8423003201fc0c981cd0d52512404c40c387d219ac33d81e5034e5aac8f540ab8156000473a82bd1cf902e680c82bd209502ae36787248153053424d40a585923a2204dc04114e61a8c81190cd0d6a07c415e901906e2405204cc55b0476279a043c487029901f6244879880eb06cc22b841880d32d6c5dd83ce80cf13443d44063a906081c0318512807f00fc7058ea0807f00fc73583751f4500fe1c58e8a8067135430380670e1500c60ae82ef290500be1ff839b144d00ae02a802f003a3e3c1048d2b00660fa401f929d007a00ac3fc803105fa1e743d180bb1cca3a6c02c92c525862ef202cc1bf01663a3a015c03f005e00747c7803307d200ac034810b055a26f4238403f9f1e37dc02a802f003a34ac01983e9152e404c1568043007e016436f96311d1e101c20880750f9a0c4452d803d00ae01e69618bf3178101d67c79013008600c4286801505d101667c7874f00661dea02acf8f0e9e00cc8d7403180624392017c01d1f1e37dc3a78209016234ac01980590dae1bfc29286bf005e0d6c40181cb00aa263202ccf8f05ee0be401987f9005601a402c844680d3234c2d3866080b300cc7c782f90ff200ac17b80591f3a01a41bf905280d30074695803307d21d7483d8d591f3a0c7c6f782611379016e4f98e431c1243b487a822b20c101661628fd11b963f6c7f180f51c6900767c7803300b21f7c00e82970057046c522401d80663e3c3a7802b045e1dec3528365011a007202cc0331f1e02c43a7802b00aa52dc02c82f90ff209ec1a5898c80b33e3c01991531a4202345224055807e2d44046877a80671dc47c78df70a6634ac2a080550eda1da41048539006501563b88f8f1a5600f4017804f8172198a019d4b7006500f668e8d88806706b469c4031ae9a41d2017cff1005742a411d8fa6802b485444a80c50cca4a840608a8f01ba21e4572813915ea2bfc5508bff10f21994950854e80131cb46048392800b29e483640038f421d6a000c01500022254879400180660054062921500564344572867d01960304547800100060c4c82e833721e600243cd8431159a0fb41ef90b0800700cc0028015018a485401590d12f06) (q (ReplayFast.packedGroup 6 0x1af40bc83071af2540a0bcc013035e00441848637094a119450e835f100629748bc40fb802600743b7879d015e004407d9649052e0c0c182801b01a21af451781b70b0607ec4d240fb85ba0076a2480af0039029603183ed00b61e8c39b80af00221fec07d82df05f20bfc05882fd052e1e0c01b816f014a05de009811b00061ebc06b82a711fe05dc2d6916309b23b6c76286731e8105de00186750cca4df40df81bb01b200fa07dc0af0e6e004402d87970f4603ec33a88790c424df40ed82171cf63c7c640884d1002157a07dc0af0e6e1fec008805b0f2e1e8c0bb8179042e3c7c07d884c82f3004c39b8177264a018c1368285015e1fec02d83f70f4662e4ad38a0b15e210943b28b3f027a2b942d0877282ef627402d839f101e20043cb879d0dce082c0318b2710860a1405787370ff61e8c00880d100361af406b85ad2736592ca43850f145e02642fd81c5306905be0d38582813328bc89e406380b61e7439b80af00224f5c031809913ca05dc37386db02dd05de8cd829482df016c3ce801127ae1cdc031809913ca02bc3fd87a30ec203ee31280ed803602de06b85ac81334f5c39b80af313a352416f40638022016c3ce879727ae1cdc0578a1515f602dc1058063313a0262031c0af2892006c2a5405b8e6e02bc3f987f900b6018c05bc699142a1cdc008862910124ecc157881b1bf23d24a79407d802623fc232816e80c74f5c39b801128920a7414a8037023601749c48a2f247a2bec2fe881b0e961d3451a8e6c80b7004c39b80af0ff21fcc001801107da01f403185ef0c42189442194af016e424475a805b0c7e19049dd9449003603440e281c30b5a15ac08080fb06be23fc232853a80b7004c0088737015e1fcc3fc83f700fa018c2f794af0bd617b430d8621016e3ad43b7805b035a0a9c0918a1d06be574c00d8b7280b702bc39b87f30ff202dc00d8013015e1cdc3f987f907da0fdc03e80630c4a186c0018621108602dc84884bf048216b416a944901da0c3c18684a508ca09e40eb81bf1d6605d475786c900b60e341c58eb682eb3f947e1838f1ce103b60098101220a384468d40b78a7202bc015407d815e004440d881f1ed23d24015c4fd23d200aa031c3f707da1cdc05787f90fe6000c008884d29b201f433d81a701da42443b58c8102465eacb2680b700c605d432b86bd02ee04042b5860309a645cc0e0930f004e08547d34177815e1fe484887f30ed605d435e81a70cf6004406883e51f3e16ba0bac1a70cf618fcc1a863f034e19ec00886bd0aaa1a7c303800f03a6574a031c737109a02bc3f994d900fa03b43b580030022048cb268c8105aa018a03fc07f2da1018e0d3867b015e0c2c63180d107ca018a091c457054e333484540ed8e6e02bc3fc87f30a7202bc39b87f30ef61d3c27e407d815e0fdc03e80ed0e6e1fcc426823b29b20fb43fc80031902048c0d685391cca1dec73687770e9e19a44848cff0a3d048e00988ff08ca24ec86a40ed81a2004c05787370fe621341fb807d016e39b435694d929b632043b5909107da1fe400180112e2e03b413c826d0462048c15382f5055223fc01f802728ae05d486a816f0b2e3e2426b84270e46344465e84e31b1d05d633a86651d3251820b7c0132ed9048e00980af00362cbc47f8465007e0c3ca2b85e12a2103b600983ed015e000c00880ed2e660c2c2528a1d08c903b600983f707da1cdc057829701da18ec332897f22c625140bb8607306213cc2cb809c81db02bc076812312fd03b63b580af024603b48ca859730e503b6c1880ec8247266c8e48df7061503b6a309582816f02bc39b87f30ed64244a6c87f9002219a40d786bf0efa019c26a82330c0617ec266875928c202dc14b812326a645fc07640b78cd20044a5e9733145e009c05b830c80fb02bc39b87f329b221343fc800300221904326864710021d2c73686bf10d21df40198233099a01f4c39829712120b72077cdcf1c0637fc7038ddb0d8e374c1ab896880fb004c0578c3713062c8c1da9105238d000e00980c5103a223400180af00fa1cdcb6a884d10aa49743d0977102f21fe4320865501de071a03ec01302ea01f490d83f880fb05d40578003111a2074008807d1c2e21346fd879f0e521f240b78e9e80fb582c0ba80af0022000c446881d0cf221043d08f452b0213ac3f987f92f56190432a885f29b239b403e8df9245e051c9e8915702fa22020bac01100064e943d08df282df22b420382df043242120b3c1ad1439033e00989d125c9000e001817502ce05bc062861b194e18a45a7813d00061824446881d019e3134b6d9367185210a446240cf82ea03140b7866b0bd6223479e861b194e18a45a7813d1d5206e470e881d07f64974067417582ea05bc31286290c3603140bd877f193a32345a78ca72e4232920bdc16f00061894314861b111a03147a296d1193a32345a78ca7095204f486e98df1d5105d6009816f000618a42f7888d018a004454d96070f3e194443182bf0ad60ee4b688f3c82df421c00186250c52186c44680c52ee2218c430816f019e059e21280d6819f004c79e81fb02ce033a0b7c01300fe3cf40fd801b02cf433408e84fc80ff107c62580130e46107c03f8c4480072234905800282bb004c638400380261894314861b111a031400880032e7204ec0a68a9b0026) (ReplayFast.packedGroup 6 0x3e9a034c03f0ede004402d8553008e1dac7b487710072007405787f900d21ab40d78801100601c404c82d5003654940b380a326fa3a642af40a3814602942d640a380260fe4067847f014502960098e911e7a2e2c051c07f00c5026600e88a300b501c640188011146004ca7e92df0c5203043568fa71aca519cbec82d5003607140de830d0ac216b2034c03f0ede004402d80471ed2007475a88130c36215446980130c3619a400895891bf20fe411c870b09aa06fc3ac405b808e00fc3b780111ed2007402d8e7b014a3ad202dc013000600740088039007e3da4023884d183a216c314884f0ede02bc337807113c2004c75990a902ea3a141d4825b1d5a2fb4031806908d6016a038d451261259d4854880701a21ae202dc42f1c12298c4814047802600fc3e4801d015e011c420805b07f2278485482d51b3501ae86e8e0909be4392031c013178d016e0238841109600fc3ef871d0e6a1dc401c801d015e000c4f0801b21520d441f783d100b644cc06e8a9e80b7004c854979b06c23e8400b9167163605d4742823f11fe119423482e8808f02bc39a803f0fbe1dc4bcd8039003a28a49c3801b25160ba201fc01d015e011c83e82ab054e00fc38e88410696016c057801d002200e4023907d054e0aa401f82ab0e3a1ca435f806310821bd441f85a9003603440df81c502961a4c22d808880c741f40088841107e097406885a9037e39a202dc21f1a5a003c24e403f802602bc00e804720fa0aa415382ab00b600e400880030fe61e8c17f82fd05f201ac04c806300e264141e488ff2f56006c06b82d10b5a00fca4395c314f1026600886e50a6a262c0d783bc80e3004c057801d0072016c023907d05560a9c15487f30f460bfc17e82f900d603b46a094872f760e72035c0032c9a41f4008867526fa034489385a2808f004c00e804700d6030431080be80d7011c05787f30f46016c01c801d0006006c009807124e24c940088099054e0aa417f82fd05f201ac06b85ad0c4a143c05f88eb284e29e48be409985be23ac27d879080e3213c051830701e64c7c06b8eb1017d011e02d8011003a02bc39a87290e3a1f4c84282ab054e0aa478f86bf0b7a006c023809900e2040405b4071802602bc00e90850552004439482ab1e3e1c7435f85bd0006016c3e9801b054e011c04c82f705f61cd405b867701fe15749c380d100e202d445588ff075a0dea04cc6750c425fdc74c8060808f004c2de871d0e6a00740578003013219d406086212fee3a64023885107f201f4c3e83110766273c0059309150e3a3a04cc013003a02bc0018099014603eca1388ff08ca435418889ff13b61ef418e40fb8026028c1fc81fb00fa4e1c68d40a3802664140d3931507f10266bcc8089034e4c549c38e208113004c0fd8e50810f24141c1838f1d2901f600983472de5016e01c8011003a02bc00187fb25d61fdc39a87290f2e1e8c78f805b0036004c84282fd05fe0aa415382f92f36004403e884b270e034406b93812b4e05bc04383c911fe435418e83611926348c55a408780261a3c0fd92c280fb5e6494792cb2f7601f202dc013015e1fdc00e87fb210a0bf417f82a9054e004439482f90f2e4bac001884106960f14c0888ff01a205ba01cc01300220074057803900b61fec3fb87350e52421492687971cf60a9c17e8f1f0b7a00dc00d80d7270212bc0518d6b1bf20f241b0836d0c562104682405b8026007402d8039015e1ebc0438629011256cca1392c72aa202643f9884f0f2e1e8c0c2818b0b92046c06b86c10b5a302c26c86eb2e8a3cf407d838f1cba393472d8e4f0a86392a07dcf631df63c4477285431eb9026631480af00221cd43949085249a0aac1538e211e3e1afc08d80d70a0205fc2de85ad00be63d2044c087003a016c01c80af20fa0a9c01b811b01ae022439a8729105e16b42a98677095d022600980af003a25e408d80b100b6000c00887f325be2a4c3d182fd2f5664142d688ff011229e401f4087803a016c01c80af0022021c39a8d410c4a13e43f997d300c6138405f907d05fe4c0c01b8017013102fe00984f08133004c008897920fa0a9c17e91a302de156c8b1894480c706bcad388110805016e00980c10cca260c4e9934280731dac0088f69003a018c3ef803910aa186c02d40398026018c3e687df0ede00447b48771003a026475a80a51cda210c3348ce92f2e37e401c823d07f1029600992c70a4e216a04cc01300c61f343ef876f0ed600447b4801d015e06bc052891d02fe172416a80370d7a26bcaad8098814b1f7c0d7876f0f1e1f340088f69010e18947c4884d09c226bc7d340638ede1dac0088f69003a018c05287c91cf64b7c0d7805b0f1e02fc4268625010d02fe0d789af1f4e006c270405b909e26bc4bc805a814b1dac0088f69003a02bc3fc87350e3a493475a80a507de509c0ad834b0b520f2c09f8145030202fca1740a58e6a0074043c01b0145018e00e80af00c61fe439a955305aa5664186406380261dbc3b580111ed200743e48e7b10b606bc4d7897900b60fe40c2818b1289016e0088afb010e156a00ec013014a1cdc008805b0f3a000c03183ed07ee1f34bcd801d1d6a06bc3b880fb14ee0a1413c876f19021e8c3cb80af02f2006c35e81bf03f61d4c33d81230d9a1c8456e8e8e82f3004416a80370036))) (q (ReplayFast.packedGroup 6 0x5a40e4801b03f50276011813b017e11bc1e983dd016a2d0c04e81ed15a22b1c5548bcd2b3502fe09d80b5191a37c420f8b43013a07b456840b5802607d40608a8e8047008c0798b43017e02d409d80ed190a1e045db40ed81f607d409d80bf086a03b4011845101e60384c3b863908f21dfc4878911230e4a04ba780db0b121534567808919562a2205fc0bf01f7008c09d80b50f5e027a076c02301e603b45a140f3802604ec060809c81db04ec05a87af0046027c05f8937184102d609d80b501d304e464740b58046323c09d8099991a026405a40e187be04ea06ccc8d14a25ef464240238046033e0f18af28047004c09d8023018232345ca81dd08ed008e067802316f62c6409d84c91726186c0d240239882008c09d40cf988204ec34b8b94817f079c5ca40b7835a0334ad5979e814b04dc0e3409d991a029489789512472461c899809d1842026404f40a5814a073c64440a5835a323464495b7245e12f45ca409f802621ac646889d013e308405b80a5172902de04f8c21039202b44368b42816b308404fc09f172a4c1c579409f87a607249ad8df1013e2544212912f01ae56dc6444099816a2bcc1f781ed013102d66468b43014a02b61ef8b951be2109400d8af2814b484c57940a3a56e058c33d88210f8a01940d6990b200a02b4ac4802701a65eb204fcb95033a2d0a04ed2a317290266057845124d90226009842520aa42ac1f6833680ff0fbc012407181a216ea037c1ad019a5e7a034c3db1225019e0a9861307b655f202fc8950015016e3ee87df00d5012682c8de509be415a01cce8f107a156a00ec7e323f5005e05786bd0016225400187e30fd20b7c068804900720a5441e83ed00b600cc5118361002e007202dc1bf24c6346a024c01300220bdc17a816f03f6012441e80891c921ccca20919c8093004c68d9209075623fc931853a808f004c068800b112a035c023926306c65eac1b0990b0d4a263400b86cb108e0fe400e82792eaa01245378af28093004c03f8ae4808f02bc35e801101a219ec06b8003006606fcb5587790c6e116c08082df22be1dac0708f9e8073004c05786bd001a035c0058895000600443f187d705be006c068803907f2388404497ab0ab606fc8e240398026034400d86bd002220840378039107a212402381fb2d56346c1d4807d1652178403089712a7233aa023c0110cf6069c9ba8211262a06fc0e1813514b6036201cc3cd08ba022200ec0d10026000c0198803131a1acc0068add0c461a9400780af0d7a035c36586b907f20a5c00d809d232a004c05786bd01ae457c0078003001622540198803131a1acc0068add0d720fe414b8011004e212440d809d003a1f8c29782df08ca05da00ec29700da1a9431186cb0066200c4c6884907a21acc56e85090bf6518432c8b07003a004c5728a8f03064b9cb68401d838649ca007c6bd002229e400e800f006711f42ad400f801a00cc31186a501ae200c1b0800f0d9600e400d804724e62c1a023c00d029a00fe20f8ad880730034019800b03c20ca2019c4ff17d20d748d1401d815e1af40088a79087218a400680d70016000c3d7801d05be006c06882ab0eae28bc01385bf000a05541b1920107de13fc63381c31b8a0bf426c91cb22be157c66389ed1afe34343398d26803b004453c86290f963da400e8eb506c603a4385920107de13fc26681ed1b8900760088a7917d211f400887130a22156a006c01301ae002c44a80af00220a9c16f801b01a21af43f187dd0f963da4006883d1092271400e83f92b6644cc2638033007229e4013847d0b7e04c401f87090e0e1424669809f1a8a0ba201fc039061a1c2c26895108073135476640338026002c15380af05be003441e87cb138a00741fc95b3098e21243b580111ed21dbc3ee87e30d7a034400d81ad01ae22540b38eb514565d941af802704ee142caad915f02260ba401981bf19a6157a019c111038a4fd200ec0130016003441e8011015e0a9c16f8f690f961dbc3ee86bd01a2006c44a83f7024607ec68d801d1d6a0d7c013955b2c91007611994af00ce0c3414b805f0205003605782a705be1dac0088f6900161f2c3b787dd0d7a034400d81ad01ae00cc0069543003900ce4a088ab131a1ee4545401d85be06b4008883b0aa600343568e6d0cd200740b28131025e174c4028e0d156900760d6855b08362fdc3238032801b082c50e400b803a002c10c800b015e00f2005c013003a004401c803f0ee23da43b5876f008e016c3128afb285a21342a9800b07f200340248fa710ae143cbd985fb1d6a06bc40094510a423e7a024c80304160eac1a0400d803a00fc008805b1ed2011c31288a31099002e008803f1ed2011c02d8625109a00e4a16876b15f61dbc3b8801d015e000c3d792df166e01a48b3807111d6258c83280490a1e002c0068099224a60ea038c625109a154c7d3820b26421bb44028d9d1a3e1ffc66140698c4a2134008965b027e051435e919280b7011c01f876f0ed600447b4877100720074057800300b601a43ce87a30f9a39ec105979b035e01c431492df0036026408982e91fae43941b990a48133004c105801112c64194b7a800b001a059c8b38cbb0bed01c63b880110ede39ec400876b0f3a082c3e687a30aa6228c008801305aa006c35e81670d1e1d4c03f8d8d1f3e) (q (ReplayFast.packedGroup 6 0x1d92080c013127503fe009812c81fb004c74840fb802626f2079c01311fd03c60098b6e81df004cb8240ed80265b02075c01303f503a60098c1a81c3004c61940d9802630d2068c01318d5033e0098c748193004c63240bf80262f12048c013167d02360098b3c8117004c606407d802630c203cc013113901de0098c7680eb004c5c74061802630f202ac013187500c629f80af317200c40d680e2808f1f7402a4031819a62e4018853f0a6a01dc37280af00ee20040ac82df0162014c73d871d0fe900c6009853f0a6214d4021853d149600c42fa85bf0b72242c68b82c1008e08240588077066e009c262808b2961011e018890b0a7e345c08e848a806314fc298853d0cae62e40578d18801f071c4a281a9035a468a005c0130cd619a4332863f0016003c018875d13be1f3c3f387e50ace3cf4212876518e23194a258c6a8063004c00586690cca00c4255989d24820b9c86680af05c6281444e91b880630714557800b006202bc009924105ce199432091b9113a0b8c9e6403184fe0862007c00b0cd6003c0848160801f003c00582e52481003e009800b0cd619a44ef8e6528920b943f28e6d1e7a0714263876518f20e34bc3400b8cd619a473380171cca51240078e6d1a3648240058df6802f399c4c982512e89003e733866b0cd2190c320863f13be1d3c73294490ef60ed47368d1b241207446fb840703be003c04687cb0fc60c4409483ab22d5003e0098df71a36101c05892090e9e1dec36b86e11cca277c5a88a97161a2e2cb54969300fa1f2c03c400b9cce0ac4159800f0cd619a433286410c7e18f431d82f7002e277ca24877b135e002c3f186d7109220d40e8855700622a5c03095bb17160a5c17440318026004407881051a9a2b0c14b835907f1005e4c9825102c1003e3358641001e522422b908b00ea386489d9169008239944c9400f80264dd4007893b006220f479e400f802e004c9ba866b0cca190c008862903d20fdc98e983d2fda02fc080800f0b6211845964017a6ea005c0648885008d005e00993750cd2199400b815d026644bc4aa9281167e326c60d404780262e0a018c0130cd619a449d80311cce5cc405789de80633cec8248f171a360df402083a31caa401c1fb9450802f004c9ba8643108e20f400b842500623cec79a83f90d8a12d4023401780264dd400b931f0aee024200bc01326ea21240088463113a005c1fb800f017d03269ba80c90062007c008800b1142035c08786bd01a218dc080844c8063109479e842526ea20f44238f3b1e6a1b14023803104fe0d8468d4047884a399c781809105f62e3418d8046802f004c9ba87af015e002cbb18091107a005c2128e671e063cd479d82fb171a1b14023ce2b076e3b6200bc00b106a212441e8011002e469c35e9138802f4dd4064824101ae002c44a80d1002e4e6c057809108521ebc008801b0d7a5124ba287790c6e0c040808307008e15b43f485ad09b2189406783d1107a0a1406c96d11e063cd476c80ef1e72110cb2e40d9886e257448a8475083e05cc6258e831825033e008829b0a5e20b440d86852cde2aba064c01307f23942023c7f52232087a00bd37500221af471c97bf002e011a048d375002235e4a41926d00820d8441e8d1a801f1cd4008990502ae4c7c8fb937501f20c0407e8a79001e02445308444818304dc060933d160e2d2c0758b9a81832bf45a280eb172d02de3228020815b0254010409f8a1a008203fc57f0192255c70f402393e61f8c53740218046008464740238046000c648402195e601fc0108b9480ff44dc04f402180fe308409d80ad0cfa027c3d7881d15e60084066977301be56ac3bf831b190a15bcaf98c7e804302b409d8af3016e0044b5981eb004226d46444021815a04ec5da8021187d02de5a18af3015a04ec21880670636006a056c09f018a323204fc023192101fe011807f19210266216914080ff031403f8099172a2bcc09d809f16ee310204fc13b191a20a422a8d87191202762dc8669016d01fe5278b4300fe2bca04cc9ab01b6076460c926b072a04ec64687af036a03646428be7150a0264464809c813326ac0d3899124d62b4420f813a804702b409d802302720262011c13b015a027c011813b0cca46b42b68c8f0c421a4c579801b0c2e2e7c55c831b18fe1d7caed40ad802604ec620842f10ba02b40608b4301c207745bb85dd23862e52056c0130e46004c056886b113a008c79e40ad815e004c09d81dd0022008c43580ad01d203b40678c890cd2186c0a48f2f08ca12940e381430ef21af40588e6681db04ec219842f181d03a6056813b027232340ee802301d20f446f880ed1912033c214842f0f162dea076c013027604e464683d11be20fb401196ab0022186c0a48f3d1e06339c41e88472f26642ca5d8f351b5a23ac1338d1b16ba0ea467d40e9815a04ec0ee80231e420f7c5a140cf827604e464681dd0cb604ec20e8b42815b04ec0ee8011004602b490083ef1042056c09f8e510e6e359c8d18d14815b18a409d802310d602b41fb80bf263e2db479740bf80260e04232917330ce06c407e8a792b7a459a056c01324da0e0423281971fbe45ca011c023019e2e5204ec01303f62aa45388ac6804704ec04e81c9004602b46464023804603a409d4023804607d45794023802604ec011831b013a) (ReplayFast.packedGroup 6 0x6a025c50d14de008201fc5a7004100ce2718020802b04dc088400d80fe2c4c0a6803f1596003469a8ad8801b00fc565803302d200341e8807f162626e400a8b070c1e012c5858a1b153e060c915404b8066183c03f8b13007e2b2c40c814d086600341e890c7021e44ba00ac07f162600fc5658819029a10cc019800d07a226e400a8a9f1436034a00ac00d007e00cc0b480f5035a01fc5898acb1032053421983d11372067406e93eb12562c2c9408375002a032c871922b02da00842ed806d0e7612ccaf38afd0ae62c1201fc03302d200341e8807f162605340258b0b007e01940d68a9f01d610d44e08137030619a40e34065807e00cc0258b0b0c2600341f68ab502d20f4495b80db00ca2c1c0c1912f0cb60e844a8895312aa01b405b89310e364a042e38171094e1794611808726562c3c57e859b2ea9019601f92b702c6069c33d882113721f1403280f917ee401425c80a2807f012c585800d07da2ad401983d100fe2c4c0a68ad9007e10bc42e96ff199226cc23a9221160e197409b89110bce2bf494091f121f60082025c821006601fc58989b9029a012c86997ff160e132456c404b829a00341f6801519fa032c55a803302d20f4403f8b13153e2b9c21a98770c7211443bf8781016e022458285f10d4d00ce5478593161600341f780c11595003603f8b1300962b640068a9f274e25440348a8f0066164c3278b0680d32b9c0a6400d80fe2c4c0a6804b15b210bc00680691a6a2b2a034c1a71042058c538929508ba4c541e68cfd00f20bac833404b801a012c55a80691596053467e8b0f00fe2c4c22883dd014a243cb4c84790d16432c21a8865153e0d24bf597ff01b6308c5478103161502960a6804b156a00340348acb07ba114467e83fb161e01fc5899187010e2a7c21a9877021a022485f8f2316160a9c05a90b9203618e458f974e810f01fc58992b72ffe036c6118551161501a6587807f162626e40a6843307b24b64487935b00d22a7a025c14d00962b2c1e9807f1626206421981ad001a26e40348a9f01ba054c9f583a72bc20d441bb83752502088c212801f054e106c043886710ca2c1c5fa832d0065021e03f8b13241e265c5478593161501a622b84a300f242fa025c821035a0034587807f162626e40a6845114e25cd462c9203153e2a3c1ad843507be2fd485f90bb00f242e43db87c330ed003603f8b13029a0054585800d1596012c5478033160e44bc4a8895d122a01a454f8435244e54f4b08877f15b2036c04380d51569021e0a6847317f101a60258a8f001a2b2c00a8b0b2fd607840968e5080970054585807f162605340258b0700d24abc56c406980d20054585804b160e44bc4a9871b0cb6184c0b4800d159620840a6845307be060c90883a10b8e202c98b8021183e138c26f8737180e430c3f7912a80d30054585804b160e44bc4aa9281029a2b3c54f404b82d20054585807f1626053433483df00962a7c0758ae7086a27040d680a4809700345658a71034e05341ef800d15962084b0f8015161601fc58989b9156a012c56c803f199204ac600404b82c6362a006c015161601fc58989b9029a10cc0258ab50182184c863819d00d22a7c18b803f08ae0a9c0068cfb30aa021a060c07f16262a3c01980fd160e182ca0a8c43153e44cc56c404b80fe2c4c0a68433002a2c2c4dc83d301ca2a3c07e8033160e182c9229415084a2a7c0258fad02ae035c8ae80c1004100ce547807f039e56cc0198a9e81fb01fc589862f0c5a196c5e18b07039e2a7a072c14d00fe2c4c1e9881908660054069cb0b0c26431c087842518021a0a03fc0e5018a2c2c0a680fd151e10140918a9f018a118c58589b9029a614406f82b102622c3c502831b0efe0bfc03f816f01a62bf2098c12314922a7a091c0fd151e039456580c516160534218812315b24bcc06f8b0f0636019a091c0c516160394565814d08622a3c1ed956f230e25440a695df2be22f2a07ec0e515960534bf68a9f0862054c07e8d3b15b103f60728acb029a0314bf68003161e207454f84311616218c06f820d08b25dcc18d82530efe3c1403f84bd15f903960a6882901fa2a7c22f812313b2039421683ef15b259f4b5b82f90419048e22f80fd029a031454f867913722a3c0758123085a2b640d6882701be083449491f300163e5435286670c65048e09180e4825b18a41f589b927ca4ad490089ef00422c1c09b8a09267a2bf2091c0fd018a05340b480eb07be0fb47918f2108aa00fa07ec1d903ce2c2c4d580db18322a3c0d3814d00062c3c538899118462ad467e857907c62f9c01f847a81db132c01040e5818a2c2c55a814d08be486c5878cfd01ca2a3c1f180ed08f203ac07e89ab160a036c51940e5829a486c67e845f156a0fbc1ee80e50112037c56c40ed9e5e3c14076803e80e319a40a3861d27820cc2019cb13151e164c0a681c9086a00cc5858ad9119a0f5c20f847507de20840ad959b07ba0d4468a8ab48067186c3348a8f028e06b4a51922f0b2637e40088811029a2c2c25e8afd2702048c6f8842500e22b2c06e811506a215fc2b88033161e2c14a62962880e3051c1f78141237a01c2091c3d307ba2b2cb578ab48227187c0104111884a2d02087c15112a2255447e9281074a0dd45f841038af215444a89336819719f406540138026)))) (q (q (ReplayFast.packedGroup 6 0x46e18d801a8233043400d41178cfa019c609411181ae039e332862101ce1a4201fc03f013d043e9be8024821b040400c41098022029400d80bd018e040400c808114f228bc03f406780ce040400d4067821204340e78b39189a019c0018c4d218e314a086c109002202dc626810d162a019c8638003170d0436626975f1671042e001802482130f4c62680cb1896182ca158b84820f02bc0124105a4360092081c3ed014a18a404993c481f30f6c01280cf086203e406b8665020604dc0e3801b033e0c6cb70410381ae199407e92d32502244495c801a81fb182430a80a7814e1a4207ccc4d00cf009400d861307b6054418d8067019e10ac2108a0700da0062067c0cb170900960658025019d03de22f86690b72207433c95ab104e06b448086672f3d0036094800c80430084006403f807e003204bc097001902b6056800c81d7167c00640e78b2a0032072c11f0019038e08c800c81bb046c006408f811e003206dc0f70019035e0fa800c8107020c00640d5866a0032069c1050019031e063800c817b02f400640cd822e0032040c0810019032e61c800c805f0b0c017406580ca3cd202cc0591e65019e2188066800b06a400240c3857a0c92027c04f05a903061d182d08043164401040bf89e6008205ac7390041025e04b8020813b12dc01040958e5e0082044c5030041009600680cd174202d40628cad011230b4414800d193e00945a995f112a2461c9308c5108aa361c04e8ca8811302d40628ba1016a32b404a8b532ebe02245bb8ba0812b003404a81ed024a3cf205cc0cd001902d60658079195a00445d08cb1016a2d4c05c85c10cb6182ca9e941518a2565461640b9816a2d4c65480b7ad66003205ac0cf195a0f7c6f880b3884a006a055c73b0041029e01085a50019024e049800c812b0f9c04a800c814b07b40064095995a3ecc012c0112d66009450c83ef185a10c465481252489022686b8c50804b00441e88024810b3bfc3248f0280f7377c26e84e51bb901be81b903509be3782021c50d004201bc03d80431bd101ee26e84e51bcd01be286806f0041016e2868021003201ec02d808509be37ac1628dc6810b3f3c835407b8a1a008400c807b010a13947e68042810b370c00c407b89ba138c8c2406fa0de37ac26f906a80d70b1476340659d960b14785405b9fa60b1483740599d920b14784405788420062019c50d0065014e2c68020809b0aac026401b80360032026c2df009a0b7c3a5874d0d561a8c3b5852519fe0daa026cab90019012e7a98f550f6a3c22021d06909c641ba011c121001900660068023003100b6058804c80470cd401640198032008c26385b911a614fc02189df07aa012c02985490fba1ce47fb803c80a7006401188d30b4e0032025c6e10bc617ec2678a2f22ad01262878020804700640068ab9001a00640118e2f0041007629c87df13bd00660068019010a033402491bf318a012a00cc0cd010a014c00c801d22f615944a18159010a014c00c8c8300b22d4c05e801d22f6015c03d8065037e016c035804d014d01ae0008095015605ac05c405bb1720a1c02540579a2e0b7c8af804d00ae264a02cc0850002006400e873b0e21014e042805300620164035803d0112008202cc08500a600c4025801d28ba01ba029c08500b6014c3fb87f50e720072029c0a505be02c468c8d1700b602140ac8749219a0bfc09489890f3a02ec02c804b0e56014c3904059835a070c02c86e51a71029602d80853172022204acde5057a376a044c04b28ba3fda02dc085004201248df805b00d501260108dbb0676012427298bb0699021608f80cd002d01266dd8001016a0122037c02100020124163806f318a36fa037c0010042012416398c5014a0cea02dc01d0e6e012c085811f0fae1282026c64b00f100d6006801d805a033400d801d022e00e4104806f1326016c016801b003a045c01c804d041201bc4c98ec31e06028c08d8b6b1e66418c082806d1e62021c010917b012a02140448b23006a02fa037c01b018e62da01cc0c31f310076016804d0036007401c8f9905be33fc15c81bb038647ac037403993c23fa4b98811f00950076016804d0036031c00e98b700710076104801b0e9e01bc00e804b10b2234a037c01b019a047c0e1804b0a92131c2f790e88073006c05e80cd01c6264c68b81ad03ea041c08f81c300de01e468c8d170fea1e8c01c404d803603347fb804d016e038c4c9801b1fee033405b8d17017a07d40dd8107023e070c037807910720b2a01cc1bf017602cc01c406f88b201bcad594592e8d02de3ee86d70d1101367cc82df19fe0ae40dd87dd0dae40c2016c11d02423ccc0848e2b023236b400d80af005a278c7618ab900025cc417382e11e723b643a087b30f0d00b600d811d023236b40848e2b009a0484799804b1e6a3fa455c84e524823b0c00082e704c200b40738f38816b0cec16380a589be3eda051cec304b63cd2044c095010a278427b8119020a046c08b806d0036418c8bd831b062e3ccc7618f9904122c8c2638f31006a2d8c5f28b531b0e2f8201ac0350daa38ac26c87cb0fba163c79c8f352a46151c6fe896b164a2d7c5ed8bd90cbe28346fa40879e663cc426e8f3480b7234c53b80851645008e02d802280d301a403fc00b038d01a60d58041035a401a032c0cd002e) (q (ReplayFast.packedGroup 6 0x7c01e4029813e01ec037402781be000a00ec01d1e05007e37190a0801b10940684009801a002400d400d801a02bc16d80b913bd00360578025003607e41738c108013007478940079eb2001c7648f33071a0dfc7ab883d1e49001e0048007003e10fc59a89e3001a14fc51c9640803f0b5c003400d9ea236bc0198f4a800f3c2400e82dd1e12007400f80091dea3d4c003826f05120a1476e8f5100621474792400780123bd43a180071e12007400f8215000a3ccc0068daf060e0c1479f8edd07fe0a8402888ed005e229c79281ff150e3d42003cf09003a007c10a8f331eaa0b74024808b150e0a241388f25000e3b74237834e8013013c784801d000a0b547a982d11d920024014852911ae23d401382ff00920102004c04f1e12007416a82d1003e00140138209009a0a9c17f82f705f638647aa804901163b7479f86f3004a012c19f8009072a03ca013c04f016208246778f3319e23c24006801d006e0b44764838d06e60e2c1bf8f571e363964792812f075e009c52e85cb12fd013e1738f55059e33bc67880550e9e02bc4ef91290df6013c8b740559ea648744f18f510f62041a020c01d000a0a9c025832080631f04a38401d803e010402c80311f32264c3a7853f003a0152018c0590082007c02e8e6705a602d401885f9013d0176020801f0342017417f809700190176024808b016a009202cc017003e0104a248f9913261d3c4ef877b016a1b8402ac09700b5010600f805500b201047cc89930e9e277c3bd872d00b9010602a801700aa0164a7a86e3008208a403282bb00f9019677984dd09be3bdc8018da680b33ccc02c82c905763d4ca7a8ef480ab01547998059059251247a9405580aa0194c5c806b059201f60439003003101ae9068f4d2006137c6d94065a89201567cc89930e9e14fc00e805480bb1b8402ac065010e1374035403581722f5a00fc01f0069012e001841f1e6500d6002801b0172264c4ef803d01f600d201dc66502261a4200fc041316e006a002c01f048200ec01c80052109012602591591e1e1f047b0400584822784002801f108e0172002c049000a021476b403b8076007c02a807d108e021602492d11d8101f601d805d800a4b1202ac03b000a4b1400f803b009200144238ed6809300140248ed504ae3ae2024c24b048a3af201dc01f04820972002c01f000a09049c34005800a0904053401d808e410a002c01f05ee001402489930526007401d955280930a9c002c00504823942002c2f7000a006c00ec01f13260074006403b854e06b44e586d71325001612080b1003e0bdc37f82072aa6017453f82f9006e28bc013800500aa028404a89ca803f090401d801f05be264c03e401f803e00ec04298e7048201240534085849e090c765404980920b5203ec2a700a9012601d8b8b003e028c03e8241196a0c5c18c82c505ee0be406e80251d92389466c8ecf05ea151c0248a7f009e0ed2024c7312682034201dc03b04820b44053403b848240f40348038803f01f41208f031e16337c66e801f29aa3b541248ebd13d600ec78886c5010a62cc475878f12c61a94786808f1dd201243a183fb054223c444f87670ec636dc387838f017e022472787892245023e7888f03054e398c1c78e4e810b01f4785801f29aa3b541248ebd13d60212024cf03000629841ff83a91e09007e66e8cdf00fa0904047801f0756449447580f50ce218a45988048803f007c7278f0306ea3bfa047c01f1c9e0d0c781401f80fa090400f8b8b030a03d4120807d003e3af478183ab31b1007e781903d011e0eac1d88eff1e0a432c00f408facea1a8447591252aa203d45988189009101f603e8f0b1e0209a40478da880fb0904b6e89e100f9023eb6e8241011e01f4c5982dc811f5b7401d82411e063c04b1483831e2101f612080a900fa099412787bf125e3b5c055830506060be4714926d01863bb203ec08f01525b747938263049636c476f805d019e08fc01d82c901560c0c17c8f4100fa3bdc1ff83c1077e1af472f8002819f1c14055c0dd011502a679482651eb5022e4db808a814f00e400d408f9e42099479a408b8fea009203ec4010826000a02ac0c11bee264c00d401f87fa000e00d8003019a0432001c01b021a006c05c80030482038c01c8df7002d000e5dc80110232023c04180030cd2007c038400397720464041808f0022000c02a8071945e03340e3405597720464047801101c20fb4410807102d251440a5815f025e345200fc0bd17ed000e5dc8055189a01c400f86150cb21a0c4ae89150cd219ac03e808b02d202a4c0480030839022e5dc8055189a01c400f86150cb21a0c4aa928112a61c6c334866b00fa5894045407d97720154626801f00e201f492f80d88117032c5bf944516f9015602f80250222032c0388055019e2e1462383df0236280a00fc01f189a018633280d7014d007e04b810d003e01840558117011503860308c12819f03146294067a2a20092030c05500c2017c0334061819e0184033805480c30724012839500e2199406280f30222035c053932f01d603e403080e129a601f2084c073135a16043878955124e4a04bce90fa815702ac1f6822f012e0a6a053c113014d01c60848b38801f01c4ad981470cd2049c00740ed81da00842b44003800607240674003970a046c012800322a9) (ReplayFast.packedGroup 5 0x1c4014801d02b602941f78103249e006c81e898480e301c400c89b5002300fc0148011016d01c6038867d003200a4650801f014a04542b6800880e3009c0248019005210c40a98087007e182c33686348097006c011805f009646e2012c01b01ba017c02d9114800b0094002406d800a02e404f406982120012016c02d0009019e70f800480bf02e4044800480b7001405c807880b31264002405794d2001202ad7c30009014605c80ba809f2724002404da3fe0012024c31b0009011e3c08004808b1d7c00240418172325a01fc0b9193100f62be8004807315fc00240338b020012015c0b914b100a605c8b44803f00cc002401d8172309200cc0b9172d005e05c8c9c80273e7c034400b81720322002c0130036041c002803f0015004e002801b01ba0062005c4250039001600d8107000a002c01480168017017c00980cb0016041c01e805501fd001601f810f01ba041c01f8005012e02e40ae802b0191004e05c8107009200fc05b801b017a031c01c804100da02b404080dd01a6007c53c8071003a013c31f8567001a004c30680c88083041c02480b7098e512401e804700a2016a00fc107007a037400f40178172005a01cc0b90036005e083803f002d002e005803f0081002e00d800b020e00fc002822f009a0fb439980451fde17a2005c107009200fc00d80c70072019c041800b00e100e601f80390035001600280628073041c01c803700fd012e05c8f3d1e260aec1648efd29ea3d92024c0b907aa006a020c011082a480404080bd14f100ae2bd8006805302e4a7a802b3172014402080288033109400c4043814a023201fc0570172035c05280cb0092033401b801b003210940ae80c900ea024432e949b0216184c0a7895501fe4a04033808f245a03ec02183e100e626a401f813d013a004a024c04b0092041c05c80e500360ed404540578172035c05280cb019a006c00c80570136024403a80c92be219744a89249230e01dc9c8810501d100e601c8059012a264a012c6750cf200ca00fc01f0049027e3d785aa800703dc001405f80be009201fc03f0049026e1fd809a805b1ebc016403d807a0092015c02b0049011e0238024812b0fec0604093a526000a047c929000502263d789de810f17640014085ab56000a03ecc59000501ee1fd80f080f31ebc077406fa416000a035d1f700050196944800280bb2c84001405987f637da02ac88d004901463f18024809f1f2c012404d8e6e0092025c79d0049012638e802480871ca401240418fba009201bc1ad000500ce3d7807880631144001402f87f6040200fc0932006007a014c01900860aec014401f8ff6))) (q (ReplayFast.packedGroup 4 0x264c002802d00a2004a005c003001a00e40038009103a19f40054009801201da006c0030022016c000867d001e007c0338953125a00e432e852b0a2a2074042800c802319f40078027003d003e00d80030cfa00e403780148017021403640098032029400180cb10d6002c42e800901220cac03d8593001e007c0ae81330cba00e43058999004a206420a80e88017002c00c806b00ea00642c9803710d6007c00880030032164c0ae8039002d006600480908017002400585930121005e08a80e88023056c01883ef0126509c96f807d0d5e0d2a005c009001621ac00b400b800600e402140098006002401c8010801321ac004800b002f006c00ac0e500be016c00f911480230574005c0d70013032c0058061001221ac00f804a801321ac00f80088017000c30a800b00ea0cac068814f00aa013402780e9126624d440a89271342016402b806307da031c05e805c801721ac008800b003e0084004401181ce000c01e886b003e012c003400b80a600ea001c00b019600640018011002e164c0144011829e2ddc01b80110cca035c00d81c701fa012400a4011802e000e00880190006328421a819d1a5e47f400e89a310e21dfc023804101b603b40348033006a026406a8064800700ac5bb8d87007e01c4001801c80e302ccbaf40118022) (q (ReplayFast.packedGroup 1 0xa002c4250036001402f805b005e0002002c005001203140ae4005800a017c0138008800b000c005800d0cfa00e400380210036012c01181a10d6e) (ReplayFast.packedGroup 0 0xd800300be00140004003808a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38636 : (runProg 6 (evenMask 217) (s38636,get4 s38636 0) p38636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2924 113),Z7542,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4356,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1471,(R (R Z5492 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2238 107),(R Z6850 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z172,Z3255,(R Z7684 u64 64),Z172⟩,⟨Z1027,(R Z4740 u8 8),Z1027,Z1027⟩,⟨Z1658,Z5797,Z1658,Z1658⟩,⟨(R Z2457 u16 16),Z7234,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u87 Z346 87),Z3575,(R Z7814 u64 64),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),(R Z4884 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1880,Z6302,Z1880,Z1880⟩,⟨(R u113 Z2612 113),(R Z7333 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z602,Z3821,Z602,Z602⟩,⟨(R u26 Z1319 26),Z5263,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2066,(R Z6586 u94 94),Z2066,Z2066⟩,⟨Z2795,(R Z7414 u94 94),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 (R u107 Z3035 107) 124),(R Z7597 u94 94),(R u65 Z30 65)⟩,⟨(R Z934 u90 90),Z4514,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1521,(R (R Z5678 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6877 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z191,Z3319,Z7719,Z191⟩,⟨(R Z1064 u23 23),(R Z4783 u8 8),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5837 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7257 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3641,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1223 u23 23),Z4940,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1939,Z6350,Z1939,Z1939⟩,⟨Z2661,(R (R Z7353 u16 16) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u45 Z631 45),Z3884,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1381,(R (R Z5308 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2091,Z6742,Z2091,Z2091⟩,⟨(R u87 Z2822 87),(R Z7435 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u124 Z3093 124),Z7628,(R u70 (R u65 Z67 65) 70)⟩,⟨Z989,Z4586,Z989,Z989⟩,⟨(R u87 Z1600 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2316 109),(R Z7141 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3432,Z7752,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1102,(R Z4809 u8 8),Z1102,Z1102⟩,⟨Z1779,(R Z6026 u64 64),Z1779,Z1779⟩,⟨Z2522,(R Z7297 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z489,Z3708,Z489,Z489⟩,⟨Z1240,Z5020,Z1240,Z1240⟩,⟨(R u70 Z1989 70),Z6442,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u49 Z2682 49),(R Z7372 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z710 78),Z4060,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1401,Z5376,Z1401,Z1401⟩,⟨Z2155,Z6785,Z2155,Z2155⟩,⟨Z2856,(R Z7459 u94 94),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3145 109),(R (R Z7659 u64 64) u94 94),(R u65 Z125 65)⟩,⟨Z1005,(R (R Z4668 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1617,Z5763,Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3500,(R Z7783 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1175 87),(R Z4863 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1852,(R Z6254 u16 16),Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z7316 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3767,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1301 u90 90),Z5203,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2035,Z6526,Z2035,Z2035⟩,⟨(R Z2755 u62 62),(R Z7392 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u78 Z804 78),Z4220,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u26 Z1427 26),Z5404,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2221 43),Z6813,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R Z7485 u64 64),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2942,(R Z7563 u64 64),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4364 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1505,(R (R Z5504 u62 62) u126 126),Z1505,Z1505⟩,⟨Z2242,(R (R Z6855 u64 64) u94 94),Z2242,Z2242⟩⟩,⟨⟨Z176,Z3262,Z7690,Z176⟩,⟨Z1031,(R Z4745 u8 8),Z1031,Z1031⟩,⟨Z1668,(R (R Z5805 u62 62) u126 126),Z1668,Z1668⟩,⟨Z2479,(R Z7239 u94 94),Z2479,Z2479⟩⟩,⟨⟨(R u70 Z382 70),Z3595,Z7828,(R u70 Z382 70)⟩,⟨(R u87 Z1195 87),(R Z4894 u8 8),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1884,Z6312,Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z7337 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z607,Z3830,Z607,Z607⟩,⟨(R u26 Z1323 26),Z5270,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2077,(R (R Z6598 u64 64) u94 94),Z2077,Z2077⟩,⟨(R Z2809 u23 23),Z7419,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3044 107),(R Z7601 u94 94),Z35⟩,⟨(R Z959 u23 23),Z4540,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1572,(R (R Z5700 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7058 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3325,(R Z7732 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1071 87),(R Z4790 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1742,(R (R Z5858 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z404,Z3656,Z404,Z404⟩,⟨(R Z1227 u8 8),Z4947,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z1965 u6 6),Z6384,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2665 124),(R Z7358 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3926,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1387,Z5353,Z1387,Z1387⟩,⟨Z2095,(R Z6767 u16 16),Z2095,Z2095⟩,⟨(R u87 Z2832 87),(R Z7444 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3097 124),Z7637,(R u65 Z71 65)⟩,⟨Z993,Z4600,Z993,Z993⟩,⟨Z1604,Z5737,Z1604,Z1604⟩,⟨(R u109 Z2321 109),(R Z7173 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u70 Z285 70),Z3437,Z7759,(R u70 Z285 70)⟩,⟨Z1110,(R Z4844 u8 8),Z1110,Z1110⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z7301 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3718,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1245,Z5043,Z1245,Z1245⟩,⟨Z2012,(R Z6460 u94 94),Z2012,Z2012⟩,⟨(R u113 Z2708 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,⟨Z1409,Z5381,Z1409,Z1409⟩,⟨Z2178,Z6789,Z2178,Z2178⟩,⟨Z2867,Z7466,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3153 u126 126),Z7667,(R u65 Z130 65)⟩,⟨Z1009,Z4692,Z1009,Z1009⟩,⟨Z1626,Z5770,Z1626,Z1626⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7193 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z326 u23 23),Z3517,(R Z7788 u94 94),(R Z326 u23 23)⟩,⟨(R u87 Z1179 87),(R Z4868 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1859,(R Z6262 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z7320 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z565,Z3793,Z565,Z565⟩,⟨Z1306,Z5217,Z1306,Z1306⟩,⟨Z2047,Z6540,Z2047,Z2047⟩,⟨Z2763,(R (R Z7397 u16 16) u64 64),Z2763,Z2763⟩⟩,⟨⟨Z808,(R (R Z4246 u62 62) u126 126),Z808,Z808⟩,⟨(R u124 Z1446 124),Z5411,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2225 43),Z6823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2883,Z7502,Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2986 124),Z7576,(R u65 Z22 65)⟩,⟨(R u26 Z901 26),Z4476,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1510,Z5658,Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R Z6862 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z182,(R u124 Z3297 124),(R Z7697 u94 94),Z182⟩,⟨Z1035,(R Z4750 u8 8),Z1035,Z1035⟩,⟨(R Z1672 u94 94),(R (R Z5816 u62 62) u126 126),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2483,(R Z7247 u64 64),Z2483,Z2483⟩⟩,⟨⟨Z386,Z3616,(R Z7836 u64 64),Z386⟩,⟨(R u87 Z1199 87),(R Z4900 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1888,Z6320,Z1888,Z1888⟩,⟨(R Z2649 u60 60),(R Z7341 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z611,Z3861,Z611,Z611⟩,⟨(R u26 Z1327 26),Z5276,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2082,Z6610,Z2082,Z2082⟩,⟨(R Z2813 u23 23),Z7426,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3082 124),Z7608,(R u1 Z43 1)⟩,⟨(R u87 Z968 87),Z4552,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1578,Z5709,Z1578,Z1578⟩,⟨(R u45 Z2307 45),(R Z7073 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3352,(R Z7737 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1082 87),(R Z4794 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1756,(R (R Z5871 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z7282 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1231 87),Z4997,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u70 Z1976 70),Z6406,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2669 124),(R (R Z7363 u16 16) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4008 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1391,Z5362,Z1391,Z1391⟩,⟨Z2099,(R Z6774 u16 16),Z2099,Z2099⟩,⟨Z2841,Z7451,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3101 124),Z7648,(R u1 Z91 1)⟩,⟨Z997,(R (R Z4616 u62 62) u126 126),Z997,Z997⟩,⟨(R u87 Z1609 87),(R (R Z5748 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2325 109),(R Z7177 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3465,(R Z7772 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1127 70),(R Z4850 u8 8),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1827 107),(R Z6200 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z7305 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3758,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨Z2020,Z6476,Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R Z7383 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4114 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1413,(R (R Z5388 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2202,Z6798,Z2202,Z2202⟩,⟨Z2871,(R Z7473 u64 64),Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z156,(R Z3235 u64 64),Z7674,Z156⟩,⟨Z1019,Z4708,Z1019,Z1019⟩,⟨(R Z1646 u16 16),(R (R Z5781 u62 62) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7201 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u87 Z332 87),Z3525,(R Z7792 u94 94),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),(R Z4872 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1869,(R Z6272 u16 16),Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7324 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3800,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1311 26),Z5249,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2051,Z6556,Z2051,Z2051⟩,⟨Z2776,(R Z7402 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z816 78),Z4276,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1456,(R (R Z5462 u62 62) u126 126),Z1456,Z1456⟩,⟨(R u107 Z2229 107),Z6829,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2887,(R Z7513 u94 94),Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u43 Z3018 43),(R Z7588 u94 94),(R u65 Z26 65)⟩,⟨(R Z930 u90 90),(R (R Z4506 u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1516 u94 94),Z5667,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2270 107),Z6871,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z187,(R u124 Z3309 124),(R (R Z7704 u64 64) u94 94),Z187⟩,⟨Z1039,(R Z4775 u8 8),Z1039,Z1039⟩,⟨Z1676,(R (R Z5826 u62 62) u126 126),Z1676,Z1676⟩,⟨(R u49 Z2490 49),Z7251,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3632,Z7843,(R u70 Z391 70)⟩,⟨Z1214,Z4928,Z1214,Z1214⟩,⟨(R u109 Z1918 109),Z6336,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u60 60),(R Z7345 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z615,Z3880,Z615,Z615⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨Z2086,Z6658,Z2086,Z2086⟩,⟨Z2818,Z7430,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3089 124),Z7619,(R u65 Z63 65)⟩,⟨(R u87 Z980 87),Z4572,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1585,Z5713,Z1585,Z1585⟩,⟨(R u45 Z2311 45),Z7103,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3382,Z7742,(R u65 Z237 65)⟩,⟨Z1096,(R Z4804 u8 8),Z1096,Z1096⟩,⟨Z1772,Z5984,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7293 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3691,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u87 Z1235 87),(R (R Z5010 u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u70 Z1985 70),Z6422,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2673,(R (R Z7367 u16 16) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1397,(R (R Z5371 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6780,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7455 u94 94),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3105,(R Z7654 u94 94),(R u65 Z115 65)⟩,⟨Z1001,(R (R Z4642 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u87 Z1613 87),Z5756,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,(R Z7182 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R u70 Z296 70),Z3491,(R Z7777 u94 94),(R u70 Z296 70)⟩,⟨Z1134,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1134,Z1134⟩,⟨Z1837,(R Z6234 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3762,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1292,Z5197,Z1292,Z1292⟩,⟨Z2026,(R Z6490 u64 64),Z2026,Z2026⟩,⟨(R u113 Z2726 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z773,Z4208,Z773,Z773⟩,⟨Z1418,Z5397,Z1418,Z1418⟩,⟨Z2206,(R Z6805 u64 64),Z2206,Z2206⟩,⟨Z2875,Z7479,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3241,Z7679,(R Z164 u8 8)⟩,⟨Z1023,(R (R Z4730 u62 62) u126 126),Z1023,Z1023⟩,⟨(R (R Z1650 u16 16) u64 64),Z5789,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7227,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3550,Z7804,(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),(R Z4878 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1876,(R Z6282 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R Z7328 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z594,Z3816,Z594,Z594⟩,⟨(R u26 Z1315 26),Z5258,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2057,(R Z6574 u94 94),Z2057,Z2057⟩,⟨(R Z2784 u126 126),Z7407,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z820,(R (R Z4306 u62 62) u126 126),Z820,Z820⟩,⟨(R Z1460 u90 90),(R (R Z5479 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2234 107),Z6843,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2891,(R Z7531 u94 94),Z2891,Z2891⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2928 113),(R Z7545 u64 64),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4361 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1477,(R (R Z5497 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6851 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z173,Z3258,(R Z7687 u64 64),Z173⟩,⟨Z1028,(R Z4741 u8 8),Z1028,Z1028⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u64 64),Z7236,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z348,Z3578,(R Z7816 u64 64),Z348⟩,⟨(R u87 Z1192 87),(R Z4885 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1881,Z6304,Z1881,Z1881⟩,⟨(R u113 Z2613 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z603,Z3825,Z603,Z603⟩,⟨(R u26 Z1320 26),Z5264,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2072 u8 8),(R Z6588 u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2801,Z7415,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3037 107),(R Z7598 u94 94),(R u65 Z31 65)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨(R u26 Z1524 26),Z5680,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2275 107),(R Z6880 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z192,Z3320,Z7720,Z192⟩,⟨(R Z1065 u23 23),(R Z4787 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5843,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7260 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z397,Z3652,Z397,Z397⟩,⟨(R (R Z1224 u8 8) u23 23),Z4942,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z1943,Z6356,Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R Z7354 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u45 Z633 45),Z3885,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1382,Z5309,Z1382,Z1382⟩,⟨Z2092,Z6758,Z2092,Z2092⟩,⟨(R u87 Z2823 87),Z7436,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u124 Z3094 124),(R Z7629 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4588,Z990,Z990⟩,⟨Z1601,Z5724,Z1601,Z1601⟩,⟨(R u109 Z2317 109),(R (R Z7144 u64 64) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3433,Z7754,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1104,(R (R (R Z4811 u8 8) u62 62) u126 126),Z1104,Z1104⟩,⟨Z1780,(R Z6028 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3712,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1242,(R (R Z5027 u62 62) u126 126),Z1242,Z1242⟩,⟨Z1990,(R Z6446 u64 64),Z1990,Z1990⟩,⟨(R u49 Z2688 49),(R Z7373 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4064,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1404,Z5377,Z1404,Z1404⟩,⟨Z2175,Z6786,Z2175,Z2175⟩,⟨Z2859,(R (R Z7460 u64 64) u94 94),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3147 109),Z7661,(R u65 Z126 65)⟩,⟨Z1006,Z4676,Z1006,Z1006⟩,⟨(R u87 Z1618 87),Z5764,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2357 109),Z7190,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3501,(R Z7784 u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1176 87),(R Z4864 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1853,(R Z6256 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z7317 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3769,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1302 u90 90),Z5204,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2043,Z6528,Z2043,Z2043⟩,⟨(R Z2756 u62 62),(R Z7393 u16 16),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u78 Z805 78),Z4224,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1430,(R (R Z5406 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2222 43),Z6814,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2880,(R Z7487 u64 64),Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2946,Z7568,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,(R (R Z5508 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z6857,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z177,Z3263,Z7693,Z177⟩,⟨Z1032,(R Z4746 u8 8),Z1032,Z1032⟩,⟨Z1669,Z5807,Z1669,Z1669⟩,⟨Z2480,Z7240,Z2480,Z2480⟩⟩,⟨⟨(R u70 Z383 70),Z3599,(R Z7829 u64 64),(R u70 Z383 70)⟩,⟨(R u87 Z1196 87),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1885,(R Z6314 u94 94),Z1885,Z1885⟩,⟨Z2626,(R Z7338 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z608,Z3831,Z608,Z608⟩,⟨(R u26 Z1324 26),Z5272,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2078,(R (R Z6599 u64 64) u94 94),Z2078,Z2078⟩,⟨(R Z2810 u23 23),(R Z7422 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3045 107),(R Z7602 u94 94),(R u1 Z37 1)⟩,⟨Z960,(R (R Z4546 u62 62) u126 126),Z960,Z960⟩,⟨Z1573,Z5701,Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R (R Z7059 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3328,(R Z7733 u94 94),(R u1 Z207 1)⟩,⟨(R u87 Z1072 87),(R Z4791 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1743,(R (R Z5862 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u113 Z2511 113),Z7270,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨(R u87 Z1228 87),(R (R Z4950 u62 62) u126 126),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z1967 u6 6),(R Z6400 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2666,(R Z7360 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z3984 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1388,Z5354,Z1388,Z1388⟩,⟨Z2096,(R Z6769 u16 16),Z2096,Z2096⟩,⟨(R u87 Z2833 87),Z7447,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3098 124),(R Z7643 u94 94),Z88⟩,⟨Z994,Z4604,Z994,Z994⟩,⟨(R u87 Z1606 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),(R Z7174 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3439,(R Z7762 u64 64),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1113,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1113,Z1113⟩,⟨(R u107 Z1815 107),Z6186,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z7302 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3719,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1246,(R (R Z5045 u62 62) u126 126),Z1246,Z1246⟩,⟨Z2015,Z6462,Z2015,Z2015⟩,⟨(R u113 Z2712 113),(R Z7377 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4088,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1410,Z5382,Z1410,Z1410⟩,⟨Z2197,(R Z6792 u64 64),Z2197,Z2197⟩,⟨Z2868,(R Z7467 u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z139,Z3211,Z7668,Z139⟩,⟨Z1016,Z4696,Z1016,Z1016⟩,⟨Z1627,(R (R Z5772 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7194,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z328,Z3519,(R Z7789 u94 94),Z328⟩,⟨(R u87 Z1180 87),(R Z4869 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1862,(R Z6264 u16 16),Z1862,Z1862⟩,⟨Z2574,(R Z7321 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z579,Z3794,Z579,Z579⟩,⟨(R u26 Z1308 26),(R (R Z5220 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2048,Z6542,Z2048,Z2048⟩,⟨Z2764,Z7398,Z2764,Z2764⟩⟩,⟨⟨Z811,(R (R Z4248 u62 62) u126 126),Z811,Z811⟩,⟨Z1447,(R (R Z5413 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2226 107),Z6824,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2884,(R Z7503 u94 94),Z2884,Z2884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2997 u90 90) u126 126),(R Z7577 u64 64),(R u65 Z23 65)⟩,⟨Z906,Z4480,Z906,Z906⟩,⟨(R Z1513 u94 94),(R (R Z5661 u62 62) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2249 43),Z6863,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z184,Z3298,(R Z7700 u94 94),Z184⟩,⟨Z1036,(R Z4768 u8 8),Z1036,Z1036⟩,⟨(R Z1673 u94 94),Z5818,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2484,(R Z7248 u94 94),Z2484,Z2484⟩⟩,⟨⟨Z388,Z3618,Z7837,Z388⟩,⟨(R u87 Z1200 87),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1889,Z6328,Z1889,Z1889⟩,⟨(R Z2650 u60 60),(R (R Z7342 u16 16) u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,⟨(R u26 Z1330 26),Z5279,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2083,Z6612,Z2083,Z2083⟩,⟨Z2815,Z7427,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3083 124),Z7612,(R u1 Z44 1)⟩,⟨(R u87 Z969 87),Z4556,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1579,Z5710,Z1579,Z1579⟩,⟨(R u45 Z2308 45),Z7078,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3353,(R Z7738 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1083 87),(R Z4795 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1768,Z5972,Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z7286 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3683,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1232 87),(R (R Z5000 u62 62) u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u70 Z1979 70),Z6410,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2670,(R (R Z7364 u16 16) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u109 Z660 109),(R Z4012 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1392,Z5363,Z1392,Z1392⟩,⟨Z2100,(R Z6775 u16 16),Z2100,Z2100⟩,⟨Z2843,(R Z7452 u64 64),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3102 124),(R Z7651 u64 64),(R u1 Z92 1)⟩,⟨Z998,Z4620,Z998,Z998⟩,⟨Z1610,(R (R Z5752 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R Z7178 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3467,(R Z7774 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1128,(R Z4852 u8 8),Z1128,Z1128⟩,⟨(R u107 Z1828 107),Z6212,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3759,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1255 26),(R (R Z5052 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2021,Z6478,Z2021,Z2021⟩,⟨(R u113 Z2719 113),(R Z7384 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z756,(R (R Z4116 u62 62) u126 126),Z756,Z756⟩,⟨(R u26 Z1414 26),Z5389,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,⟨Z2872,Z7474,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z161,(R Z3236 u64 64),Z7675,Z161⟩,⟨Z1020,(R (R Z4714 u62 62) u126 126),Z1020,Z1020⟩,⟨(R Z1647 u64 64),Z5782,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7215,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3545,(R (R Z7793 u64 64) u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1184 87),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1870,(R Z6274 u16 16),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z7325 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3810,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1312 26),Z5253,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2052,Z6562,Z2052,Z2052⟩,⟨(R Z2781 u126 126),Z7403,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z817 78),Z4280,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u124 Z1457 124),(R (R Z5471 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2230 107),Z6833,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2888,(R Z7522 u94 94),Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 (R u107 Z3028 107) 124),Z7589,(R u65 Z27 65)⟩,⟨(R Z931 u90 90),(R (R Z4508 u62 62) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1517 u94 94),(R (R Z5670 u62 62) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6872,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z188,Z3310,Z7708,Z188⟩,⟨Z1040,(R Z4779 u8 8),Z1040,Z1040⟩,⟨(R Z1677 u94 94),Z5828,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2491 49),Z7253,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3633,(R Z7845 u64 64),(R u70 Z392 70)⟩,⟨Z1216,Z4932,Z1216,Z1216⟩,⟨(R u109 Z1924 109),Z6344,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u60 60),(R Z7347 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,⟨Z1365,(R (R Z5301 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2087,Z6668,Z2087,Z2087⟩,⟨Z2819,Z7432,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3090 124),(R Z7622 u64 64),(R u65 Z64 65)⟩,⟨(R u87 Z981 87),Z4576,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1588,(R (R Z5715 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2313 109),(R Z7128 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3384,Z7743,(R u65 Z239 65)⟩,⟨Z1097,(R Z4805 u8 8),Z1097,Z1097⟩,⟨Z1774,Z5992,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z7294 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3694,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1236 87),Z5011,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1986,Z6430,Z1986,Z1986⟩,⟨(R u124 Z2674 124),(R (R Z7368 u16 16) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1398,Z5372,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6781,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7456 u94 94),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 Z3117 45),(R Z7655 u94 94),(R u65 Z116 65)⟩,⟨Z1002,(R (R Z4644 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1614,Z5757,Z1614,Z1614⟩,⟨(R u45 Z2330 45),(R Z7183 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3495,(R Z7778 u94 94),Z300⟩,⟨(R u70 Z1137 70),(R Z4859 u8 8),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1841,(R Z6236 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z7312 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3763,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1293,Z5198,Z1293,Z1293⟩,⟨Z2028,(R Z6492 u64 64),Z2028,Z2028⟩,⟨Z2731,(R Z7388 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z774,Z4210,Z774,Z774⟩,⟨Z1419,Z5398,Z1419,Z1419⟩,⟨(R u43 Z2212 43),(R Z6809 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2876,(R Z7482 u64 64),Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z165,Z3246,(R Z7681 u64 64),Z165⟩,⟨Z1024,(R (R Z4732 u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R Z1651 u16 16) u64 64),Z5791,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7228,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3569,Z7805,(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),(R Z4879 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1877,Z6296,Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R Z7330 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,⟨(R u26 Z1316 26),Z5259,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2060,(R Z6580 u94 94),Z2060,Z2060⟩,⟨(R Z2785 u126 126),(R Z7410 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z828,(R (R Z4308 u62 62) u126 126),Z828,Z828⟩,⟨Z1466,Z5484,Z1466,Z1466⟩,⟨(R u107 Z2235 107),Z6844,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2892,(R Z7534 u94 94),Z2892,Z2892⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2934 113),Z7552,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4362 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1489,(R (R Z5501 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R Z6852 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z174,Z3260,(R Z7688 u94 94),Z174⟩,⟨Z1029,(R Z4742 u8 8),Z1029,Z1029⟩,⟨Z1660,(R (R Z5800 u62 62) u126 126),Z1660,Z1660⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7237 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u70 Z380 70),Z3589,(R Z7817 u64 64),(R u70 Z380 70)⟩,⟨(R u87 Z1193 87),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1882,Z6308,Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R Z7335 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z605,Z3826,Z605,Z605⟩,⟨(R u26 Z1321 26),(R (R Z5266 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2074 u8 8),(R Z6594 u94 94),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2804,Z7417,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3041 107),(R Z7599 u94 94),(R u65 Z32 65)⟩,⟨(R Z957 u23 23),Z4520,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u26 Z1530 26),(R (R Z5685 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7053 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z193,Z3321,(R Z7722 u64 64),Z193⟩,⟨(R Z1068 u23 23),(R Z4788 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5845 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7261 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z398,Z3653,Z398,Z398⟩,⟨(R (R Z1225 u8 8) u23 23),Z4945,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z1955,Z6364,Z1955,Z1955⟩,⟨(R u124 Z2663 124),(R Z7356 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u45 Z634 45),Z3886,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1383,(R (R Z5312 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2093,(R Z6764 u16 16),Z2093,Z2093⟩,⟨(R u87 Z2828 87),Z7442,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3095 124),Z7633,(R u65 Z69 65)⟩,⟨Z991,Z4592,Z991,Z991⟩,⟨Z1602,(R (R Z5730 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u109 Z2319 109),Z7148,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u70 Z283 70),Z3434,Z7755,(R u70 Z283 70)⟩,⟨Z1106,(R Z4838 u8 8),Z1106,Z1106⟩,⟨Z1781,Z6102,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z7299 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3713,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1243,(R (R Z5034 u62 62) u126 126),Z1243,Z1243⟩,⟨Z1996,Z6456,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7374 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4076,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1407,Z5378,Z1407,Z1407⟩,⟨Z2176,Z6787,Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z7463,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3150 109),Z7663,(R u65 Z127 65)⟩,⟨Z1007,Z4680,Z1007,Z1007⟩,⟨Z1621,(R (R Z5766 u62 62) u126 126),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7191,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3505,(R (R Z7786 u64 64) u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1177 87),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1856,(R (R Z6258 u16 16) u94 94),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z7318 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3773,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1304 u90 90),(R (R Z5206 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2044,(R Z6532 u64 64),Z2044,Z2044⟩,⟨Z2757,(R (R Z7394 u16 16) u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z806 78),Z4236,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1444,Z5408,Z1444,Z1444⟩,⟨(R u43 Z2223 43),(R Z6820 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2881,(R Z7488 u64 64),Z2881,Z2881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u26 Z2956 26),(R Z7569 u94 94),(R u65 Z20 65)⟩,⟨Z883,Z4472,Z883,Z883⟩,⟨Z1507,Z5653,Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z6858,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z178,(R u124 Z3295 124),Z7695,Z178⟩,⟨Z1033,(R Z4747 u8 8),Z1033,Z1033⟩,⟨Z1670,(R (R Z5809 u62 62) u126 126),Z1670,Z1670⟩,⟨Z2481,Z7244,Z2481,Z2481⟩⟩,⟨⟨Z384,Z3613,Z7833,Z384⟩,⟨(R u87 Z1197 87),(R Z4897 u8 8),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1886,(R Z6316 u94 94),Z1886,Z1886⟩,⟨Z2628,(R Z7339 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,⟨(R u26 Z1325 26),Z5273,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2080,(R (R Z6600 u64 64) u94 94),Z2080,Z2080⟩,⟨(R Z2811 u23 23),Z7424,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3079 124),(R Z7603 u94 94),(R u1 Z38 1)⟩,⟨(R Z962 u23 23),(R (R Z4548 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1575,(R (R Z5703 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z7064 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3339,(R Z7735 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1076,(R Z4792 u8 8),Z1076,Z1076⟩,⟨Z1754,(R (R Z5864 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z7271 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1229 87),(R (R Z4964 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u70 Z1973 70),Z6402,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2667,(R (R Z7361 u16 16) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4004 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1389,Z5356,Z1389,Z1389⟩,⟨Z2097,(R (R Z6770 u16 16) u94 94),Z2097,Z2097⟩,⟨Z2834,Z7448,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3099 124),Z7646,(R u1 Z89 1)⟩,⟨Z995,Z4608,Z995,Z995⟩,⟨(R u87 Z1607 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2323 109),(R Z7175 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3460,Z7764,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1122,(R Z4848 u8 8),Z1122,Z1122⟩,⟨(R u107 Z1818 107),Z6196,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z7303 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z512,Z3721,Z512,Z512⟩,⟨Z1247,Z5046,Z1247,Z1247⟩,⟨Z2017,Z6466,Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z7379 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4104,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1411,Z5384,Z1411,Z1411⟩,⟨Z2198,Z6794,Z2198,Z2198⟩,⟨Z2869,Z7468,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z141,(R Z3232 u64 64),Z7669,Z141⟩,⟨Z1017,(R (R Z4702 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1630,Z5773,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7198,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3521,(R (R Z7790 u64 64) u94 94),(R u87 Z329 87)⟩,⟨(R u87 Z1181 87),(R Z4870 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1866,(R Z6266 u16 16),Z1866,Z1866⟩,⟨Z2575,(R Z7322 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z586 u16 16),Z3795,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1309 26),Z5247,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2049,Z6548,Z2049,Z2049⟩,⟨Z2772,Z7399,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z814 78),Z4250,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u124 Z1448 124),(R (R Z5417 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2227 107),Z6825,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,Z7507,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2999,(R Z7579 u94 94),(R u65 Z24 65)⟩,⟨Z921,Z4484,Z921,Z921⟩,⟨(R Z1514 u94 94),Z5662,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2251 43),Z6869,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z185,(R u124 Z3307 124),(R Z7701 u94 94),Z185⟩,⟨Z1037,(R Z4773 u8 8),Z1037,Z1037⟩,⟨(R Z1674 u94 94),Z5819,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2485,Z7249,Z2485,Z2485⟩⟩,⟨⟨Z389,Z3619,(R Z7839 u64 64),Z389⟩,⟨Z1201,Z4926,Z1201,Z1201⟩,⟨(R u45 Z1892 45),Z6332,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R Z7343 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,⟨Z1360,(R (R Z5283 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2084,Z6622,Z2084,Z2084⟩,⟨Z2816,Z7428,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3085 124),Z7613,(R u1 Z45 1)⟩,⟨Z970,Z4560,Z970,Z970⟩,⟨Z1582,Z5711,Z1582,Z1582⟩,⟨(R u45 Z2309 45),(R Z7081 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3357,(R Z7739 u94 94),(R u65 Z232 65)⟩,⟨Z1093,(R (R (R Z4797 u8 8) u62 62) u126 126),Z1093,Z1093⟩,⟨Z1769,Z5976,Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z7288,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z455,Z3684,Z455,Z455⟩,⟨(R u87 Z1233 87),Z5002,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u70 Z1982 70),(R Z6414 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u124 Z2671 124),(R (R Z7365 u16 16) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4032 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1394,Z5364,Z1394,Z1394⟩,⟨Z2101,(R (R Z6778 u16 16) u64 64),Z2101,Z2101⟩,⟨Z2844,(R Z7453 u94 94),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3103 124),(R Z7652 u94 94),(R u1 Z100 1)⟩,⟨Z999,Z4624,Z999,Z999⟩,⟨Z1611,Z5753,Z1611,Z1611⟩,⟨(R u109 Z2327 109),(R (R Z7179 u16 16) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 Z292 70),Z3488,(R (R Z7775 u64 64) u94 94),(R u70 Z292 70)⟩,⟨(R u70 Z1131 70),(R Z4854 u8 8),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1830 107),Z6214,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),(R Z7308 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3760,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1258 26),(R (R Z5056 u62 62) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2023,Z6480,Z2023,Z2023⟩,⟨(R u113 Z2720 113),(R Z7385 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z758,Z4120,Z758,Z758⟩,⟨(R u26 Z1415 26),Z5393,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,⟨Z2873,Z7475,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3237,(R Z7677 u64 64),(R Z162 u8 8)⟩,⟨Z1021,(R (R Z4716 u62 62) u126 126),Z1021,Z1021⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5784 u62 62) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7218 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z335,Z3546,(R (R Z7795 u64 64) u94 94),Z335⟩,⟨(R u87 Z1185 87),(R Z4875 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1873,(R Z6278 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2590 49),(R Z7326 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3811,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1313 26),(R (R Z5256 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2054,(R Z6570 u94 94),Z2054,Z2054⟩,⟨(R Z2782 u126 126),Z7405,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z818 78),Z4284,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u124 Z1458 124),Z5473,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2232 107),(R Z6839 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2889,Z7526,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 (R u107 Z3031 107) 124),Z7591,(R u65 Z28 65)⟩,⟨Z932,Z4510,Z932,Z932⟩,⟨Z1518,Z5671,Z1518,Z1518⟩,⟨(R u107 Z2272 107),(R Z6873 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z189,(R Z3314 u126 126),Z7710,Z189⟩,⟨Z1041,(R Z4780 u8 8),Z1041,Z1041⟩,⟨Z1678,(R (R Z5830 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2495 49),Z7255,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 Z393 70),Z3635,(R Z7848 u64 64),(R u70 Z393 70)⟩,⟨Z1219,(R (R Z4935 u62 62) u126 126),Z1219,Z1219⟩,⟨(R u109 Z1930 109),(R Z6346 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2659 124),(R Z7349 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z617,Z3882,Z617,Z617⟩,⟨Z1371,(R (R Z5305 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2089,(R Z6688 u64 64),Z2089,Z2089⟩,⟨(R u87 Z2820 87),(R Z7433 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3091 124),Z7623,(R u65 Z65 65)⟩,⟨Z982,(R (R Z4582 u62 62) u126 126),Z982,Z982⟩,⟨Z1591,Z5716,Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R Z7137 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3385,Z7746,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1099,(R Z4806 u8 8),Z1099,Z1099⟩,⟨Z1775,Z6000,Z1775,Z1775⟩,⟨(R u113 Z2520 113),(R Z7295 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3696,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u87 Z1237 87),Z5016,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u70 Z1987 70),Z6434,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2677,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4044 u8 8) u62 62) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1399,Z5374,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6783,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7457 u94 94),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z3121 45),(R Z7656 u94 94),(R u65 Z117 65)⟩,⟨Z1003,Z4648,Z1003,Z1003⟩,⟨(R u87 Z1615 87),(R (R Z5759 u62 62) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2331 45),(R Z7184 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z315,Z3496,(R (R Z7781 u64 64) u94 94),Z315⟩,⟨(R u70 Z1140 70),(R Z4860 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1849,(R Z6246 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z7314 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3764,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1296,Z5199,Z1296,Z1296⟩,⟨Z2029,Z6502,Z2029,Z2029⟩,⟨Z2734,(R Z7390 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z775,Z4214,Z775,Z775⟩,⟨(R u26 Z1424 26),Z5399,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2213 43),Z6811,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,Z7483,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3250,Z7682,(R Z166 u8 8)⟩,⟨Z1025,(R Z4734 u8 8),Z1025,Z1025⟩,⟨Z1656,Z5792,Z1656,Z1656⟩,⟨Z2435,(R Z7229 u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u87 Z343 87),Z3572,(R Z7811 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1878,Z6298,Z1878,Z1878⟩,⟨(R u113 Z2604 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z597,Z3818,Z597,Z597⟩,⟨(R u26 Z1317 26),Z5260,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2061,(R Z6582 u94 94),Z2061,Z2061⟩,⟨(R Z2786 u126 126),Z7411,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4312,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1467,(R (R Z5486 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2236 107),(R Z6847 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,(R Z7535 u94 94),Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u113 Z2937 113),Z7557,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4363 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z5502,Z1503,Z1503⟩,⟨(R u107 Z2241 107),(R Z6853 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z175,Z3261,Z7689,Z175⟩,⟨Z1030,(R Z4743 u8 8),Z1030,Z1030⟩,⟨Z1661,Z5803,Z1661,Z1661⟩,⟨(R (R Z2460 u16 16) u64 64),Z7238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u70 Z381 70),Z3591,(R Z7822 u64 64),(R u70 Z381 70)⟩,⟨(R u87 Z1194 87),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1883,Z6310,Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R Z7336 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z606,Z3829,Z606,Z606⟩,⟨(R u26 Z1322 26),Z5267,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2076,(R (R Z6597 u64 64) u94 94),Z2076,Z2076⟩,⟨Z2808,Z7418,Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3042 107),(R Z7600 u94 94),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),Z4524,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z5696 u62 62) u126 126),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2277 107),(R Z7056 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z194,Z3322,Z7728,Z194⟩,⟨(R u87 Z1070 87),(R Z4789 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1731,(R (R Z5855 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z7263 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z399,Z3654,Z399,Z399⟩,⟨(R (R Z1226 u8 8) u23 23),Z4946,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1964,(R Z6368 u94 94),Z1964,Z1964⟩,⟨Z2664,(R Z7357 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3910,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1385,(R (R Z5325 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2094,(R Z6766 u16 16),Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z7443 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3096 124),(R Z7634 u94 94),(R u65 Z70 65)⟩,⟨Z992,Z4596,Z992,Z992⟩,⟨(R u87 Z1603 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2320 109),(R Z7169 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3436,(R Z7758 u64 64),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1108,(R Z4840 u8 8),Z1108,Z1108⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z7300 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3716,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1244,Z5036,Z1244,Z1244⟩,⟨Z2006,(R Z6458 u94 94),Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R Z7375 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4080,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1408,(R (R Z5380 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2177,Z6788,Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z7464,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z3151 109),(R Z7666 u64 64),(R u65 Z128 65)⟩,⟨Z1008,(R (R Z4688 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1625,Z5769,Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z7192,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3506,(R Z7787 u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1178 87),(R Z4867 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1858,(R (R Z6260 u16 16) u94 94),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z559,Z3774,Z559,Z559⟩,⟨(R Z1305 u90 90),Z5207,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2046,Z6538,Z2046,Z2046⟩,⟨(R Z2759 u62 62),(R (R Z7396 u16 16) u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z807 78),Z4240,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1445,(R (R Z5410 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z6822,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,(R Z7492 u94 94),Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2975 124),Z7574,(R u65 Z21 65)⟩,⟨(R u26 Z894 26),Z4474,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1509,Z5654,Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z6859,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z179,(R u124 Z3296 124),(R Z7696 u64 64),Z179⟩,⟨Z1034,(R (R (R Z4749 u8 8) u62 62) u126 126),Z1034,Z1034⟩,⟨Z1671,(R (R Z5812 u62 62) u126 126),Z1671,Z1671⟩,⟨Z2482,Z7246,Z2482,Z2482⟩⟩,⟨⟨Z385,Z3614,Z7834,Z385⟩,⟨(R u87 Z1198 87),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1887,Z6318,Z1887,Z1887⟩,⟨Z2647,(R Z7340 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,⟨(R u26 Z1326 26),(R (R Z5275 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2081,Z6604,Z2081,Z2081⟩,⟨(R Z2812 u23 23),(R Z7425 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3080 124),(R (R Z7604 u64 64) u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z967 87),Z4550,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1576,(R (R Z5707 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z7069,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3351,(R Z7736 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1077,(R Z4793 u8 8),Z1077,Z1077⟩,⟨Z1755,(R (R Z5868 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z7277 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1230 87),Z4992,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1975,Z6404,Z1975,Z1975⟩,⟨(R u124 Z2668 124),(R (R Z7362 u16 16) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4006 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1390,Z5358,Z1390,Z1390⟩,⟨Z2098,(R Z6773 u16 16),Z2098,Z2098⟩,⟨Z2840,Z7449,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3100 124),Z7647,(R u1 Z90 1)⟩,⟨Z996,(R (R Z4614 u62 62) u126 126),Z996,Z996⟩,⟨Z1608,Z5746,Z1608,Z1608⟩,⟨(R u109 Z2324 109),(R Z7176 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u70 Z289 70),Z3463,(R Z7771 u94 94),(R u70 Z289 70)⟩,⟨(R u70 Z1124 70),(R Z4849 u8 8),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u107 Z1819 107),(R Z6198 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z7304 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3756,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1253,(R (R Z5049 u62 62) u126 126),Z1253,Z1253⟩,⟨Z2018,Z6470,Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4108,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1412,Z5386,Z1412,Z1412⟩,⟨Z2201,(R Z6797 u94 94),Z2201,Z2201⟩,⟨Z2870,Z7469,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z149,(R Z3234 u64 64),Z7673,Z149⟩,⟨Z1018,(R (R Z4704 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1636,(R (R Z5777 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7200,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z331,Z3524,(R Z7791 u94 94),Z331⟩,⟨(R u87 Z1182 87),(R Z4871 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1867,(R Z6270 u16 16),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3799,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1310 26),Z5248,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2050,Z6552,Z2050,Z2050⟩,⟨Z2773,Z7401,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z815 78),Z4252,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u124 Z1449 124),(R (R Z5452 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2228 107),(R Z6828 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2886,(R Z7511 u64 64),Z2886,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 Z3011 43),Z7584,(R u65 Z25 65)⟩,⟨Z922,Z4492,Z922,Z922⟩,⟨(R Z1515 u94 94),Z5665,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),Z6870,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z186,(R u124 Z3308 124),(R Z7703 u94 94),Z186⟩,⟨Z1038,(R Z4774 u8 8),Z1038,Z1038⟩,⟨(R Z1675 u94 94),(R (R Z5821 u62 62) u126 126),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2486,Z7250,Z2486,Z2486⟩⟩,⟨⟨(R u70 Z390 70),Z3620,(R Z7842 u64 64),(R u70 Z390 70)⟩,⟨Z1212,Z4927,Z1212,Z1212⟩,⟨(R u45 Z1899 45),Z6334,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2652 u60 60),(R (R Z7344 u16 16) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z614,Z3875,Z614,Z614⟩,⟨Z1361,(R (R Z5290 u62 62) u126 126),Z1361,Z1361⟩,⟨Z2085,Z6638,Z2085,Z2085⟩,⟨(R u87 Z2817 87),Z7429,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u124 Z3087 124),Z7618,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z979 87),Z4568,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1584,Z5712,Z1584,Z1584⟩,⟨(R u45 Z2310 45),(R Z7098 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3359,(R (R Z7740 u64 64) u94 94),(R u65 Z233 65)⟩,⟨Z1095,(R Z4798 u8 8),Z1095,Z1095⟩,⟨Z1771,Z5978,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7292 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z459,Z3688,Z459,Z459⟩,⟨(R u87 Z1234 87),Z5007,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u70 Z1984 70),(R Z6416 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u124 Z2672 124),(R (R Z7366 u16 16) u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4036 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7454 u94 94),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3104 124),(R Z7653 u94 94),(R u1 Z104 1)⟩,⟨Z1000,Z4636,Z1000,Z1000⟩,⟨(R u87 Z1612 87),Z5754,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R Z7180 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3489,(R Z7776 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u70 Z1133 70),(R Z4855 u8 8),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1833,Z6218,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z7310 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3761,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1261 26),Z5196,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2025,Z6486,Z2025,Z2025⟩,⟨(R u113 Z2725 113),(R Z7386 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z772,Z4206,Z772,Z772⟩,⟨(R u26 Z1416 26),(R (R Z5395 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2205,Z6802,Z2205,Z2205⟩,⟨Z2874,(R Z7478 u64 64),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3239,Z7678,(R Z163 u8 8)⟩,⟨Z1022,Z4720,Z1022,Z1022⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5788 u62 62) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7223,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3547,(R (R Z7796 u64 64) u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),(R Z4876 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1875,(R Z6280 u16 16),Z1875,Z1875⟩,⟨(R u49 Z2591 49),(R Z7327 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z593,Z3813,Z593,Z593⟩,⟨(R u26 Z1314 26),Z5257,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2055,(R Z6572 u94 94),Z2055,Z2055⟩,⟨Z2783,Z7406,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z819 78),Z4300,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u124 Z1459 124),Z5477,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2233 107),Z6842,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2890,Z7527,Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 (R u107 Z3033 107) 124),Z7593,(R u65 Z29 65)⟩,⟨(R Z933 u90 90),Z4512,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1520 26),Z5672,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2273 107),Z6874,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z190,Z3318,(R Z7711 u64 64),Z190⟩,⟨(R Z1063 u23 23),(R (R (R Z4782 u8 8) u62 62) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5833 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7256 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 Z394 70),Z3639,(R Z7850 u64 64),(R u70 Z394 70)⟩,⟨(R (R Z1222 u8 8) u23 23),Z4936,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u109 Z1931 109),(R Z6348 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z7351 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1377,Z5306,Z1377,Z1377⟩,⟨Z2090,Z6694,Z2090,Z2090⟩,⟨Z2821,Z7434,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u124 Z3092 124),Z7627,(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,(R (R Z4584 u62 62) u126 126),Z986,Z986⟩,⟨Z1599,Z5719,Z1599,Z1599⟩,⟨(R u109 Z2315 109),(R Z7140 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3388,(R Z7747 u64 64),(R u70 Z276 70)⟩,⟨Z1100,(R Z4808 u8 8),Z1100,Z1100⟩,⟨Z1778,Z6012,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z7296 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3707,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1238,(R (R Z5019 u62 62) u126 126),Z1238,Z1238⟩,⟨(R u70 Z1988 70),Z6438,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2681,(R Z7371 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4056,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1400,Z5375,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R Z7458 u94 94),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3143 109),(R Z7658 u94 94),(R u65 Z118 65)⟩,⟨Z1004,Z4656,Z1004,Z1004⟩,⟨(R u87 Z1616 87),Z5761,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),(R Z7186 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z318,Z3498,(R Z7782 u94 94),Z318⟩,⟨(R Z1143 u94 94),(R Z4861 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1850,(R Z6248 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z7315 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3765,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1299,Z5201,Z1299,Z1299⟩,⟨Z2032,Z6504,Z2032,Z2032⟩,⟨Z2750,(R (R Z7391 u16 16) u64 64),Z2750,Z2750⟩⟩,⟨⟨Z776,Z4216,Z776,Z776⟩,⟨(R u26 Z1425 26),(R (R Z5401 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2214 43),Z6812,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,Z7484,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3252,Z7683,(R Z167 u8 8)⟩,⟨Z1026,(R Z4735 u8 8),Z1026,Z1026⟩,⟨Z1657,(R (R Z5794 u62 62) u126 126),Z1657,Z1657⟩,⟨(R Z2456 u64 64),Z7232,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z3574,Z7812,(R u87 Z345 87)⟩,⟨(R u87 Z1190 87),(R Z4882 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1879,Z6300,Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z7332 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z599,Z3820,Z599,Z599⟩,⟨(R u26 Z1318 26),Z5262,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2063,(R Z6584 u94 94),Z2063,Z2063⟩,⟨Z2787,Z7413,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1468,Z5490,Z1468,Z1468⟩,⟨(R u107 Z2237 107),(R Z6849 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2916,(R (R Z7538 u64 64) u94 94),Z2916,Z2916⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38636 ok38636)
