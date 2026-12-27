import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s14999 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7231862344203410636812) (lf 90119) (lf 90119)) (lf 96218878664843) (lf 2056347) (lf 102265520603164)) (node (node (lf 2885787659) (lf 129753378816036) (lf 2885787659) (lf 2885787659)) (lf 1450033) (lf 15906726059) (lf 783713199668314140)) (node (node (lf 954862087049461892) (lf 129757942218856) (lf 954862087049461892) (lf 954862087049461892)) (lf 35737953558569) (lf 16846315707) (lf 8322138140)) (node (lf 99517413499013) (lf 14295801989) (lf 3424585) (lf 102263037624378))) (node (node (node (lf 1597587) (lf 81373390077966) (lf 1597587) (lf 1597587)) (lf 59926672416805) (lf 1892515) (lf 107212987432990)) (node (node (lf 11610988683) (lf 11408965674) (lf 11610988683) (lf 11610988683)) (lf 11879678120) (lf 7449731119) (lf 954855485616750620)) (node (lf 31337759285257) (lf 138001260109995) (lf 3514795) (lf 954849988058808350)) (node (lf 127005875364007) (lf 1941707) (lf 3391835) (lf 14161313828))) (node (node (node (lf 10000375941) (lf 8707908115977032499214) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 15638241445) (lf 13086867520)) (node (node (lf 122893) (lf 107763951239216) (lf 122893) (lf 122893)) (lf 31339638579237) (lf 111830139851395719213236274) (lf 95662746484764)) (node (lf 1946329101) (lf 34638576148511) (lf 3227941) (lf 837764097147093036)) (node (lf 31339370061861) (lf 1728659) (lf 3252619) (lf 8781280757807751200776))) (node (node (node (lf 13356032135) (lf 8781713109969049321492) (lf 13356032135) (lf 13356032135)) (lf 97318524477583) (lf 15503777959) (lf 83571205439512)) (node (node (lf 29139004497941) (lf 15570108472) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 8523800691) (lf 100064014286876)) (node (lf 532505) (lf 105015575691422) (lf 3522871) (lf 98960878862388)) (node (lf 97318121808009) (lf 2023575) (lf 3506559) (lf 7010555456314998652936)))) (node (node (node (node (lf 1138821) (lf 7010555458514021908492) (lf 1138821) (lf 1138821)) (lf 102816082649227) (lf 8389369885) (lf 10939334684)) (node (node (lf 10403029131) (lf 792724797640802342) (lf 10403029131) (lf 10403029131)) (lf 4362477615) (lf 16846250155) (lf 86866250678300)) (node (node (lf 3691241495) (lf 134156257230956) (lf 3691241495) (lf 3691241495)) (lf 11511025036863824265240) (lf 1711436586065756268) (lf 8456732700)) (node (lf 8412526037914533249156) (lf 6912811079) (lf 3408207) (lf 8456306752))) (node (node (node (lf 1409359877) (lf 8560054940210190172174) (lf 1409359877) (lf 1409359877)) (lf 97318390292621) (lf 1990851) (lf 95668450885678)) (node (node (lf 5301723147) (lf 129753781469226) (lf 5301723147) (lf 5301723147)) (lf 102816619602099) (lf 131407344877742) (lf 810742494416699420)) (node (lf 10268885140) (lf 1126002723126591642) (lf 3244301) (lf 783718698434543656)) (node (lf 8486322024707295297670) (lf 1613965) (lf 3195235) (lf 1044951123838697520))) (node (node (node (lf 13221798021) (lf 96766955749396) (lf 13221798021) (lf 13221798021)) (lf 25841409253391) (lf 16443547813) (lf 10939777088)) (node (node (lf 401423) (lf 134152230699056) (lf 401423) (lf 401423)) (lf 64324987412517) (lf 9224480056519836713138) (lf 837768490630152220)) (node (lf 105014032031887) (lf 69823216672815) (lf 3211559) (lf 94566322012204)) (node (lf 57728185999397) (lf 102762974726248130400632852) (lf 3375485) (lf 6125057697579801018376))) (node (node (node (lf 4899151881) (lf 91270471270436) (lf 4899151881) (lf 4899151881)) (lf 131403519221903) (lf 7047258185) (lf 774702703086764056)) (node (node (lf 83417800140907063963435012) (lf 1071961172301299768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307680295) (lf 2023607) (lf 954865381221548060)) (node (lf 417827) (lf 1441187619047669808) (lf 3440955) (lf 98964502741044)) (node (lf 792726454291169416) (lf 5973286937) (lf 107212584779800) (lf 9127264264)))) (node (node (node (node (lf 1138823) (lf 9395699724) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 876647) (lf 116559171977244)) (node (node (lf 11476787339) (lf 1044926379994841126) (lf 11476787339) (lf 11476787339)) (lf 4362477609) (lf 8389501029) (lf 774711497837576220)) (node (lf 12282175639) (lf 34638576115755) (lf 14093884496544902529118) (lf 810734798640676894)) (node (lf 88859811120685952419553314) (lf 12101460469257547055112) (lf 3539279) (lf 116556554731584))) (node (node (node (lf 4630618117) (lf 9529917454) (lf 4630618117) (lf 4630618117)) (lf 97318390243469) (lf 7047258181) (lf 107214598553654)) (node (node (lf 96217938911371) (lf 8560090987698906873904) (lf 96217938911371) (lf 96217938911371)) (lf 133603213615283) (lf 7449976881) (lf 94563234840604)) (node (lf 1269787) (lf 35738356244511) (lf 3375389) (lf 92363809095720)) (node (lf 22542605918217) (lf 12322848423038629232654) (lf 3285391) (lf 15570985064))) (node (node (node (lf 9597689991) (lf 97866467393556) (lf 9597689991) (lf 9597689991)) (lf 61026049777679) (lf 7449927719) (lf 774702701744455704)) (node (node (lf 401417) (lf 129754318340146) (lf 401417) (lf 401417)) (lf 64324987297813) (lf 68727329169461) (lf 98964368424988)) (node (lf 104464276177038) (lf 96114251527134608588390430) (lf 3162411) (lf 837765192497971246)) (node (lf 57727649128457) (lf 134154714497172) (lf 3473789) (lf 8560027915313891016712))) (node (node (node (lf 92919001325701) (lf 96768029491236) (lf 92919001325701) (lf 92919001325701)) (lf 105015105904783) (lf 15638241449) (lf 837753097870065688)) (node (node (lf 117110136283283) (lf 107764890763326) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 16577896681) (lf 5235015708)) (node (lf 1466531) (lf 1630403) (lf 3350935) (lf 100060793143350)) (node (lf 1044931881915957384) (lf 1007691) (lf 92369915805724) (lf 127552476479496)))) (node (node (node (node (lf 1204363) (lf 129751768203276) (lf 1204363) (lf 1204363)) (lf 24741897609229) (lf 1990885) (lf 10939777052)) (node (node (lf 1155085) (lf 130853024677926) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 130307833233580) (lf 837761893560287260)) (node (lf 12282159239) (lf 94905178124557991190806554) (lf 115457101795695841518534718) (lf 837756396404949022)) (node (lf 100617059377319) (lf 12175328513094792527882) (lf 3490133) (lf 14161117196))) (node (node (node (lf 9463472261) (lf 129751902421006) (lf 9463472261) (lf 9463472261)) (lf 1062946280693907620) (lf 7852564517) (lf 10939334720)) (node (node (lf 95667109314694) (lf 1044931877552980016) (lf 95667109314694) (lf 95667109314694)) (lf 8929043885775664726162) (lf 202317522337840) (lf 819750793317302300)) (node (lf 10671579275) (lf 35738356146207) (lf 3473695) (lf 92367432974376)) (node (lf 57727649128487) (lf 942163) (lf 3457393) (lf 76974940848136))) (node (node (node (lf 10134610055) (lf 129752305074196) (lf 10134610055) (lf 10134610055)) (lf 105015240155307) (lf 15638257831) (lf 837753097467166744)) (node (node (lf 12013707411) (lf 8707908135768241799218) (lf 12013707411) (lf 12013707411)) (lf 99517749035156) (lf 16443547829) (lf 100060390408220)) (node (lf 4362330137) (lf 105015642808479) (lf 3457327) (lf 95665833639982)) (node (lf 128104447402149) (lf 103367511432038938879508502) (lf 3383707) (lf 8560036922513145774088))) (node (node (node (lf 92369178402950) (lf 1044925280483213348) (lf 92369178402950) (lf 92369178402950)) (lf 131403384938639) (lf 7449960491) (lf 83571205734424)) (node (node (lf 117110136283269) (lf 134153170223166) (lf 117110136283269) (lf 117110136283269)) (lf 1107989974220062870) (lf 2056315) (lf 5235081244)) (node (lf 88255274414894044026257412) (lf 46734143692805) (lf 3195205) (lf 102259413745722)) (node (lf 90068884532267570048622626) (lf 1728715) (lf 95668450738204) (lf 8781695088973470040072))))) (node (node (node (node (node (lf 155655) (lf 91268860657676) (lf 155655) (lf 155655)) (lf 129204361732267) (lf 137453047988378) (lf 107214866432028)) (node (node (lf 2885804043) (lf 130852890460196) (lf 2885804043) (lf 2885804043)) (lf 3288719405) (lf 16846282987) (lf 810734797835190300)) (node (node (lf 954862087250813060) (lf 130857453863016) (lf 954862087250813060) (lf 954862087250813060)) (lf 35737953558553) (lf 16846250171) (lf 8456355868)) (node (lf 125906229502117) (lf 1026937276495052932) (lf 3490121) (lf 5235081280))) (node (node (node (lf 7158066364012550996100) (lf 90169483231246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 59926672416781) (lf 1990891) (lf 92369916002344)) (node (node (lf 11610988677) (lf 104465013653546) (lf 11610988677) (lf 11610988677)) (lf 1466419) (lf 69826438291535) (lf 92367298560028)) (node (lf 3825410057) (lf 855786745484361882) (lf 3293449) (lf 86869740617758)) (node (lf 127005875298439) (lf 1663117) (lf 3318163) (lf 14161330214))) (node (node (node (lf 11074117765) (lf 8781695092272004923406) (lf 11074117765) (lf 11074117765)) (lf 34637904994343) (lf 16443613413) (lf 116561319460928)) (node (node (lf 3288457229) (lf 127555160834096) (lf 3288457229) (lf 3288457229)) (lf 31339638579221) (lf 16443662515) (lf 95665833492508)) (node (lf 10478164980977407000588) (lf 69823216705591) (lf 3260709) (lf 94562832351276)) (node (lf 26940786647049) (lf 1744981) (lf 3449251) (lf 78074452492296))) (node (node (node (lf 1122313) (lf 6272640672762163413028) (lf 1122313) (lf 1122313)) (lf 131403519221927) (lf 9076870068535266164902) (lf 83571339657240)) (node (node (lf 46731190542357) (lf 15838576696) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796967) (lf 8523800631) (lf 102258876825628)) (node (lf 303139) (lf 4362592313) (lf 3211577) (lf 98961281515572)) (node (lf 128104984289445) (lf 135254024700054) (lf 3539327) (lf 8560081958509419560968)))) (node (node (node (node (lf 1204357) (lf 8560081960708442816524) (lf 1204357) (lf 1204357)) (lf 8633859947400709554314) (lf 778319) (lf 13086818332)) (node (node (lf 11476770955) (lf 96768163708966) (lf 11476770955) (lf 11476770955)) (lf 401455) (lf 15772246187) (lf 86866653331484)) (node (lf 10268893331) (lf 11511056563710617518104) (lf 1711436586065756252) (lf 756691603112132638)) (node (lf 8412526040113556504708) (lf 6912860231) (lf 3440975) (lf 116553870327872))) (node (node (node (lf 2483101701) (lf 96766553096206) (lf 2483101701) (lf 2483101701)) (lf 130304007577771) (lf 1990819) (lf 98966985769012)) (node (node (lf 3154370575) (lf 130853293113386) (lf 3154370575) (lf 3154370575)) (lf 100617462112403) (lf 16040935598) (lf 819749693805658140)) (node (lf 84122707067016) (lf 1564735) (lf 3375377) (lf 810740296198815784)) (node (lf 1384489) (lf 1941645) (lf 3228003) (lf 1728568))) (node (node (node (lf 1105927) (lf 8560081965106489327636) (lf 1105927) (lf 1105927)) (lf 61026049810471) (lf 15369543845) (lf 13087260736)) (node (node (lf 106505) (lf 11945836594) (lf 106505) (lf 106505)) (lf 31339638464533) (lf 2007157) (lf 98960341893148)) (node (lf 87421510402190) (lf 69823216672799) (lf 3227943) (lf 94566456229932)) (node (lf 57727112224777) (lf 134704470204565) (lf 3391869) (lf 6493992579054663139336))) (node (node (node (lf 4899282953) (lf 8560036937906308562980) (lf 4899282953) (lf 4899282953)) (lf 105015105904807) (lf 7047028777) (lf 783709902341521432)) (node (node (lf 83418980840616371656237060) (lf 1062977062656868408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 93696104730989123407855638) (lf 16577880247) (lf 102262903357468)) (node (lf 1351843) (lf 565315) (lf 3506491) (lf 837769590544482358)) (node (lf 1044931881915957412) (lf 1007709) (lf 89620801110044) (lf 1044909887320424456)))) (node (node (node (node (lf 1204359) (lf 104463000387596) (lf 1204359) (lf 1204359)) (lf 26941055131685) (lf 106994141370981130044981282) (lf 116561319460892)) (node (node (lf 13624270987) (lf 104464745218086) (lf 13624270987) (lf 13624270987)) (lf 4362477609) (lf 8389500973) (lf 783718697226534940)) (node (lf 10671546515) (lf 67624193450027) (lf 14093884496544902398014) (lf 6863008537417445982238)) (node (lf 88859811084653856798556166) (lf 12101532526851584983048) (lf 3375445) (lf 116556688949312))) (node (node (node (lf 2483200005) (lf 104463134605326) (lf 2483200005) (lf 2483200005)) (lf 130304007577765) (lf 7047258149) (lf 102265520652346)) (node (node (lf 96217938911367) (lf 8707664940288851722288) (lf 96217938911367) (lf 96217938911367)) (lf 102816619585683) (lf 7449944113) (lf 94566321848348)) (node (lf 3959660571) (lf 69823350956091) (lf 3391773) (lf 92364211748904)) (node (lf 57727112241189) (lf 12322920488879339945998) (lf 3375473) (lf 15839420524))) (node (node (node (lf 10134560903) (lf 9932570644) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122169870) (lf 16040927463) (lf 783709901133414424)) (node (node (lf 1225005487863463944) (lf 130853829984306) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 99517816152213) (lf 16443662549) (lf 98964502642716)) (node (lf 855771350710796430) (lf 105015911309487) (lf 3195179) (lf 95662343979054)) (node (lf 57728185999369) (lf 729159) (lf 3506557) (lf 8781388844198808289288))) (node (node (node (lf 756688309476966532) (lf 8560081973902582349860) (lf 756688309476966532) (lf 756688309476966532)) (lf 131404458746027) (lf 128108541542568) (lf 83567716073496)) (node (node (lf 99516071190661) (lf 127556100358206) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220161190) (lf 2023657) (lf 116553870213148)) (node (lf 88255274414894044227608610) (lf 1663171) (lf 3375425) (lf 954863182198341686)) (node (lf 1044931881915941000) (lf 614427) (lf 92363473354780) (lf 129751499767816)))) (node (node (node (node (lf 1335435) (lf 130851279847436) (lf 1335435) (lf 1335435)) (lf 59926403964965) (lf 1876131) (lf 13087260700)) (node (node (lf 3020005387) (lf 8781505954281794551846) (lf 3020005387) (lf 3020005387)) (lf 97318457409704) (lf 1957999) (lf 92363272028188)) (node (lf 1253401) (lf 105015911276715) (lf 3195139) (lf 837756400565698590)) (node (lf 127005338443943) (lf 1925323) (lf 3539285) (lf 1071972719187050508))) (node (node (node (lf 10000343173) (lf 130851414065166) (lf 10000343173) (lf 10000343173)) (lf 1062946280693907596) (lf 6778560549) (lf 4832387136)) (node (node (lf 95668115988618) (lf 1062946276330897456) (lf 95668115988618) (lf 95668115988618)) (lf 8929061900174174208146) (lf 202317388120112) (lf 837765192095219740)) (node (lf 12550660251) (lf 69823350956079) (lf 3522847) (lf 783720897457799212)) (node (lf 31338833174537) (lf 1745107) (lf 3482023) (lf 7010393326728413020168))) (node (node (node (lf 11208351879) (lf 134150351650836) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 16040911047) (lf 83567178907672)) (node (node (lf 12013756563) (lf 8781695112063214223410) (lf 12013756563) (lf 12013756563)) (lf 134152566751396) (lf 16443416757) (lf 100060793061404)) (node (lf 532511) (lf 105015844192430) (lf 3522863) (lf 95665967857710)) (node (lf 97318121824393) (lf 1728711) (lf 3408255) (lf 93467615510536))) (node (node (node (lf 92369178402948) (lf 104464611000356) (lf 92369178402948) (lf 92369178402948)) (lf 131404458745999) (lf 16040960235) (lf 83571339952152)) (node (node (lf 810731505810817156) (lf 127556503011396) (lf 810731505810817156) (lf 810731505810817156)) (lf 35737953558581) (lf 8523849851) (lf 116553870278684)) (node (lf 99517413531813) (lf 11953940559313576148996) (lf 3293509) (lf 102259816398906)) (node (lf 90068884478223274941366282) (lf 2056403) (lf 98966985670684) (lf 78074720927756))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 93467883945996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 102815948431499) (lf 8389369941) (lf 10939269148)) (node (node (lf 5033517067) (lf 134151425392676) (lf 5033517067) (lf 5033517067)) (lf 3288719401) (lf 16040943819) (lf 837756396002066460)) (node (node (lf 3691192343) (lf 134155988795496) (lf 3691192343) (lf 3691192343)) (lf 35737953542185) (lf 138004951548090) (lf 116556554731548)) (node (lf 125905692565637) (lf 1630279) (lf 3293515) (lf 116553870278720))) (node (node (node (lf 1089541) (lf 91268994875406) (lf 1089541) (lf 1089541)) (lf 59926403915789) (lf 1925315) (lf 94568939257900)) (node (node (lf 94567463469188) (lf 107763548586026) (lf 94567463469188) (lf 94567463469188)) (lf 32439284441139) (lf 69826438094895) (lf 92367432777756)) (node (lf 84122774184073) (lf 1126004372998078634) (lf 3326217) (lf 86869874835486)) (node (lf 8486285992611741450374) (lf 15906463941) (lf 3514795) (lf 14161362986))) (node (node (node (lf 11074183301) (lf 90169885884436) (lf 11074183301) (lf 11074183301)) (lf 61026184060967) (lf 15906676901) (lf 10939760704)) (node (node (lf 122889) (lf 129754184122416) (lf 122889) (lf 122889)) (lf 64325255864371) (lf 16577880243) (lf 95665967710236)) (node (lf 4228112399) (lf 69823216705583) (lf 3309861) (lf 94563235004460)) (node (lf 57727649128485) (lf 64327135043605) (lf 3187075) (lf 8781289765007005958152))) (node (node (node (lf 4899020807) (lf 6494001601647080685604) (lf 4899020807) (lf 4899020807)) (lf 105015240155279) (lf 1908841) (lf 711652308303462424)) (node (node (lf 46732801155093) (lf 15972810808) (lf 46732801155093) (lf 46732801155093)) (lf 31339772796951) (lf 2023667) (lf 102259413696540)) (node (lf 319523) (lf 4362592305) (lf 3277113) (lf 954862082686713908)) (node (lf 128104447385737) (lf 5973385289) (lf 107212584484888) (lf 8781442887394336833544)))) (node (node (node (node (lf 1335429) (lf 8781442889593360089100) (lf 1335429) (lf 1335429)) (lf 8633913990596238000266) (lf 1040479) (lf 10939383836)) (node (node (lf 13624254603) (lf 8560081975002093977638) (lf 13624254603) (lf 13624254603)) (lf 4362477613) (lf 1941613) (lf 86869740339228)) (node (lf 10671562903) (lf 11511056563710483300376) (lf 1711436586065690716) (lf 774706001621647390)) (node (lf 1368103) (lf 126457193447558) (lf 3457359) (lf 8322138176))) (node (node (node (lf 4630585349) (lf 8560081961807954444302) (lf 4630585349) (lf 4630585349)) (lf 95119232770189) (lf 8929278100447367282850) (lf 100066497396790)) (node (node (lf 5301854223) (lf 134151828045866) (lf 5301854223) (lf 5301854223)) (lf 133602945179827) (lf 16040902830) (lf 94562295316508)) (node (lf 10268885128) (lf 35738356244535) (lf 3195157) (lf 819747495453573160)) (node (lf 26940786663461) (lf 129755929673868) (lf 3309923) (lf 14161526846))) (node (node (node (lf 2617319431) (lf 8707655917696434176020) (lf 2617319431) (lf 2617319431)) (lf 61026049810447) (lf 9003074085041038983332) (lf 711652306021744664)) (node (node (lf 3288440841) (lf 104465550524466) (lf 3288440841) (lf 3288440841)) (lf 64325255864357) (lf 68727329415253) (lf 98960878764060)) (node (lf 104464276209814) (lf 69823216607263) (lf 3260711) (lf 810743594733699118)) (node (lf 31339370061833) (lf 134154714497220) (lf 3416479) (lf 90169080578056))) (node (node (node (lf 79791760605869319544422404) (lf 93469494558756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 96218744414351) (lf 13282128667113555558440) (lf 810731500105793560)) (node (node (lf 99516071190675) (lf 1071984262045827128) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730989123407757334) (lf 16577781943) (lf 102263037575196)) (node (lf 1368227) (lf 614467) (lf 3522875) (lf 837769594705231926)) (node (lf 8560081976655523119240) (lf 761883) (lf 107212987154460) (lf 104462731952136)))) (node (node (node (node (lf 1335431) (lf 107761535320076) (lf 1335431) (lf 1335431)) (lf 26941055131661) (lf 1892581) (lf 10939760668)) (node (node (lf 11476885643) (lf 127554489745446) (lf 11476885643) (lf 11476885643)) (lf 401449) (lf 15906726061) (lf 810740295393411100)) (node (lf 10671546503) (lf 11585104751532957909018) (lf 14093884496544365527102) (lf 819741997895434270)) (node (lf 88859811120682653817520134) (lf 12101532535098123534344) (lf 3391829) (lf 8456732736))) (node (node (node (lf 4630683653) (lf 107761669537806) (lf 4630683653) (lf 4630683653)) (lf 130303739076749) (lf 7315693605) (lf 107214866481210)) (node (node (lf 783713206178758790) (lf 8781451916583824146480) (lf 783713206178758790) (lf 783713206178758790)) (lf 133603213631667) (lf 7315726385) (lf 94566456066076)) (node (lf 3959676955) (lf 35738356211743) (lf 3490077) (lf 954855485616947240)) (node (lf 31339370061863) (lf 12322920488879339913230) (lf 3408241) (lf 15973638254))) (node (node (node (lf 11208302727) (lf 104463537258516) (lf 11208302727) (lf 11208302727)) (lf 91277957943850287122137102) (lf 16577798375) (lf 810731499300290584)) (node (node (lf 1204243) (lf 134152364916786) (lf 1204243) (lf 1204243)) (lf 134702322573477) (lf 16443662517) (lf 837769590141796380)) (node (lf 253981) (lf 105015911309471) (lf 3244331) (lf 95662746632238)) (node (lf 97318121824421) (lf 974937) (lf 3539325) (lf 6494001586253917896712))) (node (node (node (lf 83572078723204) (lf 97867541135396) (lf 83572078723204) (lf 83572078723204)) (lf 131403384971407) (lf 7315742795) (lf 83568118726680)) (node (node (lf 117108257235077) (lf 129755123646526) (lf 117108257235077) (lf 117108257235077)) (lf 1107989974220161174) (lf 2007273) (lf 8322023452)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 3522881) (lf 100063880151094)) (node (lf 1400875) (lf 1007643) (lf 94568939094044) (lf 130851011411976)))) (node (node (node (node (lf 1597579) (lf 134149814779916) (lf 1597579) (lf 1597579)) (lf 59926403964941) (lf 1925351) (lf 89620801388574)) (node (node (lf 3020136461) (lf 96768432144426) (lf 3020136461) (lf 3020136461)) (lf 11879694508) (lf 8523735119) (lf 92363808899100)) (node (lf 1677893641) (lf 105015911276699) (lf 3252619) (lf 86866250956830)) (node (lf 127005875314855) (lf 1663115) (lf 3424599) (lf 14161133582))) (node (node (node (lf 11074084997) (lf 8560172033800502018062) (lf 11074084997) (lf 11074084997)) (lf 1062944631225090188) (lf 15906709733) (lf 13086818368)) (node (node (lf 95668115988614) (lf 1071953475719856176) (lf 95668115988614) (lf 95668115988614)) (lf 8929061901273685835922) (lf 1990771) (lf 95661806960668)) (node (lf 12550627475) (lf 69823350956063) (lf 3178789) (lf 810742495222071340)) (node (lf 57728185999399) (lf 1728707) (lf 3506545) (lf 7231754255613330292744))) (node (node (node (lf 13355835527) (lf 8707908119275567382548) (lf 13355835527) (lf 13355835527)) (lf 131403519221931) (lf 16040911015) (lf 83567715778584)) (node (node (lf 7748434236364146507923) (lf 8781713126461723738162) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 134152566751380) (lf 1103514964915290292) (lf 954863182198259740)) (node (lf 237593) (lf 105015844192414) (lf 3162419) (lf 819754092523339828)) (node (lf 128104984289447) (lf 2023635) (lf 3441023) (lf 8781415865796572561416))) (node (node (node (lf 1138699) (lf 107763145932836) (lf 1138699) (lf 1138699)) (lf 8781505959783715651750) (lf 16846266603) (lf 756691601501437980)) (node (node (lf 954846693886673028) (lf 129755526299716) (lf 954846693886673028) (lf 954846693886673028)) (lf 31339772813353) (lf 8389615675) (lf 8322088988)) (node (lf 95119098552453) (lf 11953940565910645915652) (lf 3342661) (lf 954865381221597242)) (node (lf 90068884532267569981440010) (lf 1728667) (lf 100066497314844) (lf 81373255860236))))) (node (node (node (node (node (lf 1106053) (lf 96766418878476) (lf 1106053) (lf 1106053)) (lf 129204227498123) (lf 6241820701) (lf 13086752796)) (node (node (lf 9597722763) (lf 93469628776486) (lf 9597722763) (lf 9597722763)) (lf 4362477615) (lf 16040943787) (lf 86865713807388)) (node (node (lf 3691175955) (lf 130857722298476) (lf 3691175955) (lf 3691175955)) (lf 35737953542169) (lf 14020088513050675347548) (lf 116556688949276)) (node (lf 8412490009117514285188) (lf 5302198343) (lf 3359055) (lf 8322089024))) (node (node (node (lf 872488965) (lf 93468018163726) (lf 872488965) (lf 872488965)) (lf 97318390292645) (lf 1925283) (lf 107213926957100)) (node (node (lf 1171471) (lf 127554758180906) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 16040935654) (lf 783720896249823260)) (node (lf 84122707067016) (lf 1126004372998078618) (lf 3178765) (lf 774711499179786280)) (node (lf 8486322021408760414342) (lf 1941701) (lf 3162467) (lf 14161412144))) (node (node (node (lf 13221666949) (lf 93468420816916) (lf 13221666949) (lf 13221666949)) (lf 34637770743847) (lf 16443547845) (lf 13087244352)) (node (node (lf 3288457225) (lf 130853695766576) (lf 3288457225) (lf 3288457225)) (lf 29140480991253) (lf 16846315699) (lf 819754091852234780)) (node (lf 86441664369572064459407374) (lf 69823216705567) (lf 3162407) (lf 954857684640202796)) (node (lf 31338833158153) (lf 102762089264516544363790356) (lf 3219847) (lf 81372987424776))) (node (node (node (lf 2751668233) (lf 747687701855387684) (lf 2751668233) (lf 2751668233)) (lf 131404458762415) (lf 7047274569) (lf 756688304577249304)) (node (node (lf 46732801187861) (lf 16375513144) (lf 46732801187861) (lf 46732801187861)) (lf 34638441930791) (lf 2023655) (lf 102259816349724)) (node (lf 352291) (lf 4362543153) (lf 3391803) (lf 98964368523316)) (node (lf 128104984289417) (lf 5973385241) (lf 89620398735384) (lf 97865662087176)))) (node (node (node (node (lf 1597573) (lf 97865930522636) (lf 1597573) (lf 1597573)) (lf 8633913991695749628042) (lf 778271) (lf 13086867484)) (node (node (lf 10403045515) (lf 11140530214) (lf 10403045515) (lf 10403045515)) (lf 401453) (lf 8389501035) (lf 86869874556956)) (node (lf 10268893319) (lf 1531963) (lf 1711436585663037532) (lf 783713200876404766)) (node (lf 30239724216359) (lf 57729259970569) (lf 3490127) (lf 8456355904))) (node (node (node (lf 2483134469) (lf 97866064740366) (lf 2483134469) (lf 2483134469)) (lf 130303739125925) (lf 7315726437) (lf 107214598045750)) (node (node (lf 5301985295) (lf 97868346441776) (lf 5301985295) (lf 5301985295)) (lf 102816485367955) (lf 7449976937) (lf 94562832187420)) (node (lf 10268868744) (lf 35738356244527) (lf 3277077) (lf 837761893963087912)) (node (lf 31338833174565) (lf 12322920488879339946054) (lf 3178857) (lf 14161576004))) (node (node (node (lf 2617368583) (lf 8781442893991406600212) (lf 2617368583) (lf 2617368583)) (lf 61027123585063) (lf 7047274535) (lf 756688302966538264)) (node (node (lf 401421) (lf 127555295051826) (lf 401421) (lf 401421)) (lf 64325255864341) (lf 68727329300565) (lf 98961281417244)) (node (lf 104464276209806) (lf 96111964126363120197550110) (lf 3309863) (lf 819750793988456494)) (node (lf 57728186064937) (lf 117112082825364) (lf 3441021) (lf 7231862342004387381256))) (node (node (node (lf 92919001325703) (lf 792723698129174564) (lf 92919001325703) (lf 92919001325703)) (lf 131403384971431) (lf 15638257833) (lf 819738699360550936)) (node (node (lf 117108257235091) (lf 1071986461069115448) (lf 117108257235091) (lf 117108257235091)) (lf 105015642841255) (lf 2023669) (lf 4832362524)) (node (lf 1400995) (lf 1614019) (lf 3277119) (lf 100060390490166)) (node (lf 1044928033423917192) (lf 680011) (lf 92361661374492) (lf 107761266884616)))) (node (node (node (node (lf 1597575) (lf 127552744914956) (lf 1597575) (lf 1597575)) (lf 59926672416811) (lf 1925349) (lf 13087244316)) (node (node (lf 13624500363) (lf 129753513033766) (lf 13624500363) (lf 13624500363)) (lf 532529) (lf 15906676909) (lf 819747494782369820)) (node (lf 12282224791) (lf 11585104751532957843482) (lf 14093884494345342271550) (lf 819742002056183838)) (node (lf 88859811120685952352403462) (lf 12101532535098123517960) (lf 3424597) (lf 1071972718918615048))) (node (node (node (lf 4630814725) (lf 127552879132686) (lf 4630814725) (lf 4630814725)) (lf 792728653582860428) (lf 7852564549) (lf 4832362531)) (node (node (lf 86871016292486) (lf 11811618864) (lf 86871016292486) (lf 86871016292486)) (lf 6863008549520194945170) (lf 202317522370608) (lf 810743593928343580)) (node (lf 10671579283) (lf 69823350956087) (lf 3522845) (lf 92367298756648)) (node (lf 26940786663433) (lf 696403) (lf 3441009) (lf 1044951124778221630))) (node (node (node (lf 13355786375) (lf 127553281785876) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 15638257863) (lf 819738698689249304)) (node (node (lf 10403094675) (lf 8781505960878864318514) (lf 10403094675) (lf 10403094675)) (lf 134702322573461) (lf 16443547861) (lf 100059853537308)) (node (lf 253977) (lf 105015911243935) (lf 3309867) (lf 954858784151830574)) (node (lf 92919941079177) (lf 974919) (lf 3359103) (lf 91268592222216))) (node (node (node (lf 92368171745412) (lf 11006312484) (lf 92368171745412) (lf 92368171745412)) (lf 131404458746023) (lf 7315742763) (lf 954846689523925016)) (node (node (lf 117110136316053) (lf 130854635290686) (lf 117110136316053) (lf 117110136316053)) (lf 1107986125593821334) (lf 16510779624) (lf 8456241180)) (node (lf 88255274414891845003001860) (lf 55531042054213) (lf 3547567) (lf 100064014368822)) (node (lf 58827831877675) (lf 104576584825608356753915930) (lf 107213926793244) (lf 134149546344456)))) (node (node (node (node (lf 1335443) (lf 8781532961585907662860) (lf 1335443) (lf 1335443)) (lf 26941055082509) (lf 1990887) (lf 86865915412510)) (node (node (lf 9887652997285959254020) (lf 97867943788586) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 11879694504) (lf 8523735087) (lf 92364211552284)) (node (lf 3825410069) (lf 102816351084699) (lf 3293443) (lf 86866653610014)) (node (lf 100617059360903) (lf 1663173) (lf 3490135) (lf 1071972719321268238))) (node (node (node (lf 13221568645) (lf 8781532962685419290638) (lf 13221568645) (lf 13221568645)) (lf 1062946280693858444) (lf 16443580645) (lf 10939383872)) (node (node (lf 1006739465) (lf 104465416306736) (lf 1006739465) (lf 1006739465)) (lf 1482805) (lf 7852679219) (lf 95662343831580)) (node (lf 12550627467) (lf 34638576148527) (lf 3195173) (lf 837764093925867564)) (node (lf 57727112241161) (lf 1990867) (lf 3391859) (lf 8559919828922833928200))) (node (node (node (lf 11208417415) (lf 8781695095570539806740) (lf 11208417415) (lf 11208417415)) (lf 105015240155303) (lf 16577781927) (lf 83568118431768)) (node (node (lf 1220629) (lf 12751192120) (lf 1220629) (lf 1220629)) (lf 134152566636692) (lf 2023543) (lf 100063880069148)) (node (lf 532509) (lf 105015844126878) (lf 3424567) (lf 837768491032854580)) (node (lf 128104447402121) (lf 1728663) (lf 3473791) (lf 96766150443016))) (node (node (node (lf 1006739467) (lf 127554355527716) (lf 1006739467) (lf 1006739467)) (lf 8781442908838841073806) (lf 15906726091) (lf 774706000279355420)) (node (node (lf 954862087250813074) (lf 130855037943876) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772813337) (lf 8523833403) (lf 8456306716)) (node (lf 125905692598437) (lf 15369674949) (lf 3375433) (lf 102262903406650)) (node (lf 102816082665643) (lf 1663131) (lf 107214597963804) (lf 90169349013516))))))
set_option maxRecDepth 524288 in
private def p14999 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xad426449c189c6103a4dfc471085926f61f0812c9377043409649b992e2161c27d849d0a220f5c1da49b786ea0f32334c6690d5926d61d789870a2126ce04c83ac9363014403a49af802603ea2ecc4cb0bb126b624f8514935725c42bf45c586b217124d4c3f10a21141e1908402892312442834975870e0ec24a4c443093125161cd840292870ed44c385148a4314842de440f89f6103a489c14b02760d6a2e6c3870769167e21987bc800b00142cf45c7881225e22e2c19905f1170e024844b031516fe1f8850c8b63127c1a485168b5b066417845a989f625d22d3c4e909ed169601d803f079d168e02b83e286ff0dfc1e642ed89c60bb22d0c157129116560b8859482eb10ec0ba459d82ca25122bbc267053d144e0df8912854f05a4153419382ca064a0cbc165032d06460b2819083f7059c0fd41f982ce07e20fec16703f90dee1b5837a82e7058c0b9417982c605e21d8c40b07610f261db83c8881f10342894147881e051a28ac40d0a29144620685108a33103428c43b588160ed21d7c40b075d0ece20583b282ef058c0bb456d8aee15b22c2c5a50b0914d62d285348b0716942c1457d8b8e167228dc5c70a3515e62e385788a5b171c296453f8b8e14fa1ecc5c307b113062e684c087ef17341fb45718ae215f21ccc5a30731148e2d185228adf16c42b745658b621592297c5b10a5d104e2e28412898316fc26044138b4e104a2cfc5ad082516762d4841287ef16841fb43d98b3a0f622c2c59f07b10e662c28398832b113c0b28194925b04340a64517881a145a03dc17100f500d601a892c8107059c041492582de250a48dc16d124924560b78914922f05c448d42d585aa245a0c5c16b031506260b5818887070dbc1c144c9877e132206ec3c101b9061e0b58186834f05b40d341a582da06921e7c3bb079d0e361b8838c841f05bc107420d82de0832105c16f04150aee0b882ba857b05c415e42b982e20ae215bc171056d1f3e0b887ce934f0444096494d82da253248cc16f1231269609d8357029d268e1f081289323132c27b45cf859e0b4443b458189a2173a1cac7470d221d0c3a5846b07ca0a540358745070e12741ca84b9132216024cac129021a26522e7c3b70812173a4d0c44108e5173e28580e70b9d267e07b895c933b175c1b4499b85260da24ccc5c30b0114de2bb853692c313fc206834309c6144a2b3c9610acd265e27f8343130926560aa870c878f0edc1e34993870e0e524c8c5c30b6d147e0b582da800b00142d1851e8bb30edc06f83c88b3316942cc45878bb2161a4c7c453094d0bb61a482ec8cd3057433445bb92e216ca2dcc5bb0b71156e2bb855a85db063c176498d8bbe15662dd855881e303e4078802285e70ffc1d642f185e20f84179498b8a6a16942e949898b9a159a4b4c4fb12d115d62bb8574930f177c2c6c5bb0b192616152832492eb10341a6897493070efc201498188b211ca046c08d00451c9e09c814a8a7715dc29d46918e4e057c348455f8b86157a4adc4e709ca10b22ebc95b0bad25fe1c283e287a30eec1e8497d887a12621e6c3bb079901ee06c82b680f301e4003807a92f7135426c842c92f313f42854977854a23324bac49f0a2925ce17f82ea8ac315dc2b049718bb2175a4b7c4e9022e25b615482f492d7103427183370a2525a620684e30696144a4b3c4e3066e25922e5c5cd0b95173e2e789670791165e2cb850b0b86173a4b3c5c30b2d20061aa81171001259620684fb12b2144c4b1c5cb12c317342ed495f821a04a24aec111025114ce2e6853292b717642b9495989f6142a4abc10d100105d601b8174922b022c137891488bf118422f83e2927305b4230893881b7108c21380db05752556101842c92a7022c052495180820292127c2e708a2093a4a7c095080500460b88010928f09a414e424d82e2251a041c479049a020c0fd494d84c211640ee8924929701641f1494982aa196a4a3c0d905ae246a2b1c53f0b8e158a4a2c083049207ea127c163035e093c0c849438122250a1bec36b06f915ee2d1857a9287096c10549418a8e14f249fc0d9127b010407d493b8102027a0d4c171083a108c0d480130579004600880190352107c15e493980c2069a49bc47b093124d609f813d004524ce2aa851d0179146e28d80049263111424c492f8912100a496c36b086e0f141be43a5874a100a2aec5c50ab924ae02e83e2925301841f1492788a611ca492c05b0349245e0b589168a8f17142a3454b82d6012422581888a3b14742a5492388fa11fc201492186e6100a0d1c42d0046068c216802309da046417c45538b8e154a293c5510a4d247e132829c923b0dbc024844b070515462e285509237130c15d45c18462010c05245418b82150248cc48b012e083248bc44909860aec005818a8b5714742d58412922b121c10540bd82ce013c1248192817702ec00880bc92270134227819292230eec1f1486382ca058c0b38862921f022c11480a4921b121c254459586360af4211820e8a07140c280842c82a7242c0a984858272008a241c4850906100a2c7c5cd0b291486290858e895b19c41ab866a895712b420e84aa864b04cc18a4323864a1004191490b822604dc0a9480182760532046c089011a100a3e7c0d905711ef60b18174804f009c017802b0f79009e40080270f9d) (q (ReplayFast.packedGroup 6 0x15e42a440f181e20f424d4c009017108961128a4e91ab06d44f2487991aa221416088e684ab161c4b889a8831f063c12a486f879e13723f5c86f10f206e44334225844a1fac10f8818844b08941108806949f220452787ea94af117c1fa4a5581ae03ea510c3bb077e1372489c10d1226270a4d4c3b507660f5c4d449c3821a05424b2c38f06f5165e20284d10b2e0f544b2456181ee0f4226bc111091713a41e2437f893a1e0219ac4d706fd0a4e19a8292863713ac4e142ef826e15820d4c48b14410046177826b063600440d4820e94a70f5c28c4a5189861372143c339050e02ac12a4a4f84461ffa517c4d1145d293628781f2949713ec2864a4987820efc15c43f18a2e0f5c1f8492189f614521dec3bd12411c4e0b88712948f0f041df82bc948b13f4521c4930a190e061c083ce9483066c0f54983885a140c4c1408d87be043c0464a3f893a1bc2071c0e3079128f6006801f01f527264e483cf0702008a51dc02b086a05da223c047088d28e6088835c800b0de4002433186620cf437640dd81da037219ac33d066928c61548a30946f06dc4f54a358132050a290c4a10a41107620e8498944f109c24c494b880a289a4a0c05d129504f6015817681bb04f406e4195898225040ca4a3380e203cc0974a0994120bd20bcc43b02f128c61a98744945f124c1f54a2d870e148625c8521076917462dc85d093f30d2c4fc4a2b830608e2514c5cb07d5289e072859692f313ec27e87808adb21dc46582c710a50c662b6897882d30be417884eb0575059e0b3816906310116022818a944b05ec16f49d193a20b6a511c0d90575288604b820e943f12041064a1d82d605bc11b4a1b82f608da193c0d9064d23be06c82f491d7067c17c476d917623ac25988ee831711140c541f1833a07c238dc1db0e2f015403b471382d60b62093c5a5024d0cd619a83310ed90a4e38987170e350a36149828d0d21286647a88a9062223421b8c371077a0f8a157c25904ae0be206ec2af0216037250bc3df02510f160b8816d05ed0d9e46088c9078a21221b2c36506c60d9c45f436591be0d9445b471786621c5a50ac051142700e403b46138bb6262418a46118c22184c01145ff8bfe17f401149ed85be0b6426182bc93af0ccc19686e09397045c1ac81508e2f0cb41998716937f0cdc4f645b189c616c22b0c1130295130621989ca859f0b3c4eb4213842615821dcc3b909810e661b683988b43056c2d04447888e26fa508c4fb12d505d60b1817487e312741f88514941f04ec0a5490991c6242416688808b2f13442cb83c8940b04941f148d383c628123e8c3bd06e213a408883e28f97234c47282c111051f263e487cb141e21e40e687d0941f1f2c4394a0d83320d4c17c49bf87960e0a287c46f137d14261478a0a87d714241f5850e9417124c25b420b8122121c1054a0986be066417b451382ca144a503c94102ed01ce02a8072940b1104021818683f311e40fc4a0388820794500c03d030d27de0ef89f693ff079c15049fd8402008a4fdc05500a209fa4f4c9e90e4927e61a3876a93ef11644fac055034d27ce01d807693e301540d249ef92822782389c33d066e0ccc38949ed86960d0c38c49eb809a277a4f4c3410f01279e22e81a493cb0b9c0c849e380a202e24f0c04f04a2277e228819293bb125421649db810e02da4ecc45d1235275e1658884924b120411589248f7b00bc3de420b84ea082a4eac4a50a29274e26182b8932b035c04780228bab13fc2ea47eb900e21c411288c48fb311c427b47d58f9621e443581bb0fa11f2e3e581af038e1f623e5c7eb036222423e4c7cb038a06e40e887c88f971f2c0e581b30fa91f2e4ca87ca913f21d444f8219101d274616f80d90579265e4e88997100a086c3ff4997843a265a4e8c8191102086445449cb836605ca4dbc007002603f24cbc22510d926560df886492630064080474b80820402254c41709510fc61f883ae890b0f341e8804701f5053e0cd8462822b1d1c0a8814f022a12123a4c08701711d1e09b811302990bae27182ea8acf265c2b389608e8b07fc19145298a8214a222bc4570e8e1d1444e47478426087c40247458432201a22bc87108ae21b23a1c213044222a22b0c21b1189115e10a87fe88ab115c22a83e2898b13143e741038ac2178a07fc103001603fa39ec28b093e12e239dc09100451c3627d85808d5b120449846698116082a313c0af0769189626889788bab0d144d6459b833207aa1cac7490cd20e544ca86ad08121d143a180f501de1894313874b09f60554386810d025a14dc2bf85c90b36272c4db459b80c6043424e838707260e4423583d50d22144403785df0046163409c83b5014e052a29bc49d09f625c44dc8515014e0cac0a843f5871a0f8a1d8c4a1096d0e563a186690e8a0e1c3a383e50e9210144ca80df13a21c3408685d5072a1cf426883c90b26166c2c385370d5a16041fa83f1028603041d843958cd2189431380ed01e6008c1ca806f02591756334810d0e861d141c383e5073a04e40a580a70162021c39d828b09420ed42c485870b1e16cc1e385d5096d27460aa86ac932b19a44ca86ac8bab12341ba83ac8adb0c542b685d4939f0e741d649cd810e02924e5c4cb0a152726037810f024d243613a890c938f02c40598022938b0ed406384b89387) (ReplayFast.packedGroup 6 0x132416682cb11f2093442a44c991be21ec16088cc863304cc18c42b18562132230dc0af0b21185e4c483248c23293c54240fd81fe03f416d448387ba120c4ad460f84ea182e0288607812202e2301c6530942197a2fbc7ed0fb60c443f345f58592288c0a34007939a001c3a445ed800e26ba28bc5170fad038607380e10ced17a60ae81550cc9039607286f28bcb002c03b45ab82b61a0a28bc517112914ee20481331316171a29cc15f0d09145e0e58868851b25c4508414d829a145c146869106021acc0af86b5066e26744e0451782b629fc08884d708ea25cc33f414d94fa04342e2812d025200ec037815f021a04a453b85170296053413d8539057e01ec35582fb0a761cfc472849d0e8114ee17d82a5119514e60868517029617d400789c701da1aa228bc0d7027217dc2fa80228487090c46a44df88822602251c3df025910a62a2857b006910961228a3683bf00e402a81df00ed0b5e1fc83ac82470eec1e0803b05ae0402036c12300d90b3e4628807043a227205ac09101690b2616482cf108a0b3442d440b82220bda090c1db024103f606c80fc85cb021c02d82e486fb10ec1be43e7845e1ab209ec1c70279009e031802681c70f9c07142f18462234a0d1c2f103450fbe202862487b30cf44fc437d806e0df21dec511075f261c2e641a183420be218dc50106350dce01c895282430154090427984f227620e2c1c506e61fac0da81bd10e507161d781c50382072444643af90ce21940e7886a86e706b40d98a7a86e30cec4d64315894a0cec28b400f801e0c542f6815f0c410c560ad8370802f101418a400f875e003c00b815f0c05005e00b815f06e50ebe303800f0c6a005c0ae85e8873312742718510803b11ac4c94017803a005c5078a7701710dce0b085e486e3055430342e584f202e2162c89b05c623a20a3c2c510f1003e007839906e6051c31086470fa218bc086864b06860dc4303836f0c7a13bc24e8387097e0f342ef86430b1a189c04241478c8e13f43e8862f015a051c172864a86e7003c2f4815d0c0d0b9629d85e30a72163424e834714a60ed2007c00f02b616aa007c2e5001d0c56268896685cb0ccc19684a2801f0584007815f0bc9003e007839880430c044cd400f8fa2003c010801d002e0b940af85fe85cb0b940af861685cb183c4b085e30aea177c2c685db1312177424e84ff08520c3c2128505021a0dc426f840b06de003c010801d002e0dcc1de860b052e13bc098838706d20f3418a83af05ca18441f783e507b10dce4b085db0b961024525848d081204cc299810d06de0dcc09480df1366050a307c15f0c3516ae0af85ec8aaf0ccc25fc4ff093a1452251c631022e11d6274837087ef0f9c4a543998c82057c307418983ca06221c4c3fb07c50db63c784a10eb507ee130891a827b0b3409e416781be257a042c5db0b96101452285df0b7216342ee8999131213fc20683e5076e04cc19285c702ce0fdc2868317097e133c1b68475010a07ec2aa85570b560e641c484a308ce27144c94a898fbe2a1e06487c2950b040400389a8950703dc4af48538f9a06dc434411d823a214c09187c6823b047c08e87e888ab115427b4a8189fe184a081c34309c6040c4b04a7f82be1aaa53ec15b0cff057c33f4a7b835e22e24b9c3590b39040e0818105054a25ca159ca6d056629ba359c6b3072929e607b899487e325c42c3849d07e11abe1ca815f0d5d295e29b85c88b8b045c27485c48d67057c359465182c21942494c92914ad29662028a789123130c52c4889821e04b2218c02d0861071644881c5111129e61f283c893cf173c3eb412184c6279a014c121005201b22b8c0391399144e1c7802d0a2514962b8852500d9054e4e38152941b0444506494392c614522c8c4a51285156e2ad859094ef0d5c4ab4a758276100a283c31f0a0d038e20380e2932b136c1e84519894a14624c5c98b02852596038812a90871154239483f821604a22cec10d13290bc60b8816d05e110c621889648003114423c824b000110462a38551017a10442ce4285908620fc1c787c4804f00b4013418f850a063a539c10b01da04a24a7c9c704e21d1a106c9190902253c1064a71802a006c05c452788ee020404f852703f52036086814a8a4302bc29047e5901a032c3f24093812602e23f1c80b01961f8a4b7c10f0b45107620a841c8873015c1c6413d887204f2046c10b01191d0e1aa896e842729c43a18213113929c64388881042e21b22e7c1c7037621a2164c5cf10a50b1616482c5059a21d2164c8770592232a2e7c5cf11cd283e0868a0e94df13a417a4a438812290a536c95d134e00ec08044dd89ba13da309c2a50c262582192c4fd064926b627d89ac94d705ec28781ea94d325142164995932a270a4b6c4e912d9299e03081a4863313f418c4a6589fa0a9418c4a6385f60da22ebc5d712c1298627d8510926724cc2ce493984f612aa0d3c26d08b2246a02fc4591272069c02f83e293df27bc0bb4089814a02240a542d182aa1bba019c43905a200cc0bb4a5f886605da000c193000207ea52ec0510e91296e20f82ba94b30b5c3e74a4f8026006405c4255893a09524f2c16b02da07a24cac14d025a04a4028803b1329062601e844103110d061e083bb0201049e07a8126828f04d40848341028d144e218851306f6))) (q (ReplayFast.packedGroup 6 0x11c02e806109d2057c07086650e321c4439187250222044c39082f5065619fa089c11102be1c6427483bb12220e144d3895d00c625bc38e89f302d2282419582a3049a0c941e684f70ad20dd4232899907250386274815f022e0d6423a86710cf219b433d81130cee03fc07084d10a76033c06082f910920984410411382be11d41ac89cb0e8e029c089867480c301741a9815f10021994159815f0c3a1884030405d80ba057c19a833f021a0a941d98319081e0dbc3ae83430ebd0dbe0af836f0ace1dcc3b88a5707dd0dbe0af877d0ef6134429b85c906dd103e120815f081e1d940af875d13821d7c0428760881f057c207876b05ea1dca207c15f1382159c2ed877d0b9613441b74319881e043418c81270656003c341440f82be18cc31685670c550ece0af877f07661d9a18cc15f081213ec22a84e31382103c2ed875f0a66172c099836f09960f443b0876301be0c6222ac4fb08120434093815f0c5e1dac09984550a6216cc2e4836f0a1a132c24683d1079a0ea406f80ef0ede1dc444d8143093a1cb406786ac88ab14dc3b8440f89f61024086815f09c6159c4e086350c66176c29985cb06de132c1e880df10e6052c3bc877b02620c661af8690854b057c3b487950c921ddc3c082a5081e1e4c268831906561672207c15f0eee1da43c082a5026625e4204864b0c9204340938683065629944c284cb0ad60f4429a80df10e601ec0a180c1105d0ece2b3877486df10244ac433f82be0cfa02ec05d14ee057c38887150e461c94271836f073313ec0af83990e3d0dbe27d840902be176c29985cb12b2132c268872107a2037c38e871f093a1a441c389b507e60d7e060814280bb057c33786790cda19ec332840909f60d5c4d28747014e19d4089867709a201744ac41138812121426589591372172202ec9630731011e02e804702260d7c0af836f0e210d7e088815f06de1c6438787230e4a0d7c1a287ad14de13a415182f909920c643f581d913210dbe08884e9111a257453683c101b224a417b42f58e1a0fbc1ea88650b910ad60af879512f222343c9858107ca1e22089c15f0cda011c0af86710cf219ac33d866509fa0d1408b84e90baa176c2e583ef0cee24441c2861b0ce9011e0af836f10021c44400815f0e1e1c8c392849f09d213ec20488010222057c096895d00760d04023872105661344195894312b1011e02b861d0c421c744f98047099625642e4858702250186274811112220eec17a82f9056a117c030887886df057c400866480bb0174072c15f066a039419fc7150e321c942b3871081cb0d6c0af892d02620ffc09b80e509560cfc1b7849f11ee0d141a4876a86df1d3c3a886130e990cfe1ad875b0ed21ddc19f8780866b057c338866d0cde159c33d405d82be017438a870f0e461c942718349081e177c2c6871d0227140c38f405d8226283c086813b06de283c05389570656043409d815f001e29c44af861107760cd443583e300ba0e1427c83b30eb216443c643b38656057c204845509f6270428a849f0e9d0dbe0af879502be1d6c14584090c9619240538789149e1e3c29084a1076611ac2468739025a04a4038806f0c22008c3a489cf07960dba089c13b02be19e4336866b0cde19ec20484e30692103c2ed85cb12b2132c2688677090a044c1b7814a91971f7c05f882a80bb04341dd805c8b3b003c2ce48c9814e2692309c4ff0c252236400888c855f13a415742b18a020ac2457c9e51499184e1a186128b7f05bc4a7439d88b610e209fc13f073a260a1c0c2970c4903e607c83808a0712942df44558bb6172c4ac84cb06df0f341b783bb066a0e7c538840310d61154281489b825a0a640378a1d13fa08ea023c31b07a20f3402384e909ee11bc457487990f2226c49a431988120c62457c93510f1226e07a8380911b043454183bb09d225744d3891101de24a421c8a5b05ed11d6086847509ae25ca39fc4a50e7d21e61dd83350a0629a2439c0ef01ea271a435c4e712b6140c4a2486792461262432c971081d17662ec82da85570274403405d80ba0f8a0cfc33b051216c417d899c82a70d6417a82f90556067c0a9485b89d22832312c49d07e218922ecc5d905b1215614c8a1a8fd70f8c22f8a668fcf12842e645d7847a24741d644c5898a0f8a010c5d7004111864d58992871324d408882a901ba0bdc01189f1040a11841c48328833b06740f547d1892e27723a0c0f312c91cfe057818e8d5b11ac25c46ab894216fe05785cc876712dc2d985b50b0e172c2df83b28a430e1c29044eb89d60bd230bc6170bb50ebe25280af075d1aa6471822110ed0b7616e823b01be28d22e8ca430ba21422348c49d0779148614585208d0b12ac46346838e8e271c0a8467f92ba23bc536464786a60aca224c441089213da159c11112da0aca321c42d092e28aa320c495040608ea15bc3a9047d04d61a3813515010abe08882ae80bb01741ed80930805039615c82b71492131c53a40e181c2039432d463d910a232410f881c859f00dc21d89ee844722dc42482c3115d085e16782170446085440c42239152085e111821710090d061a08a048b5b271c08a4169822216b40cc816905f203644d14089807215c404440a589d20be200cc01900160292318c0091261189e07b812e8c4b16cc25b433f867e25da264c8df10f6) (q (ReplayFast.packedGroup 6 0xcec4ce8370803f057c2fc401b88920c8c0d183eb0bd617ec0af801f001a006c0b68171002a109c2ff811709d20bda213c15f05f60a0430683f10ae60da20d1c1a3064719240af86188347003c0b7817106560c8c2158427003e003400d841b095218cc1a181a30c5912a60b7817106560c8c0af83330c010fae0b58171095217ec1f5856c895317ec25483eb87d628f422484d709b3057c2fe44a982d605c429a43eb8bf60fac224c0470c090fae0b5816f042612340b881470996057c30c861507d6284211cc16f02d6287422b805c842708e4109805c872b1054254423b801e05bc39d4217842e08ec02e423d847a265c02e432589b2112416f431b86360c920a6c1af1129017602e862b0d4e0e540a686508c571ac41ca86b30d5e0e1c35a833b09f6186a2f5c15f02b617aa2fdc62b02be17ea311c15b015117c6311815f0be11a4e394815f0d250d3635e86f7069a1a1a354c6a9116d1c8e1128953042511862358461097d103e26d83cc83e311bc0f840ab881e02ac057868a89bb107c23784e709b906a60d4820e8693163c52c407b828e01ec16442b780de22220c7c349093e063a084c3a7056d0186084806112d111ee23d84a6830708fc11d818312a9179600985e4899f03cc097803d00760b7a248c4cf09210076035801c8ab7127c530418f831e16c228cc55b131a1462152c2a30549147e0b8851e8a33138c1a48518858b127c1a482c511ad13ae15684ea860f057c183451584da14522a8c2610aa101ce0eb8072871328c41c4413f803604fa1e2c3c502a500861998020868300ec1a0455b86921cfa192c50f09ed0c5e00789c685bb13ec099832512b2292c18b82a3099612340fa82dc831f26340c7425384a6156c1da47098566100a347c68f02be1c921f5c96307d5158e3ca815f0e110c362b1830c8e27136c2d3465782ba19ca2f4c15f0bd10c1e183865505f6195a00bc6cd0df6005c36c430786060c1c363470189f613fc375440b89d2102a346c70102be1e321ecc72302be1a32149c29307b11c4627186908d13014c02b891086bf11942d341078a620d7a054c71d02be1a22002c0a908ce041c002436d937216ca089c11306d91c3638680cf01a21eea386c80901961f82356c96314950f661ec89e90eed0f661ec86ac8b5b1d1c2d646ad937e1c52341c49d0cbd19fe0af815b0d1519a64b883708cc31274284464d82c2198219ec33d0d01192e37a81550e4518d633c815d0de918be41382191045185e30b87b88c431c4c4bd46178fb608643e644239006205c3dc85131029087e3d087a7043e1e621f7c87b11460864409439988460e6444541d387de230c45b81d30fbd07660ec803d0e2d18460e988e28823072447140cd819a10421ddca8907760314415400784d2001a2d1c0530b45174e0dc81b511c1173e035878688470e6421188708a0b14143fd80c50f7116860dd88e28b33110449345918fb61fcc10e87b88b0306bc471456b9142238c10d88768ad315a44f3888e8ad315a40d885cf10ed15a63e681af0fd1145602d8606890f121c28a88e1035e21fa2b3c883043622aa2a8c05b0e9113f627e89008a771f343f9821b0fb514d629a88750586211229ac2c10596214228ac515090d145e451887b043623d228ac1bd036621da282c0c101961f0a276c4ed0a2d115622a889689fb21fc10d88a689db1f540d981bf0f991226411821b104d121e44a88690392223a22fc87d0436229222ac8690436221a211c1b10fbd1046465880680e700f4039440f81561a0202cc0b700b224aa066c0cd0f72030c3e140cd818e03343fd43f780ee25bc03c405980b202da000c55100010fbe1f787f1039a23821f7c1d1039e1fa21ddc0d1150d0ece11089008733214c0e181ad0fad091612289de870b09a4255436f84ba121c1b7437f86fe14a43de437f805e24ea1b7c2290cd10d1e0f3845904ae27c21a2c05100ed0cfe208853d02e90cd622981e513410cc651f86f6865f0cbc4eb86ed066e1b52150c21105410cbe37186f706861b5a193c0af0de10bd617a8327065e0cec37643278d760ccc36243198632127424f86c0815702ac05686c086331b14250870285f30cc437183470ded0bd635e86e3068a1bda176c5a10d0e058432641a9835224ba15ac41908461262159c4890a090aae0af81550e290a964b083430c2d02161c384fb12c20d0c30d8084850703ec52a83268343204443b82191141049e27d83f6808f057402340e589da0682023c155008d038644082c111a1022606c874a808f039402382a5024e057c04487110e461c8438683e50e390226108810d02be038404e89a708ea022414141278776057c1558723081213ec52185c90ba625c429a83990e2a04444d384e912ba049c4b780df013a174403b8143093e04cc387885b0e310aae44680e18422057c04e82ab076625e42e8849d01c21d8c2b387708557057c53b8a0f000e0a0a152c15f0cf213ec0af85d1093a19d2141c1130956206a123c8831036086445540e582aa057c3b4804702be1c9433d8247056a057c33d8725054a0392123c10d02be283c53b875b0f2a0a0c1238793145e134407385d30b3229643c442478422049c4e6829d055505a6123889c808f05540234113893e12743aa40e186fe1dea030c5dd0abe0bb2023c15d008e01760af8394808f) (ReplayFast.packedGroup 6 0x89401f81db04ae0a7a01fc03f11fa0dac440890108662064017807f047a08940b18897009e27844f78549057e14fc28d859f01aa238c48482cb01c2216448b803b053a082408c403f910224042198819005e089447181c9007e111e05f87f2807f238c440803f0e36225c4f782cb1212111c42c45a18b42225a317c1cd11c507460db81d1112e069c4804187807a18bc0eb8415030d1a561d488fc8933030441c42cf8f421ebc3ce87b5059e1e8a0e9c06303560a840e943258072021c192409380a2024a06dc09501b50ab61d982ad05b51136238844c801f13a4007447389021262158c2b10749107e20c841f08e50d2e37b86d706961a1a341c03714bd0c7618e88c48803181408a420f890218c2106c40107fa0c7c10640f5856e03d20c5c03d0315036e06d820e8cc3004c04b890a81eb03d4330452b821a28e2069c52b01a5046600d802313a613a408c466d885a0bba32ac8ad04322072322c16b02de084a317c1d713e9052e086814b04ca24b209cc1390162052a2fec837104a1f0c28988348adb096c11e45678ace241a214c5fd0e1100ce43f88fb120a215c21480328a6b14d42b641bb8fbe06ec45b461591821f7c461851311150e2630a815f0c890c960288022825713a419281110256135c15487410816075c01e86b500aa0e22308c06f004517d60ea8263053d08563d28799042a1e9a2f5c2730cd916ae01d80228abf211c10c88448a4b1a0c33140f781ee0f3a27fc2bf028e24fc1644431871e10c4016852485a70b4c51144c7902e030441b4489891220e2233c9010c221fca1d7c62f0ff50d5613986ca865b095c2b4416982d222fa13bc0470d9509ce0af85ab0caa057c13983550d8e1b4c0af86b70b62177c2c686cf0d561b32139c15f0d9e29dc364815f06aa1b1c36989610bbe16e424e829709720cb4312858d00361b44284848f00421a5414c859d0d9a231c13982770b9a119c44e893311150d560af8355022e20040a886c9014e1b3c3698333097e12742ef858d0b9a1b321aac15f0d9a057c1aa86c906b21adc19586cf02be1b4c27f83af13a9124628f855e86ff08641bf44578a3e17aa1a6c2bf0be90ce619c834c86a71014248419d88de067208cc11906a50ace26382b282f300dc0bc405b82da016a11bc457046d147e28f801a802f057c00b43c5822e0f1211fc33b0c350896112823e864f1e0c0af86f88643011c37b41b3864e1af2022c2d3008903fe164814701fe0364242419583660652159c321056517a602386ee867b014411d433982be0ce419e86c486730ce419d868e84431fcc3ef82210f990bb62f482ec8e8b079c14f405b810e016c011474185520b6239fc9d3112220fa161c73f0e8222ec45982c310991d063a087450586213c257884a8e8b22e425788bc8e8322d425788b08e7f1cfc25884b510be236c16188ec8e7f1db439f82c310ba12cc430473f91b212cc46e44c3898621ba330c0ef0045137620a84dc86db0db4330465582be058432a46c98d92057c3af473b888a1262183c4a907590bfe183865b0d960bfc36b4729888a0842391c6ff093a1be22afc3bf0bf1040e36b86f70cb61b2c08186e2837706ec44542eb8bba157c1754211842224da0d2c211034916fe108872280bb16fc02e41098212017216ec2dd00b91c9e108891e883b084420e46b584222802003c211000d0ad610882b48d6708444a846b1944a01721c4c38900b91abe42a805c8baf175c02e44a989520172353c21110cd1906320805c8033084400c420d84220832328c21112f919261088a1e86e708441b94571842215c22e1c2110b85190e1088946885710ac02e463184222522315c74500b9062e108818a808b084402246218422280a30cc21113fd082e108820a8c0b08444e645ff842224522fec21112310b5610882d4892b125402e4235846a0172119c23300b905f60be805c8303060402e422d845a0172118c23100b9028e051805c845f08bc02e4227844e0172115c22b00b908a6114805c8407080c02e420184020172103c20700b90286050805c82f705ec02e41878422061a14dc21105350a76108829c847f08fc02e4497892e01720bfc17f00b906160c2805c846f08dc02e44998422126214cc29900b907fe0ff805c840b081402e418383060172175c33705d50d4e1a988ea86b70c5c1ad859c8b2f13ec2cb4317821a1d0409482b701da0c5c2fdc727004517e61f585eb889213da18dc8930fda23c428988f28003151c000400f801e0c6a0c1c00f030516fe007864282a7003c0a945ad801e16b2287c00f0c4104fe007813e8a03003c4394389801e0e22254c00f0fa10f1600783c48907003c4b94449801e256a221c00f090510b600785be8857003c53540f1801e03c2213c00f1391106e00788ae87d7003c2874115801e04521d9c00f12f50e96007842c8047003c011431d920e0a0e2598900834b106c513414d91c2053443f40fb90fe0ecc461409784d60692046c2bf008d01ee15f82c9028e036407d807b079a003c15f801b0592051c06c810f0c62008a03dc00f057e006c164814701b2043c011807b0f9e1404141831d001e0f7c201808d012e08f218ec2c9057e051c03d87cf0a020a0c1ef83a48507003c00d831d126a043c14142fd8886294217bc2f70d360bf436b42f7860a0bec34b41a38512)))) (q (q (ReplayFast.packedGroup 6 0x56436c4135820a057c30481350c26259c0cf80a90262132c35f880d0a020f420acc1590209058e082815f14f20d541f686130db205664468622828305840824137855a0e9208ac159020b1bbc023810505161e2419384a5015e09542d984b70e7a10bc23285c90b261bbc08a8785080e0b4438e863b0c6e1e1c27d8a0b091e04dc2ed85df0b1a0ed41e983d7071605043b785190e6211b40bd85af0bb2104c15184cd077105062d387430996171c3bc41378b6217543bc87430edd0456377808d0ec229e432b41058ea61bbc32b8789022a1dbc2f4810505a21c743778787081218e453b895f021a0c5c096877901be16744f9805102660d0c4b085db0a6626242e5832705ba050c24e8577018220ea08ac2d10e3a1bbc31c84830cad04163c386ef05a21c743c484fb02ba290c33985c914ee11d44b8877912c21dba05aca1106060414175408389d2045c0af86ff09f6020c23a80b48107057c39186ff064e1afc255833b0c361ed44bf4005800a0574002815f0cce00140af8731022a17c439983870e6e13ec046872b14f21cd40aa870b12be26ec2ce80f306560d1430d8a0f0d26020c24180850e590456002815f0e71012e14483b0800b001434d815b0cfa200434d86a50d3e056c33e80830aae05842ef864f0b1a1a7423a85030d25001634d86a5022a0cdc35184fb052e05843278a110bc615d42ed85cb14c609cc53c86a106a610141db85dd1332163c2f084e3081a17bc2f9815b0cfa259c286895f1376133424780df00c61a744f9869f07ca0e1c025869113260f1c0028584824300e401e8224823f1ab4508411b86ba0a4c264411983d609bc10941158d2e057c39640e985be0f3407e40e1841e1f6423940c78e760f9c23e847f042a100a061c493000102f60858022816b058432e409780021154289845e811308dc1d5821280b71d1c0b6805b0229020e397815f0d3101fe1f2846080e70bbc1328746807f05a4445400794ba0144303823c800703743084001800e2314001803f0072001c3228001120e01cc41c8051064a29744ed813704f624b44d84073800e0324462403f800e231400089071032085c061860f1071001e003883900020e144834007812e0004483836f115200fc44b8165050201cc15081ab000e20e406282490fe6186401c81e1053a2404471888104ce113c21988f5017a05141b182e70a9215342b7834f06a207dc50c831302e216b430f857d09c212dc2dd8510800f01cc0008007120d01ce01f889700e61fcc11888810002241c1b788a900fe20e41d488fd0b020cfa03fc05104d21d22039c001120e03141c28838807f000448381210fe617d403f845d05ca243411e400180021fcc01f80d111890006000803f09360384041803f016a00044628073112e07641414073907222a423c80730002126c2288089126502d600080b5045a206401f80c681c3079418e40c7819e231205ac001007e126c044c621063900fe01f87f30002031406588391032021c2e0403f800200f40f0803f10320d1424c4073835601cc0448839000200fc04bc0c1103101ce471800100e6010c46281ab039a06d43f98717112d01ce46281ab000205ac10b80b50fe6238c0e781b51202225c0c4862100aa01cc4fb8459012e27c408884eb030502d631788c4811306ac00080890fe602d406388c503a2085a063c0890fe6031c4a685a0818f022423340b58c5e231417881d3046102260d5808380020144027c03d00ed00fe15082308003220401f80010356013c3f980510106089411e825b053d020e0d58a12809f072c0e181b1011100060008213007e013c28a8896809f013c05a80830fe502d60008225118a220405a842481070004041803f14ba0892041c04f00020894109803f110209b4138889711ea020c05ac5490a7e046a041c8c508a2090c471404f807e000411288c50ae2000e06887f28003000c3f9800101962062000c04f007e220414e811b045214f445480010aa2225a027c88100061fcc015803f0482098412d8897047a27ac043804f0a91000e01f8051000624040f38a130ada1d12001c03f11c6020c440800305421c9c14e81db11ea096c44b823d049e15241d4853f0d0623f2001c881086600fc471808300a205cc29e85430a8e157429780c7053e076c44b8001049e22a447a8091045202d40a4881901c200bc001885881c3024402887b3007608ec06a80d911a20b8c153830f0351000e06f811f028203a41aa80d500060b640ca82e10b29031e130825b112e00044544089918a24044a688968107014444082bf01c20b2c00d88590076036411d8325047900fe41c8083118a00fc06387f2809f14fc08d83a911fa238c21d817705961acc42c403f807e00e404188c5107222040448897009e06b412285490a7e046408dc1750d29046604185be811300fc041849b03be0c72041c03f1072220403f87f30072022411488a90106155428e81190e36225a08cc58113c1022603f87f3007e20e444083a9054223f40d581db11c600dc21d889713c227bc2a482bf059603842bc885901120f0c1be407f9072018c06287f2807f20e440c8447044a00fc11e888103ce0d1c03c85e5083e225c08d8619053e013c128845103fe096415788f5057a234417481970a9a159447180e1035e0c2201fc8811202104440c8447047a) (q (ReplayFast.packedGroup 6 0x640134029804e00ac00c80250052095c14e402b804e00a404580fb004a0a840d581dd00561fbc3e687f50fd21f5c01b843b053a096c3e189ef05961acc3e3402b804a00a401380fb053a096c0b9829d04b600ac062882280570a840d581dd053a090412d808b018a1acc0158835104a20c4410843b13d60b2c503402d8d82057c3aa4029805200b401380250a76159c14e804304820a840d5802b0002086c21a808704c2115402689df0a9214fc2b5817705961acc423402d8f9a220c014804301f621f40148033004a1f3415081dd08aa06ac026829d0482277c2a785230a9a15942b5802d0e4e145c173806d00d20d8c18540338052000425784fc80530eac013c035010201140148027017e208a013c09b012e00cc0148045006a03ec0408027004a0a8414e818d017e095c12c825d087620943ce8831106620ec0f7824f087a152429f817705821a9c106882e813700cc040802503560cb414d4033808a00d40148081017e0eba014c045012e00d407d8081004e0094492813b0482098406e8265048e0fbc15081ab0052086401988a513d610ec2a4853f0af2068409e817706fa195415f82c107860bf444f40298356027404d8863004e21f4436886906d611e4026845113d615242a6854f0a5a154c2bc851b0aca148c0d081fd01aa0b9c187831110ea00a403480eb0afa12f415d82bf061103ae21b8377110a245c12682bf01d6157a014c37b005210dc422824d110904ee14e8024808b009402287fb0276098414e413b804a03ec09d8195053904ee01a80810ffe200c0d8804d012e009402287fb124a201407d881508761e64013843d0c86206c22884790496064c2a4853f0aa605dc408813d05960b0440e87fd101e093418781fd00fa1a9c278813b00b1025e0408097047902060128191010203ec150829d03c6065612084228323032c01a418d853a02fc12d8834810300940ea82a0806b1ee404b87db0102185c2c880fb0fde009415081ab03c607543f887d70fd2113c14e8241008a1f0c32187270fea1fb423c82e7032215242a9857903fa0c3c01a85f6808b029c2824035808a0b543e380350fed05a624e868e81f70ea401283a701f608f40b585c300920a74282891d0c4e1c9c2d682ec81f70ea404bc025053a096c2824043818a1222020c31902be044a019c8870432200a012c03307560092019c3bb004a00cc0218604806708840688213004a00cc2ff88c70002010425780fa8083059401282210426022c3598849000221c41d488c10d520b2c51d85450af60df427a836680670e640f48004804b062414787de8033020c00c824105390066041801907460eac00083a9012e0dbc48780250082063427687f10f622254481887f10ae00cc4f584350a9214fc0bb82bf058e233c2838916812f13f404b853a828b00fc0b5823100860a7412083ab0002124c1d48605028a099c0c68168828b18142fe831b080205141ec418d895e1fd444c851311fd00fe0ca818d045a08d40008159032e230c445889d089e11dc499882b127200fc1d48614832f06540c68235000212d406887f0832b0eec14783ab075200040ac86151272082c01f415982b2231c25a8902831b07b400841638fbe058c461418981a2032c4034183807625720bac26d019905960b281750fbe071c4384175839a07043e641658fd221dc0e188b6826b043409a41518ba622520a6c1cf037a222a02dc8e1116e06e44474011800a0a540a680110072077c27983f70f4e1eac3d182f1035e1e82008c14d000a0a5400882ed09e6269c251805a802326ec0a68005052a00441ef83e1022e016e02f81bb05e215a2008c14d000a0eac00084f502a2016c0028569129a00420a8c3bb02a20bc414f825f0ad105361d58001000a059401c82950132005c38b846b1186047c0a64165852a05d41dd88c3095e059413c88c682eb0a8414f823109da09841318169095e1fd40b9c0c5107505a63f880c5106d059625a87df037e222a08ec7b1096a1e9a02dc2f10b32137c0dd84b10fea06dc44c4011800a084c2b484ff034e11643308011127a04742f5401185be0b6c020801100b5058e1c788c082b312c425788c282831fd447f838f120504d617785fa823f0a841188816822b18f445b82cd10e104161c3801681bb09d41348236816b1c7c0af868a81531c0c0af878e81071f240f6800480c30ecc2d3404b8dce057c3bd4021838a001200bc017020a057c37f4017820a057c041801700421b6419b8a110bc615d40a0865d14f20d5414b8a62804304140af802102821972010c159002f04140af808300421bec05a865d002e191c4ae88010d7e0ce406f80a90b52127c2cb85df04e61564154840b031a0a1a00bc10502be02d432e80830db2047c35f8017000a063c18080a700c2244c0544017820a057c08f86bf01061bec20286d9022a28442ef85b9016a197400b802101ba182451982b702f6008c10280a1064e08f4246804a823f04140af80b50cba008453b80a902b6041208ac493023d02d6082815f0106008408a80a910021b6405a82a3026a1afc1ab89a5064e18ac053836c826b0c0c0d14083820a057c37e4021820a057c37e81410cba04d4082815f0dca182404186d9002e0084002835b0c45020e082815b010602a209ac10502be1bf437281410cba29e41aa8163026a) (ReplayFast.packedGroup 6 0xa640bd80430d62135428783eb148100ae0af802702aa1c841f2815d0cca00ac2de8583003a0152015c02702be1c9414a846b02ba199425c849d00a9009e015815f017e009c015801701660134204800702be00dc4ca80f901be05742f3866f01f616b427184fb065612b434883f10266041a01bc02b004e05740af86770cde03ec27184fb010a1a4446480288057009c003815f00561d3c00b8093009a1d6c489804109c613ec05383bc805700ac01b816b02de022201bc02b002e043418b8005052a11ac4af812d015a03cc03b880d07fa168c27988c28057052c1fe802b062e0a8401b80f312bd00de0a583fd00560c5c1ff8073021a04e42d6802304b229e409685a309ce139425480110bad00ae086801508420e341f184ef0a3d009e0338117091613a401b80b306b217141e289cb014a0394002803b007a00e40fd802b00c2009c02140b3800e057c05940678032045c2458037000e057c06480dd000a05940c080cf0cd60a5403387de81bb006408b848b006e001c0af80dc8193006408b848b006e001c0af80c901bb011405940c9822e0a7c1ac80a501ca07ec4e540b382ba19aa01bc15f000e11d44cf87570eb6045c00f859d0656101c4008029026604a406f8093008212fc1f885df0a62005c2c6814301821732013c0270c421ad401b841700c2061a013c2df004e0ecc24080888163111435a4055808e02c44af8017012618fc07980b1137602b4406831700ee0ff439980550b4613cc2358037090e20dc060811e8163055438f40ad816602c44dd895f14e616aa049c0070059023626983cb060d012e093804c805300a40b0815d0dc500a6073804b026e013406e849d00522484195859d026205540a94029811a138c01483d5002e0e1c24e85dd0bbe26642c6801d076a140c00280ad029a1714098408d893a04dc00b804d09f6037453083bd0bbe178c05380c9015a02bc2dc85750262053425c8475138611ac014808d06560014531835b0d91023609b86e301ba055438c810d0126054402683e5011a14dc364857f06b60074002415385f204c20a8c6e902be1df20a6c6bb02be1d420a3c51f0bf1051610e852681ff0afc07f40cf89d2033a09ec25702e9036e18f80da8277002c33641378ce2057c32c402980521daa098c5390e3104ae33a815f0cbd04163b8815f0db503ee33d815f0cc503ae3bb815f0dc1039e3c0815f0dd9038e26c862c81bb18cc0af860081ab18fc0af860c803f007c31440cf822e054a05dc001047a12bc0f187f0813707fc1944007800e02ec04d40078176001c06780a901aa012c2ea85df0b720d7c39e40d59002001a067c4cb0176057c067878b008e001c00b83e5015203542c989710baa1d0c02540d5880e02ec0af80e30792059c33a40cf8176011c26d815f0ac202fe0ae8674817709040af8113095602fc05780bb107502fe0af8007002e1aac290858908ca172c2d3804d0996102440089790a15001e00380bf02aa1a3c2d885df0b1a005c35580b48127057c53c80928137055405a4093811a09da003c04d02ba023404980bf0482057c04d810d1226005c0898007064229e43c9409b817e057c33d85b101aa19ca049c017011a0f0c14580bf0482057c06784cb01ba04344898a4f0226001c190878f025a1aac2678a5d0126161c19e85b30a12026c25b4007814e0a2c120815f09c616c427d818f0bbe174434880050b721d8c09684b702f6123400340dd82be0372067c0bf02be033c06ec67b0b6203562ef858d0a0619d2067c3e5081202fc06785b10bb6163c0b383c8819f057c3c7895f0d56037c1a48588817f0aac0af804d011a1d7405f815d0cdd02fe3bb828b0c5a09044af810d122629e453980f3025a029c2ce8a5d067a024c3b8832b06da189404dc48d0bad020604087e4812f085c11d80cc811706243ef408781a2033c3df408181a2033c3e0407b828e01ec262407f894202d2036c2a103c2006202dc1e10541013634680170ac601340af805b00da1e44290850308ca16342ef85b10eea1c4c023406d87ca0134203805b0ac6057c29080af0a06119412a858d0b26177c2d885d50eea1dfc2d384cb01c60f2433c80df01ce04ac3b3405b809a057c3ac805b008e01342b1815f0eea05541ec838900da1dfc1a1808114f20d6c3c88005002e173c03f4081809a057c31a406d809a057c0aa83d914ee18d202dc05b009a057c325405b809a057c3ac8389090618d2026c6f50c9a016c34686f502b60f6440086df0ac6138c02686c3062a177c2c68503002d016e02686c30dea158c380868d020a08fa026c6f502b60f6453b86eb009a001400b806b0ac60ccc02d8a790e0a0f94230868c80b71bd40ad83d90ac629dc37583330e020134002829106aa0c141b4857308ea25c44b586de809b1bd40ad83d914ee0e2418b835508ea1b7c37580170ac6258430985df02620fcc2c6880d014e25d4346404583320a640bd80430856067415640438406022201bc05b029a054446140358766112415840338426009c101402b88b205b411b8225090210f409b402183d60082013c225004e08841b98212804f018c00c400380e2000a012c159000100660128019004e0bc415081d503560512014c15f0da9006601280290032098c14e401980320094013802906de00ac29d8643008500ae21e82108033))) (q (q (ReplayFast.packedGroup 6 0x60c03b400d803200240018495002e003401e822f0466003c35780de801f001403b846b052a27ec49387a8801b0f6c1ee80190012002c0018a1700760d04014800d008a01dc028879d01821e62006c01900060efc00b80090016285c01d83db07ba0d0401484a907fa0fec006809b05b6033c27a800f08ba008414c8267000a11ac3db4029802a05bc3578076801f0f6c1ee8463029e1c5a006c3db07ba0064004800b142e0d0415f803b077e09040018495091a018c00b81710246291c25484f7028e0c3c0ff845308ca001403b87a5052a014425d85bd0b0604c400681f90aaa15040bc87a0801b1e6c060879e8017000c24a8079001a0a6400583bf0952066c21580de8017000c24a800d089200a403c8299015e002c01d803d0112003c0f5859b13da09ac1b280f68053000c03c8299001a0794044820100f500260018019092a00a403c800d0892013c02c81e5015e002403dc4f5019100a601484ab00821ed202cc0470e8a1e9a014c0470032000c24a8017005201bc038804f03ca079c04482390c1604d4055882a809f00640018495008e013424684570082132c25b8a290b6900a60238005009e0a7c23582391016112406085a3105a26a403b4019802e000c01583ad139e0fe402c8029000a11ac14a804f00320a7c4f1880b018220b200cc017000600ac1d683f900b200a4027839b139e0bcc00c404f908613d40878125009e025a036c67f0159006600c8239024211241fb4019800a11ac0a58019098d00a602c807100de00a4001802b075a0e6c4e782f300c20a6411c8225004605ec0858129089200941ce834080c3278c40684ab13c60154089815b00fe018202cc079001a000c01583ad07360fe44e78449015e048414c89e30956010402ac83b0182206a014c1e503ce0892006c015001a01d200cc0b700b20054224400f800607fc14c80888007006402a8003001e027c01484450162075c06384730e5209fc13e89fb011e052405b4029805201541d0800f0006022410f84810c620ad416d820d0a0e10a2014c055001e000c00c818b01f202242408631051e0452007c3ab00a9000e036809f00aa10740d283ab00060a8423d824701ba00640b0815b020e068415b807106c60fbc132813502d202d2001c055013e095c0b782a1074e12041078095005208241e6800f09021944107841d02de025c0f780e1007610e41ee80c300f6000c07c4095841e0ad412b825d04b60a840d5830f0c9202541a682cf0851027e14e828f00821a12041c09f0105037e510849081b7058c25981408193025c07f803b01f2030c34480f0818703f404b40bb889211bc1fa40af8b4601d2015c02b002d01ee15f807b0591027e09e8236812f0b2416f80f880b7002c009883f00e900be02e86ab015900ae0158109050200bc0158375074e0ea411e81f500b60a64002846b00d604c44cc85b701ba12e202dc0ad070e0134081805d0fce12842c5858d04a626642ef805b00d201cc03ec32b0192255c06f405b87220f542ad8066805f00ac1ba83a70752042411e802f000a0a7c235806b04b609640ff8131005215fc4b8850500f2270c0ad80b50aae1a3a017c02b074e0ea411e81f502120e7c14c805b005e0584024402f857e0a640b782b7146629cc11d80230a0a04d403e81e703b602ac41b88250ff6208c260802f0a52027a02dc0f90956010401a87b50566036c2014049852e030c09580a5070e02bc129833b01f500ae1ba816b08960124093854b012e013400b8383074e0ea402d8297005603d411381e1017601a409bc12b014a1aac2c685df06e203ea05dc0bb09561fd207ac807031203043ef89b1105500ae14c86410312112401587de80b705ac03980ad07d201a41c383910afe161c355815700ba016c14c8641042e03d403a84490d1103d621680cc811708d4119808a807f00fc17283ba812f112c0248383024e152c07c83a70752025c1e5816b12ba20fc213812f09ea1cfc0f082c3042e0804255409782d60f4407780f5056e025c0f081e5042e081c22b4097937a025c0f184f6824f005c093817b06ea04dc2328005052a01ac09889990b6e12e40a1c10702c20372099c00508d604ca09bc12702f600142358079026701ac3f8413187260f4c1cb41278896012453c8382822f0a5403587de800f001c0a2410d800e0d2a083c0070a49040e00381b281f3001c1aa40f7800e040a076c00706fd039e00382fe81cb001c17b40ab800e02aa06fc007067103760038330819f001c19740c9800e0bd2061c0070c05027e003809e817f001c35c40b3800e1b72056c0070de102960038652813b001c36b4093800e1c1a043c0070d89021600386f280e7001c32d4067800e1bda030c0070d01017600386bc80b7001c343405581860132023c007052e0a2c35e40398a6a08c41114035808212ac3e54027810e1f8a003c047000e01342498001051e005c00c809d004e0afc0af815d02aa19941d583a7100e03dc40a82a10c32016c39083790356205c3ff8811061a297a003c01702aa001a015c68900e9001e003815d004e057c53c8664800f009c0ae815f02aa199430e80070e1e00ac002817b0532010c0228725009a1c5401c847107d611bc01a84d500520a9416d40398c3a00dc07980ed053205ec02181f3148201bc1d9802308ae080420c805c806f) (ReplayFast.packedGroup 5 0x125c00b800d001e011c00a829f003205fc11e4019800600240158497000e005c006800f008e005414f8091044e11340018009002e00ac24b8007001a003c16b84ef128202e200ac497044a05fc220800508d6230a007c497001e096c11284410049003e10b823d053211040c2800500d611ac1a287f0801b10541ca890d04d2085a003c0030056002424b89cf002e001c11e81f5044a0bcc006800505320e54007801502c20124406804100c202ac14240158006001c0048497044a00340028299072a044c02a400f8006002424b8007044a003400282990e8a1412006c0170006002424b8007047a089420c81ab00d60a7c0ff825d001e10fc1a680f913a20abc03c800c801f005c23584c6800f000c0158009092e05fc2208005001e089c00b829f08d6090408f80c1107a21040038828801f000c004817f000a110400b800b88d60a5446140078062001a004c00b0012000c00780150532062200ac01700ca01a40d580030056010425580150862009a00ac015008e013425c801d0b66021c1468018804f032c40f401d897214842d986690151006605289a7017d0056017805d00e616344d385df013a16c4033400f801600240078003002a263c25582990c81005600180190532020400a80dc803301043fa400f8012002c001800f09560a6411c864101060334253817d127207c438685ad021a005614b87de801f005c004800b001e11a4001802b002a0a6406d4015801606ac00480030056010404087c10f2e03043e28015046608ac3e980ed0fb900561d689cf073602e400a84491281003e0018027053212ac02087f88017005c004800b000a01ac0998927001b050c3fa400b802e00240978005052a11ac03580030056269c4de87e901ca04b425180f9021e042c07987f109ea017c28f8023139e022c2b440098032000c24a800900160034007829904721124038803b005600a40228023003a29b4100847512ba044442d8a09079a134c1698088803b00640018495001a00ec004800b001e0a6411c8071089200a4022802301f20e842468017005600f404481e503ae13dc39f804f079e023409283410272116c13e827f06560d74053808f013613e4036801d013a0e04075401d803a1c44033401d852e0072027c10109ba04a423d813f0a5609f2022c10b107e03bc1f184dd087100f610083e703fe008c09d811a80530a6411c8a730d5e0804011401d85f622da007c003092a00ec026848d002e00142358295097616cc2de89710b06003c00e83e5005201dc2d2808501662844049403b802a11242d1402992ba13a401d83f6801f013406a80ad0152112450885a3020a)) (q (ReplayFast.packedGroup 4 0x10425588c70462001407487b509ea13bc0578140800b01340028161026d0016023804d00e602b4081832100d226e406940018002001c1d580030532191400580a3001205ec2078037006603a44db84d500ea106a000c007075600040018299001601340d580a301f2001408e8025007e01d405780130bda139427484ef090a0ae407388e700720a5c2688084800b001c00180f90532002c00b80a3001211c4002807503ca17b407f84c30a69002e00b800700060eac05180a10012002c00d800d0532003c238800500de079401180430782042c05d400f8532006c0d58001023a009401f8119056e05fc0118045107e035c221400d81f2006c00684650956010402388c702820adc1188023006a036402d400d8082011c02684b90b66161c017801d00fa00b41f880868017001c1d580030146028453982b7004605c40b6864509ae0a643a484ab01c6007c489832306c20b12004c0030055001600180070012119400283ab0c8a028c050802b09ea0f3400580c302f603e400687df052e0c84039804b0109003603480c501a204ac0838a2c801704b415b80bc8013002408b80168013000c00480070356028c38b807700a6015c010829509e61e9c1f14009835600240018007014608b400b871704fe0cd40054009942a001e00380030012) (ReplayFast.packedGroup 0 0x380110016005c00380030132028c0048001008e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14999 : (runProg 6 (evenMask 217) (s14999,get4 s14999 0) p14999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h78 h92 h94 h102 h112 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u112 (R u104 (R u102 Z2077 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2086 102) 104) 112)
  have good : Claims4 f s14999 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6939,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1071,(R u109 Z2327 109),(R Z4146 u78 78)⟩,⟨⟨(R u1 Z200 1),(R (R Z7457 u30 30) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1201,(R u113 Z2714 113),(R Z5059 u78 78)⟩,⟨⟨(R Z510 u78 78),(R (R Z7787 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1418,(R u109 Z3150 109),(R (R (R Z5176 u78 78) u103 103) u126 126)⟩,⟨Z926,(R u102 Z1775 102),Z3654,(R (R Z5716 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7044 u30 30) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1108,(R u113 Z2514 113),(R Z4216 u96 96)⟩,⟨⟨(R u102 Z283 102),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u102 Z283 102),(R u102 Z283 102)⟩,(R (R (R Z1253 u72 72) u96 96) u120 120),(R u56 Z2797 56),(R Z5082 u78 78)⟩,⟨Z579,Z1510,Z3337,(R Z5271 u96 96)⟩,⟨Z980,(R u104 (R u102 Z1972 102) 104),Z3735,(R (R Z6314 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7163,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1148,(R u113 Z2552 113),(R (R Z4564 u96 96) u103 103)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z7653 u30 30) u94 94),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,Z1309,Z2916,(R (R Z5108 u78 78) u103 103)⟩,⟨(R u16 Z682 16),Z1584,Z3491,(R Z5463 u127 127)⟩,⟨Z1000,(R u109 (R u107 Z2141 107) 109),Z3854,Z6728⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7287,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R u113 Z2617 113),(R (R Z4919 u78 78) u126 126)⟩,⟨⟨Z471,(R (R (R Z7736 u30 30) u92 92) u94 94),Z471,Z471⟩,Z1360,(R u43 Z3011 43),(R (R Z5137 u78 78) u127 127)⟩,⟨(R u16 (R u8 Z794 8) 16),(R (R Z1623 u96 96) u127 127),Z3579,(R (R Z5608 u96 96) u100 100)⟩,⟨Z1027,(R u107 Z2240 107),Z3885,Z6821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6974,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1082,(R u45 Z2339 45),(R (R Z4154 u78 78) u100 100)⟩,⟨⟨(R u65 Z225 65),(R Z7502 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u56 Z1210 56),(R u113 Z2725 113),(R (R Z5064 u78 78) u100 100)⟩,⟨⟨(R u43 Z531 43),(R (R Z7792 u30 30) u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1437 u60 60),(R (R Z3180 u30 30) u64 64),(R (R (R Z5192 u78 78) u126 126) u127 127)⟩,⟨Z933,(R u43 Z1792 43),Z3682,(R (R (R Z5760 u96 96) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7102,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1124,(R u113 Z2518 113),(R Z4382 u96 96)⟩,⟨⟨(R u8 Z304 8),(R (R Z7601 u30 30) u94 94),(R u8 Z304 8),(R u8 Z304 8)⟩,Z1281,(R (R Z2836 u103 103) u120 120),(R Z5089 u78 78)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z1517 u94 94),Z3375,(R Z5330 u96 96)⟩,⟨Z988,(R u104 (R u102 Z1982 102) 104),Z3767,Z6474⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7229 u30 30) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1160,(R u113 Z2557 113),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z7658 u30 30) u94 94),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,Z1316,Z2942,(R Z5116 u78 78)⟩,⟨Z764,Z1590,Z3500,(R (R Z5471 u96 96) u126 126)⟩,⟨Z1004,Z2178,Z3873,Z6779⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z7402 u30 30) u94 94),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1184,(R u56 Z2640 56),(R Z4956 u96 96)⟩,⟨⟨Z480,(R Z7745 u92 92),Z480,Z480⟩,Z1371,(R u124 (R u107 Z3035 107) 124),(R Z5142 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z1647 u30 30) u64 64),Z3593,(R (R Z5616 u96 96) u127 127)⟩,⟨(R Z1036 u92 92),(R u43 Z2251 43),(R Z4084 u96 96),(R (R (R Z6839 u30 30) u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1095,(R u49 Z2495 49),(R Z4166 u78 78)⟩,⟨⟨(R u65 Z232 65),(R Z7526 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u8 Z1218 8),(R u56 Z2745 56),(R Z5073 u78 78)⟩,⟨(R u107 Z548 107),Z1477,(R Z3232 u64 64),(R Z5237 u96 96)⟩,⟨Z958,(R Z1859 u40 40),Z3688,(R (R Z5777 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1133,(R u49 Z2525 49),(R Z4512 u127 127)⟩,⟨⟨Z340,Z7638,Z340,Z340⟩,Z1287,(R u56 Z2844 56),(R (R Z5095 u78 78) u103 103)⟩,⟨Z618,Z1575,Z3451,(R (R Z5373 u96 96) u100 100)⟩,⟨Z992,(R Z2018 u40 40),Z3823,(R (R Z6582 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7239 u30 30) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R u49 Z2588 49),(R Z4906 u78 78)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z7701 u30 30) u94 94),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,Z1327,Z2965,(R (R Z5125 u78 78) u126 126)⟩,⟨(R (R Z775 u80 80) u111 111),Z1597,Z3517,(R Z5532 u96 96)⟩,⟨Z1008,(R (R Z2204 u108 108) u110 110),Z3877,Z6788⟩⟩,⟨⟨⟨Z181,(R (R Z7425 u30 30) u94 94),Z181,Z181⟩,Z1188,(R u124 Z2669 124),(R Z5002 u96 96)⟩,⟨⟨Z495,(R (R Z7769 u30 30) u94 94),Z495,Z495⟩,(R Z1407 u92 92),(R u124 Z3080 124),(R (R (R Z5150 u78 78) u96 96) u103 103)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z1720 65) 113),Z3613,(R (R Z5665 u96 96) u103 103)⟩,⟨(R Z1040 u92 92),(R u45 Z2309 45),(R Z4126 u78 78),(R (R Z6851 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7005 u30 30) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1101,(R u113 Z2508 113),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨Z247,(R (R Z7536 u30 30) u94 94),Z247,Z247⟩,Z1228,(R (R Z2782 u120 120) u126 126),(R Z5077 u78 78)⟩,⟨(R u107 Z558 107),Z1492,Z3237,(R Z5258 u96 96)⟩,⟨Z967,(R Z1913 u38 38),Z3713,(R (R Z6066 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7141 u30 30) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1143 u94 94),(R u49 Z2531 49),(R (R Z4554 u96 96) u100 100)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z7647 u92 92),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1304,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z5103 u78 78)⟩,⟨(R u109 Z659 109),Z1580,Z3464,(R (R Z5381 u96 96) u127 127)⟩,⟨Z996,(R u45 (R u43 Z2114 43) 45),Z3829,(R (R Z6722 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7261 u30 30) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1176,(R u113 Z2605 113),(R Z4910 u78 78)⟩,⟨⟨(R u65 Z440 65),Z7723,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1354 u92 92) u94 94),(R u124 Z2987 124),(R (R Z5129 u78 78) u100 100)⟩,⟨(R u16 Z783 16),Z1615,Z3540,(R (R Z5549 u96 96) u126 126)⟩,⟨Z1019,(R u43 Z2225 43),Z3881,Z6801⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R Z7448 u92 92),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,Z1193,(R u49 Z2694 49),(R (R Z5019 u96 96) u126 126)⟩,⟨⟨Z505,(R (R Z7774 u30 30) u94 94),Z505,Z505⟩,(R Z1411 u92 92),Z3105,(R (R (R Z5158 u78 78) u100 100) u103 103)⟩,⟨Z908,Z1746,Z3633,(R (R Z5708 u96 96) u100 100)⟩,⟨Z1064,(R u109 Z2322 109),(R Z4134 u78 78),Z6875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6950 u30 30) u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1072,(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z4148 u78 78)⟩,⟨⟨(R u1 Z206 1),(R (R Z7458 u30 30) u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1205 56),(R u113 Z2718 113),(R Z5060 u78 78)⟩,⟨⟨(R Z511 u78 78),(R (R Z7788 u30 30) u94 94),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1419,(R u109 Z3151 109),(R (R (R Z5177 u78 78) u103 103) u127 127)⟩,⟨Z927,(R Z1781 u100 100),Z3658,(R (R (R Z5754 u96 96) u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7073 u30 30) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1111,(R u113 Z2515 113),(R Z4274 u96 96)⟩,⟨⟨(R u102 Z292 102),(R (R Z7597 u30 30) u94 94),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1254,Z2804,(R (R Z5086 u78 78) u126 126)⟩,⟨(R u16 Z582 16),(R Z1513 u94 94),Z3357,(R (R Z5275 u96 96) u126 126)⟩,⟨Z982,(R u104 (R u102 Z1973 102) 104),Z3756,(R (R Z6366 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7164,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1153,(R u113 Z2553 113),(R Z4568 u96 96)⟩,⟨⟨(R u8 Z356 8),(R (R Z7655 u30 30) u94 94),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1310,(R u113 Z2928 113),(R (R Z5113 u78 78) u126 126)⟩,⟨(R Z696 u30 30),Z1585,Z3493,(R (R Z5464 u96 96) u100 100)⟩,⟨Z1001,Z2155,Z3861,(R (R Z6739 u30 30) u94 94)⟩⟩,⟨⟨⟨Z141,Z7398,Z141,Z141⟩,Z1181,Z2626,(R (R Z4920 u78 78) u127 127)⟩,⟨⟨Z472,(R (R (R Z7737 u30 30) u92 92) u94 94),Z472,Z472⟩,Z1362,(R u43 Z3018 43),(R (R Z5138 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u16 Z1631 16),Z3582,(R (R Z5610 u96 96) u103 103)⟩,⟨Z1028,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3886,Z6824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6977,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1091,(R u45 (R u43 Z2393 43) 45),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R u65 Z226 65),(R (R Z7503 u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u56 (R u8 Z1211 8) 56),(R u113 Z2726 113),(R (R Z5066 u78 78) u103 103)⟩,⟨(R u107 Z542 107),(R Z1438 u60 60),(R (R Z3181 u30 30) u64 64),(R Z5198 u96 96)⟩,⟨Z934,(R u43 Z1801 43),Z3683,(R (R Z5768 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7109 u30 30) u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1125,(R u113 Z2519 113),(R Z4430 u96 96)⟩,⟨⟨(R u8 Z308 8),(R (R Z7602 u30 30) u94 94),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1283,(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z5090 u78 78)⟩,⟨(R (R Z615 u92 92) u108 108),Z1572,Z3392,(R Z5342 u96 96)⟩,⟨Z989,(R u104 (R u102 Z1985 102) 104),Z3769,(R (R (R Z6534 u30 30) u92 92) u94 94)⟩⟩,⟨⟨⟨Z88,Z7233,Z88,Z88⟩,Z1161,(R u113 Z2558 113),(R (R Z4588 u96 96) u127 127)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,Z1321,Z2946,(R (R Z5117 u78 78) u96 96)⟩,⟨(R (R Z772 u80 80) u111 111),Z1591,Z3501,(R (R Z5472 u96 96) u127 127)⟩,⟨Z1005,Z2201,Z3874,Z6781⟩⟩,⟨⟨⟨(R u8 Z160 8),Z7406,(R u8 Z160 8),(R u8 Z160 8)⟩,Z1185,(R u56 Z2647 56),(R Z4969 u96 96)⟩,⟨⟨Z485,(R Z7759 u92 92),Z485,Z485⟩,Z1383,(R u107 Z3041 107),(R (R Z5146 u78 78) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 (R u1 Z1688 1) 49),Z3595,(R Z5653 u96 96)⟩,⟨(R Z1037 u92 92),(R u45 Z2300 45),(R Z4122 u78 78),(R Z6843 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7001 u30 30) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1096,(R u49 Z2505 49),(R Z4168 u78 78)⟩,⟨⟨(R u65 Z233 65),(R (R Z7531 u30 30) u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u56 Z1219 56),(R u56 Z2749 56),(R Z5074 u78 78)⟩,⟨(R u107 Z551 107),Z1481,(R Z3234 u64 64),Z5247⟩,⟨Z959,(R Z1860 u40 40),Z3707,(R (R Z5778 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7137 u30 30) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1134,(R u49 Z2526 49),(R Z4514 u96 96)⟩,⟨⟨Z343,Z7639,Z343,Z343⟩,Z1292,(R u56 Z2847 56),(R (R Z5100 u78 78) u126 126)⟩,⟨(R u45 Z628 45),Z1576,Z3452,(R (R Z5375 u96 96) u103 103)⟩,⟨Z993,(R Z2020 u40 40),Z3826,(R (R Z6586 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1172,(R u113 Z2602 113),(R Z4907 u78 78)⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z7702 u30 30) u94 94),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,Z1341,(R u124 Z2975 124),(R (R Z5126 u78 78) u127 127)⟩,⟨(R Z776 u111 111),Z1609,Z3519,(R (R Z5542 u96 96) u100 100)⟩,⟨Z1009,(R u43 Z2212 43),Z3878,Z6790⟩⟩,⟨⟨⟨(R Z188 u72 72),Z7429,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1189,(R (R Z2677 u100 100) u120 120),(R (R Z5012 u96 96) u100 100)⟩,⟨⟨Z499,(R (R Z7771 u30 30) u94 94),Z499,Z499⟩,(R Z1408 u92 92),(R u128 (R u124 Z3083 124) 128),(R (R Z5151 u78 78) u96 96)⟩,⟨Z905,(R u113 (R u65 Z1723 65) 113),Z3614,(R Z5666 u96 96)⟩,⟨(R Z1041 u92 92),(R u45 Z2310 45),(R Z4127 u78 78),(R (R Z6852 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7006 u30 30) u94 94),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1102,(R u113 Z2510 113),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u8 Z250 8),Z7543,(R u8 Z250 8),(R u8 Z250 8)⟩,(R (R Z1250 u72 72) u120 120),Z2787,(R (R Z5078 u78 78) u96 96)⟩,⟨Z565,Z1503,Z3319,(R Z5267 u127 127)⟩,⟨Z969,(R u109 (R u102 Z1924 102) 109),Z3715,Z6090⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7142 u30 30) u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1145 u94 94),(R u49 Z2532 49),(R (R Z4555 u96 96) u100 100)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z7648 u92 92),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1305,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z5104 u78 78)⟩,⟨(R u109 Z660 109),Z1581,Z3467,(R Z5421 u96 96)⟩,⟨Z997,(R u109 (R u107 Z2129 107) 109),Z3830,Z6723⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7263 u30 30) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1177,(R u113 Z2613 113),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R u65 Z449 65),Z7724,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1355 u92 92) u94 94),(R u124 Z2988 124),(R (R Z5131 u78 78) u103 103)⟩,⟨(R u16 (R u8 Z785 8) 16),(R (R Z1620 u96 96) u127 127),Z3543,(R (R Z5550 u96 96) u127 127)⟩,⟨Z1021,(R u107 Z2232 107),Z3882,(R (R Z6809 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z7453 u30 30) u94 94),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,Z1194,(R u113 Z2708 113),(R (R Z5020 u96 96) u127 127)⟩,⟨⟨(R Z506 u78 78),(R (R Z7777 u30 30) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1414,(R u45 Z3108 45),(R (R Z5159 u78 78) u100 100)⟩,⟨Z920,(R Z1754 u38 38),Z3639,(R (R Z5710 u96 96) u103 103)⟩,⟨Z1065,(R u109 Z2323 109),(R Z4138 u78 78),(R (R Z6892 u30 30) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6962 u30 30) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1076,(R u45 Z2335 45),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u1 Z213 1),(R (R Z7459 u30 30) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u8 Z1207 8),(R u113 Z2719 113),(R Z5062 u78 78)⟩,⟨⟨(R u43 Z522 43),(R (R Z7789 u30 30) u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1424,(R (R Z3153 u126 126) u127 127),(R (R Z5181 u78 78) u126 126)⟩,⟨Z928,Z1784,Z3668,(R (R Z5755 u96 96) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z7086 u30 30) u94 94),Z35,Z35⟩,Z1114,(R u113 Z2516 113),(R Z4330 u96 96)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z7598 u30 30) u94 94),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1255,Z2807,(R (R Z5087 u78 78) u127 127)⟩,⟨Z593,(R Z1514 u94 94),Z3359,(R (R Z5276 u96 96) u127 127)⟩,⟨Z985,(R u102 Z1975 102),Z3763,(R (R Z6414 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7193 u30 30) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1155,(R u113 Z2555 113),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z7656 u30 30) u94 94),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,Z1311,(R u113 Z2934 113),(R (R Z5114 u78 78) u127 127)⟩,⟨(R u16 Z732 16),Z1587,Z3495,(R (R Z5466 u96 96) u103 103)⟩,⟨Z1002,Z2175,Z3866,Z6745⟩⟩,⟨⟨⟨(R u8 Z148 8),Z7399,(R u8 Z148 8),(R u8 Z148 8)⟩,Z1182,Z2628,(R Z4927 u96 96)⟩,⟨⟨Z475,(R (R (R Z7738 u30 30) u92 92) u94 94),Z475,Z475⟩,Z1363,(R u124 (R u107 Z3028 107) 124),(R (R Z5139 u78 78) u100 100)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u16 Z1633 16),Z3585,(R Z5611 u96 96)⟩,⟨Z1031,(R u43 Z2244 43),(R Z4052 u78 78),Z6826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6979,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1093,(R u45 (R u43 Z2394 43) 45),(R (R Z4162 u78 78) u103 103)⟩,⟨⟨(R u65 Z227 65),Z7507,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u56 Z1216 56),Z2734,(R (R Z5071 u78 78) u126 126)⟩,⟨(R u107 Z545 107),(R Z1439 u60 60),(R (R Z3182 u30 30) u64 64),(R Z5212 u96 96)⟩,⟨Z936,(R (R Z1833 u100 100) u103 103),Z3684,(R (R (R Z5772 u96 96) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7113,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1127,(R u113 Z2521 113),(R Z4474 u96 96)⟩,⟨⟨(R u8 Z309 8),(R (R Z7603 u30 30) u94 94),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1284,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5092 u78 78) u96 96)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1573,Z3413,(R Z5353 u96 96)⟩,⟨Z990,(R (R u102 Z1994 102) u110 110),Z3773,(R (R Z6570 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7234,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1164,Z2574,(R Z4904 u78 78)⟩,⟨⟨(R u8 Z365 8),(R (R Z7697 u30 30) u94 94),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1322,Z2952,(R (R Z5118 u78 78) u100 100)⟩,⟨(R (R Z773 u80 80) u111 111),Z1592,Z3503,(R Z5511 u96 96)⟩,⟨Z1006,(R (R Z2202 u108 108) u110 110),Z3875,(R (R Z6784 u30 30) u94 94)⟩⟩,⟨⟨⟨Z165,(R (R Z7414 u30 30) u94 94),Z165,Z165⟩,Z1186,(R Z2652 u60 60),(R Z4981 u96 96)⟩,⟨⟨Z488,(R Z7760 u92 92),Z488,Z488⟩,Z1385,(R u107 Z3045 107),(R (R Z5147 u78 78) u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 (R u1 Z1697 1) 49),Z3596,(R Z5662 u127 127)⟩,⟨Z1038,(R u45 Z2301 45),(R Z4124 u78 78),(R (R Z6848 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7002 u30 30) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1098,(R u113 Z2506 113),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z7534 u30 30) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u56 (R u8 Z1220 8) 56),(R u102 Z2770 102),(R Z5075 u78 78)⟩,⟨(R u107 Z556 107),(R Z1489 u30 30),(R Z3235 u64 64),(R Z5248 u96 96)⟩,⟨Z960,(R Z1862 u40 40),Z3708,(R (R (R Z5788 u96 96) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7138 u30 30) u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1140,(R u49 Z2529 49),(R Z4516 u96 96)⟩,⟨⟨(R Z347 u72 72),Z7640,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1293,(R u56 Z2853 56),(R (R Z5101 u78 78) u127 127)⟩,⟨(R u45 Z634 45),Z1578,Z3456,(R Z5376 u96 96)⟩,⟨Z994,(R Z2021 u40 40),Z3827,(R (R Z6590 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7257 u30 30) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1173,(R u113 Z2603 113),(R Z4908 u78 78)⟩,⟨⟨Z406,(R (R Z7703 u30 30) u94 94),Z406,Z406⟩,Z1342,(R u124 Z2976 124),(R Z5127 u78 78)⟩,⟨(R u16 (R u8 Z779 8) 16),Z1610,Z3521,(R (R Z5544 u96 96) u103 103)⟩,⟨Z1016,(R u43 Z2213 43),Z3879,Z6794⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z7435 u30 30) u94 94),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1190,(R u49 Z2687 49),(R (R Z5014 u96 96) u103 103)⟩,⟨⟨Z500,(R (R Z7772 u30 30) u94 94),Z500,Z500⟩,(R Z1409 u92 92),(R u128 (R u124 Z3089 124) 128),(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨Z906,Z1731,Z3619,(R (R Z5670 u96 96) u126 126)⟩,⟨Z1042,(R u45 Z2311 45),(R Z4130 u78 78),(R (R Z6853 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7007 u30 30) u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1105,(R u113 Z2511 113),(R Z4214 u96 96)⟩,⟨⟨(R u8 Z261 8),(R (R Z7569 u30 30) u94 94),(R u8 Z261 8),(R u8 Z261 8)⟩,(R (R (R Z1251 u72 72) u96 96) u120 120),(R u56 Z2795 56),(R (R Z5079 u78 78) u100 100)⟩,⟨(R u16 Z576 16),Z1504,Z3322,(R (R Z5268 u96 96) u100 100)⟩,⟨Z971,(R u109 (R u102 Z1925 102) 109),Z3719,(R (R Z6134 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7153,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1146 u94 94),(R u113 Z2549 113),(R (R Z4556 u96 96) u100 100)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z7649 u92 92),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1306,Z2893,(R (R Z5105 u78 78) u96 96)⟩,⟨(R u109 Z663 109),Z1582,Z3488,(R Z5433 u96 96)⟩,⟨Z998,(R u109 (R u107 Z2139 107) 109),Z3831,Z6724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7283,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1178,(R u113 Z2614 113),(R (R Z4912 u78 78) u100 100)⟩,⟨⟨Z455,Z7727,Z455,Z455⟩,(R (R Z1356 u92 92) u94 94),(R Z2997 u126 126),(R Z5132 u78 78)⟩,⟨(R u16 (R u8 Z788 8) 16),(R (R Z1621 u96 96) u127 127),Z3553,(R Z5588 u96 96)⟩,⟨Z1022,(R u107 Z2233 107),Z3883,Z6815⟩⟩,⟨⟨⟨Z194,(R (R Z7454 u30 30) u94 94),Z194,Z194⟩,Z1196,(R u113 Z2712 113),(R Z5057 u78 78)⟩,⟨⟨(R Z507 u78 78),(R (R Z7778 u30 30) u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1415,(R u45 Z3115 45),(R (R (R Z5163 u78 78) u100 100) u126 126)⟩,⟨Z921,(R Z1756 u38 38),Z3641,(R Z5711 u96 96)⟩,⟨Z1068,(R u109 Z2324 109),(R Z4142 u78 78),(R (R Z6908 u30 30) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6973 u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1078,(R u45 Z2336 45),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u65 Z221 65),(R (R Z7492 u30 30) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u8 Z1209 8),(R u113 Z2720 113),(R (R Z5063 u78 78) u96 96)⟩,⟨⟨(R u43 Z528 43),(R (R Z7791 u30 30) u94 94),(R u43 Z528 43),(R u43 Z528 43)⟩,Z1425,(R Z3179 u64 64),(R (R Z5182 u78 78) u127 127)⟩,⟨Z932,(R u43 Z1789 43),Z3680,(R (R (R Z5759 u96 96) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7098 u30 30) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1122,(R u113 Z2517 113),(R Z4332 u96 96)⟩,⟨⟨Z300,(R (R Z7600 u30 30) u94 94),Z300,Z300⟩,Z1275,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z5088 u78 78)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z1515 u94 94),Z3372,(R Z5317 u96 96)⟩,⟨Z986,(R u104 (R u102 Z1981 102) 104),Z3765,(R (R Z6458 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7218 u30 30) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1159,(R u113 Z2556 113),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u8 Z359 8),(R (R Z7657 u30 30) u94 94),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1315,(R u113 Z2937 113),(R Z5115 u78 78)⟩,⟨Z750,Z1588,Z3498,(R Z5467 u96 96)⟩,⟨Z1003,Z2177,Z3868,(R (R Z6755 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z7401 u92 92),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1183,(R u56 Z2634 56),(R Z4942 u96 96)⟩,⟨⟨Z478,(R (R (R Z7739 u30 30) u92 92) u94 94),Z478,Z478⟩,Z1365,(R u124 (R u107 Z3033 107) 124),(R (R Z5141 u78 78) u103 103)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u16 Z1642 16),Z3591,(R (R Z5615 u96 96) u126 126)⟩,⟨Z1034,(R u43 Z2246 43),(R Z4082 u96 96),(R (R Z6830 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6983 u30 30) u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1094,(R u45 (R u43 Z2395 43) 45),(R (R Z4164 u78 78) u103 103)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u56 (R u8 Z1217 8) 56),(R u56 Z2736 56),(R (R Z5072 u78 78) u127 127)⟩,⟨(R u107 Z547 107),Z1466,(R (R Z3184 u30 30) u64 64),(R Z5225 u96 96)⟩,⟨Z941,Z1853,Z3686,(R (R (R Z5773 u96 96) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7119 u30 30) u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,(R u49 Z2523 49),(R Z4476 u96 96)⟩,⟨⟨(R u8 Z310 8),(R (R Z7634 u30 30) u94 94),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1286,(R u56 Z2841 56),(R (R Z5093 u78 78) u100 100)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1574,Z3417,(R Z5363 u96 96)⟩,⟨Z991,(R Z2017 u40 40),Z3793,(R (R Z6574 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7235,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1166,(R u49 Z2579 49),(R Z4905 u78 78)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z7700 u30 30) u94 94),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,Z1323,Z2963,(R (R Z5120 u78 78) u103 103)⟩,⟨(R (R Z774 u80 80) u111 111),Z1593,Z3505,(R Z5522 u96 96)⟩,⟨Z1007,(R (R Z2203 u108 108) u110 110),Z3876,Z6786⟩⟩,⟨⟨⟨Z175,(R Z7424 u92 92),Z175,Z175⟩,Z1187,(R u124 Z2663 124),(R Z4992 u96 96)⟩,⟨⟨Z489,(R Z7763 u92 92),Z489,Z489⟩,Z1397,(R u128 (R u124 Z3079 124) 128),(R (R (R Z5148 u78 78) u96 96) u100 100)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z1714 65) 113),Z3610,(R (R Z5663 u96 96) u100 100)⟩,⟨(R Z1039 u92 92),(R u45 Z2306 45),(R Z4125 u78 78),(R (R Z6849 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7004 u30 30) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1099,(R u113 Z2507 113),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z7535 u30 30) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u56 (R u8 Z1221 8) 56),(R u102 Z2779 102),(R Z5076 u78 78)⟩,⟨(R u107 Z557 107),(R Z1490 u30 30),(R Z3236 u64 64),(R Z5257 u127 127)⟩,⟨Z962,(R Z1863 u40 40),Z3710,Z6018⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7140 u30 30) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1142 u94 94),(R u49 Z2530 49),(R (R Z4553 u96 96) u100 100)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z7643 u30 30) u92 92) u94 94),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1301,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z5102 u78 78)⟩,⟨(R u109 Z657 109),Z1579,Z3458,(R (R Z5380 u96 96) u126 126)⟩,⟨Z995,(R u45 (R u43 Z2103 43) 45),Z3828,Z6610⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7260 u30 30) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1175,(R u113 Z2604 113),(R Z4909 u78 78)⟩,⟨⟨(R u65 Z437 65),Z7709,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1343,(R u124 Z2986 124),(R (R Z5128 u78 78) u96 96)⟩,⟨(R u16 (R u8 Z782 8) 16),Z1612,Z3524,(R Z5545 u96 96)⟩,⟨Z1018,(R u43 Z2222 43),Z3880,(R (R Z6797 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z7444 u30 30) u92 92) u94 94),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1192,(R u49 Z2688 49),(R Z5015 u96 96)⟩,⟨⟨Z501,(R (R Z7773 u30 30) u94 94),Z501,Z501⟩,(R Z1410 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z5156 u78 78) u96 96) u127 127)⟩,⟨Z907,Z1745,Z3620,(R (R Z5671 u96 96) u127 127)⟩,⟨Z1051,(R u45 Z2312 45),(R Z4132 u78 78),(R (R Z6854 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7019,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1107,(R u113 Z2512 113),(R Z4215 u96 96)⟩,⟨⟨(R Z272 u38 38),(R (R Z7579 u30 30) u94 94),(R Z272 u38 38),(R Z272 u38 38)⟩,(R (R (R Z1252 u72 72) u96 96) u120 120),(R u56 Z2796 56),(R (R Z5081 u78 78) u103 103)⟩,⟨(R u16 Z577 16),Z1509,Z3325,(R (R Z5270 u96 96) u103 103)⟩,⟨Z979,(R u104 (R u102 Z1970 102) 104),Z3722,Z6158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7155,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1147 u94 94),(R u113 Z2550 113),(R (R Z4562 u96 96) u103 103)⟩,⟨⟨(R u8 Z354 8),(R (R Z7652 u30 30) u94 94),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1307,(R u49 Z2902 49),(R (R Z5106 u78 78) u100 100)⟩,⟨(R u109 Z664 109),Z1583,Z3489,(R Z5457 u103 103)⟩,⟨Z999,(R u109 (R u107 Z2140 107) 109),Z3835,Z6726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7284,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1179,(R u113 Z2616 113),(R (R Z4914 u78 78) u103 103)⟩,⟨⟨Z459,(R (R (R Z7733 u30 30) u92 92) u94 94),Z459,Z459⟩,(R (R Z1359 u92 92) u94 94),Z2999,(R (R Z5136 u78 78) u126 126)⟩,⟨(R u16 (R u8 Z791 8) 16),(R (R Z1622 u96 96) u127 127),Z3575,(R Z5598 u96 96)⟩,⟨Z1025,(R u107 Z2234 107),Z3884,(R (R Z6820 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7456 u30 30) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1197,(R u113 Z2713 113),(R Z5058 u78 78)⟩,⟨⟨(R Z508 u78 78),(R (R Z7779 u30 30) u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1416,(R u45 Z3121 45),(R (R (R Z5164 u78 78) u100 100) u127 127)⟩,⟨Z922,(R u102 Z1774 102),Z3652,(R (R Z5715 u96 96) u126 126)⟩,⟨Z1070,(R u109 Z2326 109),(R Z4144 u78 78),(R (R Z6937 u30 30) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14999 ok14999)
