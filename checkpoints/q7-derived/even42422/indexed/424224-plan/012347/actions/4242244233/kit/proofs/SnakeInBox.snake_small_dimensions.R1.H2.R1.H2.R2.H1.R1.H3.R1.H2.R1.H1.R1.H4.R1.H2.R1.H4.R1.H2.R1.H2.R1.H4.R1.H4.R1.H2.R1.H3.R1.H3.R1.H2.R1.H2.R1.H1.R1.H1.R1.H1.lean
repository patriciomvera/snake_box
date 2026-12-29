import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28363 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207155) (lf 3589) (lf 3589)) (node (lf 20003) (lf 6415533324393496) (lf 20003) (lf 20003)) (node (lf 17062723131) (lf 8879268049220662) (lf 17062723131) (lf 17062723131)) (node (lf 64342725) (lf 23665336356) (lf 64342725) (lf 64342725))) (node (node (lf 27015844487) (lf 13420736819216) (lf 27015844487) (lf 27015844487)) (node (lf 31590275755) (lf 33333209116) (lf 31590275755) (lf 31590275755)) (node (lf 5840189336398889988) (lf 15971274248200) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 34288291503) (lf 27963465776) (lf 34288291503) (lf 34288291503))) (node (node (lf 27824823943) (lf 66668158) (lf 27824823943) (lf 27824823943)) (node (lf 25681548967) (lf 25811255326) (lf 25681548967) (lf 25681548967)) (node (lf 107089) (lf 10188750858248) (lf 107089) (lf 107089)) (node (lf 65400551) (lf 9023997979191400) (lf 65400551) (lf 65400551))) (node (node (lf 14588969297028) (lf 7260506942893072) (lf 14588969297028) (lf 14588969297028)) (node (lf 7664323093) (lf 65099820) (lf 7664323093) (lf 7664323093)) (node (lf 113307) (lf 23927481356) (lf 113307) (lf 113307)) (lf 33881665))) (node (node (node (lf 99979) (lf 202053) (lf 99979) (lf 99979)) (node (lf 15692245060258) (lf 7050088977301528) (lf 15692245060258) (lf 15692245060258)) (node (lf 5733016363415919646) (lf 17068248825914) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 8671741968485542) (lf 31986867236) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 37558923) (lf 13426107645976) (lf 37558923) (lf 37558923)) (node (lf 14642600485) (lf 17344184225820) (lf 14642600485) (lf 14642600485)) (node (lf 102985) (lf 16246155302932) (lf 102985) (lf 102985)) (node (lf 29139505) (lf 31185227826) (lf 29139505) (lf 29139505))) (node (node (lf 12853775) (lf 8947295231422480) (lf 12853775) (lf 12853775)) (node (lf 12869165) (lf 8954169058195486) (lf 12869165) (lf 12869165)) (node (lf 6128983214411523140) (lf 8174200038640648) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17625670340824)) (node (node (lf 6414433838244998) (lf 65085456) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470687271) (lf 7049679613228078) (lf 8470687271) (lf 8470687271)) (node (lf 65119) (lf 22048950286) (lf 65119) (lf 65119)) (lf 220075))) (node (node (node (lf 51712645) (lf 212315) (lf 51712645) (lf 51712645)) (node (lf 15829951136902) (lf 17488072997912) (lf 15829951136902) (lf 15829951136902)) (node (lf 25683648159) (lf 34141699136) (lf 25683648159) (lf 25683648159)) (node (lf 62773995) (lf 16240104992806) (lf 62773995) (lf 62773995))) (node (node (lf 9432439138292740) (lf 25007256616) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 16241464267916) (lf 17338547064862) (lf 16241464267916) (lf 16241464267916)) (node (lf 31327621769) (lf 55402544) (lf 31327621769) (lf 31327621769)) (node (lf 64874163) (lf 16245742149688) (lf 64874163) (lf 64874163))) (node (node (lf 23794621065) (lf 6766276462525456) (lf 23794621065) (lf 23794621065)) (node (lf 25950509713) (lf 17479207775272) (lf 25950509713) (lf 25950509713)) (node (lf 126681) (lf 16373517938696) (lf 126681) (lf 126681)) (lf 17346914925)) (node (node (lf 15481371) (lf 39860248) (lf 15481371) (lf 15481371)) (node (lf 8739122741) (lf 34136980526) (lf 8739122741) (lf 8739122741)) (node (lf 6381115388755739682) (lf 8314801699702804) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 202005))) (node (node (node (lf 43851399) (lf 201607) (lf 43851399) (lf 43851399)) (node (lf 14107824677) (lf 20508) (lf 14107824677) (lf 14107824677)) (node (lf 11267803901882416) (lf 65120340) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 17349179197612) (lf 25545964586) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 4866634042318787590) (lf 17341510121524) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 14910510607) (lf 6767790170073118) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 67217024) (lf 14919441935) (lf 14919441935)) (node (lf 33484556981) (lf 31998401616) (lf 33484556981) (lf 33484556981))) (node (node (lf 76309) (lf 8878300876265488) (lf 76309) (lf 76309)) (node (lf 25146254995) (lf 23398997036) (lf 25146254995) (lf 25146254995)) (node (lf 111305) (lf 19095624716) (lf 111305) (lf 111305)) (lf 6886012574028577854)) (node (node (lf 25543128214) (lf 12527360036888) (lf 25543128214) (lf 25543128214)) (node (lf 25684698795) (lf 7472305203609652) (lf 25684698795) (lf 25684698795)) (node (lf 117349) (lf 34398601236) (lf 117349) (lf 117349)) (lf 204071)))) (node (node (node (node (lf 4650039322884967428) (lf 205113) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85667) (lf 8878439388961816) (lf 85667) (lf 85667)) (node (lf 17062723119) (lf 8879680366084150) (lf 17062723119) (lf 17062723119)) (node (lf 29151847) (lf 23933772836) (lf 29151847) (lf 29151847))) (node (node (lf 27017945737) (lf 13424763366416) (lf 27017945737) (lf 27017945737)) (node (lf 8245948290520738) (lf 47737884) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14595424355460) (lf 14519711049742) (lf 14595424355460) (lf 14595424355460)) (node (lf 16455422287022) (lf 32795322416) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 7259957204161670) (lf 17488621141116) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128196267) (lf 8879677144858654) (lf 32128196267) (lf 32128196267)) (node (lf 54894281) (lf 5851894024521736) (lf 54894281) (lf 54894281)) (node (lf 66973415) (lf 9023998784497774) (lf 66973415) (lf 66973415))) (node (node (lf 77335) (lf 25002275856) (lf 77335) (lf 77335)) (node (lf 24340417173) (lf 8951422158153772) (lf 24340417173) (lf 24340417173)) (node (lf 128715) (lf 27954028556) (lf 128715) (lf 128715)) (lf 34560932545))) (node (node (node (lf 3412485) (lf 214345) (lf 3412485) (lf 3412485)) (node (lf 85543) (lf 17068239912984) (lf 85543) (lf 85543)) (node (lf 34276212411) (lf 28502960186) (lf 34276212411) (lf 34276212411)) (node (lf 33481412297) (lf 8389845516341284) (lf 33481412297) (lf 33481412297))) (node (node (lf 40705675) (lf 33337192472) (lf 40705675) (lf 40705675)) (node (lf 23801976461) (lf 66123804) (lf 23801976461) (lf 23801976461)) (node (lf 14114132489) (lf 15971281588260) (lf 14114132489) (lf 14114132489)) (node (lf 28615217) (lf 34406465586) (lf 28615217) (lf 28615217))) (node (node (lf 10876099081) (lf 12388846811152) (lf 10876099081) (lf 10876099081)) (node (lf 17064495) (lf 12805191785512) (lf 17064495) (lf 17064495)) (node (lf 29718055573) (lf 11700579357704) (lf 29718055573) (lf 29718055573)) (lf 32298555)) (node (node (lf 7656974857) (lf 17070922180624) (lf 7656974857) (lf 7656974857)) (node (lf 25683650215) (lf 25815449646) (lf 25683650215) (lf 25683650215)) (node (lf 67482321) (lf 8314938333350926) (lf 67482321) (lf 67482321)) (lf 204041))) (node (node (node (lf 43330181) (lf 202083) (lf 43330181) (lf 43330181)) (node (lf 5513169417) (lf 12390725860380) (lf 5513169417) (lf 5513169417)) (node (lf 6768549873409182) (lf 17488083483712) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 65920747) (lf 31182082086) (lf 65920747) (lf 65920747))) (node (node (lf 19364385924) (lf 12530072972332) (lf 19364385924) (lf 19364385924)) (node (lf 6589011495) (lf 7470927861274654) (lf 6589011495) (lf 6589011495)) (node (lf 8177095005538440) (lf 108088) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16807945813) (lf 17623895038008) (lf 16807945813) (lf 16807945813))) (node (node (lf 12114126772360) (lf 8947707548285968) (lf 12114126772360) (lf 12114126772360)) (node (lf 25816292496) (lf 17342305170472) (lf 25816292496) (lf 25816292496)) (node (lf 108183) (lf 31174217736) (lf 108183) (lf 108183)) (lf 13378874294458460)) (node (node (lf 49102491) (lf 17475181230104) (lf 49102491) (lf 49102491)) (node (lf 8739122713) (lf 8951422426589230) (lf 8739122713) (lf 8739122713)) (node (lf 117443) (lf 8315626333429780) (lf 117443) (lf 117443)) (lf 217375))) (node (node (node (lf 6977933276680327) (lf 215421) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14105727497) (lf 12530044393500) (lf 14105727497) (lf 14105727497)) (node (lf 67207870) (lf 66711678) (lf 67207870) (lf 67207870)) (node (lf 33885112492) (lf 31720003626) (lf 33885112492) (lf 33885112492))) (node (node (lf 23526186635) (lf 17480967322678) (lf 23526186635) (lf 23526186635)) (node (lf 5444222897855681550) (lf 6556821374921758) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32132931275) (lf 16248990390376) (lf 32132931275) (lf 32132931275)) (node (lf 34021419701) (lf 32005741676) (lf 34021419701) (lf 34021419701))) (node (node (lf 11422413333) (lf 6767375974161424) (lf 11422413333) (lf 11422413333)) (node (lf 6556824359486610) (lf 24472742956) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 56988313) (lf 6203738284902412) (lf 56988313) (lf 56988313)) (lf 34560931567)) (node (node (lf 8141337) (lf 14588952203288) (lf 8141337) (lf 8141337)) (node (lf 25145726619) (lf 17069320998964) (lf 25145726619) (lf 25145726619)) (node (lf 28625477) (lf 9023574388038676) (lf 28625477) (lf 28625477)) (lf 203051)))) (node (node (node (node (lf 83589) (lf 197951) (lf 83589) (lf 83589)) (node (lf 5262036981152760836) (lf 17066629294104) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17062196791) (lf 27696602166) (lf 17062196791) (lf 17062196791)) (node (lf 64869095) (lf 15964957601828) (lf 64869095) (lf 64869095))) (node (node (lf 13764332424324) (lf 51191824) (lf 13764332424324) (lf 13764332424324)) (node (lf 88621) (lf 48788508) (lf 88621) (lf 88621)) (node (lf 20746823) (lf 14522128550932) (lf 20746823) (lf 20746823)) (node (lf 33873517) (lf 8317829114798128) (lf 33873517) (lf 33873517))) (node (node (lf 74257) (lf 6132545443344400) (lf 74257) (lf 74257)) (node (lf 32123997839) (lf 27690310686) (lf 32123997839) (lf 32123997839)) (node (lf 28105609360) (lf 8174062599686152) (lf 28105609360) (lf 28105609360)) (lf 34559356649)) (node (node (lf 41759383) (lf 25807585296) (lf 41759383) (lf 41759383)) (node (lf 24340154516) (lf 17066635061294) (lf 24340154516) (lf 24340154516)) (node (lf 113245) (lf 32785885196) (lf 113245) (lf 113245)) (lf 67500793))) (node (node (node (lf 9705989) (lf 216399) (lf 9705989) (lf 9705989)) (node (lf 5299825134215644166) (lf 17069313658904) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25954180767) (lf 8880642975636538) (lf 25954180767) (lf 25954180767)) (node (lf 31333140680) (lf 23665860646) (lf 31333140680) (lf 31333140680))) (node (node (lf 53302923) (lf 26221245468) (lf 53302923) (lf 53302923)) (node (lf 31855040141) (lf 34156379164) (lf 31855040141) (lf 31855040141)) (node (lf 31327621831) (lf 14523743888422) (lf 31327621831) (lf 31327621831)) (node (lf 33858097) (lf 54566968) (lf 33858097) (lf 33858097))) (node (node (lf 21242377) (lf 14175560022032) (lf 21242377) (lf 21242377)) (node (lf 12868113) (lf 17478134029352) (lf 12868113) (lf 12868113)) (node (lf 8600134121530516) (lf 6697143594672136) (lf 8600134121530516) (lf 8600134121530516)) (lf 66451131)) (node (node (lf 20574709896) (lf 10878086297624) (lf 20574709896) (lf 20574709896)) (node (lf 25683644055) (lf 8950048037044270) (lf 25683644055) (lf 25683644055)) (node (lf 67221712) (lf 23659569166) (lf 67221712) (lf 67221712)) (lf 199949))) (node (node (node (lf 3936775) (lf 211313) (lf 3936775) (lf 3936775)) (node (lf 14105727527) (lf 33327430684) (lf 14105727527) (lf 14105727527)) (node (lf 8949980942916766) (lf 33875359816) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 61707947) (lf 34403319846) (lf 61707947) (lf 61707947))) (node (node (lf 23123270276) (lf 12392902453294) (lf 23123270276) (lf 23123270276)) (node (lf 8468586023) (lf 6345165384997918) (lf 8468586023) (lf 8468586023)) (node (lf 104011) (lf 31999188024) (lf 104011) (lf 104011)) (node (lf 34022484723) (lf 31993683006) (lf 34022484723) (lf 34022484723))) (node (node (lf 14317311563912) (lf 12801165250576) (lf 14317311563912) (lf 14317311563912)) (node (lf 15450533427) (lf 17480549957672) (lf 15450533427) (lf 15450533427)) (node (lf 16934037458070) (lf 34395455496) (lf 16934037458070) (lf 16934037458070)) (lf 9024618900871388)) (node (node (lf 7612941) (lf 6414433812757528) (lf 7612941) (lf 7612941)) (node (lf 7664325145) (lf 24474840116) (lf 7664325145) (lf 7664325145)) (node (lf 118467) (lf 16237689073684) (lf 118467) (lf 118467)) (lf 198949))) (node (node (node (lf 9808654857) (lf 210303) (lf 9808654857) (lf 9808654857)) (node (lf 14376787499) (lf 13217510218780) (lf 14376787499) (lf 14376787499)) (node (lf 35395) (lf 8954175500646478) (lf 35395) (lf 35395)) (node (lf 33349167) (lf 8315767530480688) (lf 33349167) (lf 33349167))) (node (node (lf 27821153927) (lf 50415168) (lf 27821153927) (lf 27821153927)) (node (lf 23802500751) (lf 8878989950086174) (lf 23802500751) (lf 23802500751)) (node (lf 27836386959) (lf 5005819820644360) (lf 27836386959) (lf 27836386959)) (node (lf 8883537143507124) (lf 34423767156) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 24333593235) (lf 8948807059921936) (lf 24333593235) (lf 24333593235)) (node (lf 8527424342803602) (lf 25009615916) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 42571) (lf 8314938064915468) (lf 42571) (lf 42571)) (lf 17626477227246)) (node (node (lf 17055257) (lf 6133920906631192) (lf 17055257) (lf 17055257)) (node (lf 17205419664538) (lf 33870116916) (lf 17205419664538) (lf 17205419664538)) (node (lf 26511909) (lf 6696460157996068) (lf 26511909) (lf 26511909)) (lf 219439)))) (node (node (node (node (lf 83591) (lf 220481) (lf 83591) (lf 83591)) (node (lf 5263726381305709572) (lf 6768201681630232) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8470158879) (lf 34139077686) (lf 8470158879) (lf 8470158879)) (node (lf 62770887) (lf 25544391716) (lf 62770887) (lf 62770887))) (node (node (lf 3938827) (lf 17343518406672) (lf 3938827) (lf 3938827)) (node (lf 6051088909) (lf 33336360988) (lf 6051088909) (lf 6051088909)) (node (lf 52792967) (lf 55388180) (lf 52792967) (lf 52792967)) (node (lf 29151825) (lf 8390122004863024) (lf 29151825) (lf 29151825))) (node (node (lf 10876100109) (lf 6765864145661968) (lf 10876100109) (lf 10876100109)) (node (lf 8385998717799566) (lf 34132786206) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 124627) (lf 6274243931687944) (lf 124627) (lf 124627)) (lf 17625670871272)) (node (node (lf 48049811) (lf 26881331216) (lf 48049811) (lf 48049811)) (node (lf 93751) (lf 7260510969424942) (lf 93751) (lf 93751)) (node (lf 113365) (lf 9023435875342348) (lf 113365) (lf 113365)) (lf 17695063011520))) (node (node (node (lf 18106885) (lf 218453) (lf 18106885) (lf 18106885)) (node (lf 31052357287) (lf 33862776856) (lf 31052357287) (lf 31052357287)) (node (lf 25684700831) (lf 27699223616) (lf 25684700831) (lf 25684700831)) (node (lf 28628555) (lf 8315628749348902) (lf 28628555) (lf 28628555))) (node (node (lf 6047408653) (lf 65111580) (lf 6047408653) (lf 6047408653)) (node (lf 31855037069) (lf 12528165343262) (lf 31855037069) (lf 31855037069)) (node (lf 28104297097) (lf 16383598976038) (lf 28104297097) (lf 28104297097)) (node (lf 30729779) (lf 64022584) (lf 30729779) (lf 30729779))) (node (node (lf 28089589389) (lf 10877015178256) (lf 28089589389) (lf 28089589389)) (node (lf 5478632320136138768) (lf 17341499861032) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 60999) (lf 35680264) (lf 60999) (lf 60999)) (lf 65922747)) (node (node (lf 29031214216) (lf 12527360030744) (lf 29031214216) (lf 29031214216)) (node (lf 16930540709014) (lf 27694505006) (lf 16930540709014) (lf 16930540709014)) (node (lf 51779) (lf 31175790606) (lf 51779) (lf 51779)) (lf 200975))) (node (node (node (lf 39654023) (lf 205173) (lf 39654023) (lf 39654023)) (node (lf 7663276581) (lf 24172843036) (lf 7663276581) (lf 7663276581)) (node (lf 17071665) (lf 28508203086) (lf 17071665) (lf 17071665)) (node (lf 12815647313020972) (lf 23666909226) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 10615529999) (lf 33331693102) (lf 10615529999) (lf 10615529999)) (node (lf 14914708015) (lf 23395327006) (lf 14914708015) (lf 14914708015)) (node (lf 54367883) (lf 60925544) (lf 54367883) (lf 54367883)) (node (lf 32947153589) (lf 31726819396) (lf 32947153589) (lf 32947153589))) (node (node (lf 40708755) (lf 17336668016656) (lf 40708755) (lf 40708755)) (node (lf 5516420955041973266) (lf 66649128) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 111317) (lf 8390116636153864) (lf 111317) (lf 111317)) (lf 17419646130396)) (node (node (lf 5155429569463331854) (lf 17063676492824) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471209515) (lf 25011713076) (lf 8471209515) (lf 8471209515)) (node (lf 120483) (lf 31177363476) (lf 120483) (lf 120483)) (lf 207141))) (node (node (node (lf 4758337233296296964) (lf 217471) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 25144679083) (lf 17340694551580) (lf 25144679083) (lf 25144679083)) (node (lf 104131) (lf 14523467587592) (lf 104131) (lf 104131)) (node (lf 17074789935) (lf 16241447170096) (lf 17074789935) (lf 17074789935))) (node (node (lf 23529856651) (lf 55658068) (lf 23529856651) (lf 23529856651)) (node (lf 32124526247) (lf 17067436176414) (lf 32124526247) (lf 32124526247)) (node (lf 14321487285390) (lf 5780013451320328) (lf 14321487285390) (lf 14321487285390)) (node (lf 126583) (lf 8390126299830352) (lf 126583) (lf 126583))) (node (node (lf 28628560517) (lf 17066627196944) (lf 28628560517) (lf 28628560517)) (node (lf 15718443571) (lf 26888671276) (lf 15718443571) (lf 15718443571)) (node (lf 6237280849675981850) (lf 8315212942824460) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17557085609150)) (node (node (lf 17054225) (lf 17065555548184) (lf 17054225) (lf 17054225)) (node (lf 97855) (lf 17488080337972) (lf 97855) (lf 97855)) (node (lf 61196965) (lf 6204153822991396) (lf 61196965) (lf 61196965)) (lf 207153))))) (node (node (node (node (node (lf 9733) (lf 213303) (lf 9733) (lf 9733)) (node (lf 22051) (lf 23393754136) (lf 22051) (lf 22051)) (node (lf 8740695599) (lf 8949636793922614) (lf 8740695599) (lf 8740695599)) (node (lf 64342693) (lf 6697147352768548) (lf 64342693) (lf 64342693))) (node (node (lf 27017941639) (lf 26210220048) (lf 27017941639) (lf 27017941639)) (node (lf 25144678027) (lf 17341499861020) (lf 25144678027) (lf 25144678027)) (node (lf 11406619796866052) (lf 16383591111688) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 34288279215) (lf 31184703536) (lf 34288279215) (lf 34288279215))) (node (node (lf 27829018247) (lf 66684542) (lf 27829018247) (lf 27829018247)) (node (lf 23533014671) (lf 7261196016713758) (lf 23533014671) (lf 23533014671)) (node (lf 21274185) (lf 19899885576) (lf 21274185) (lf 21274185)) (node (lf 65400503) (lf 8601373730987116) (lf 65400503) (lf 65400503))) (node (node (lf 14592728181394) (lf 17066895633424) (lf 14592728181394) (lf 14592728181394)) (node (lf 15718443557) (lf 33868019756) (lf 15718443557) (lf 15718443557)) (node (lf 108235) (lf 36728844) (lf 108235) (lf 108235)) (lf 33880641))) (node (node (node (lf 83603) (lf 204101) (lf 83603) (lf 83603)) (node (lf 15691169481860) (lf 25809682456) (lf 15691169481860) (lf 15691169481860)) (node (lf 25954186935) (lf 8879680902955066) (lf 25954186935) (lf 25954186935)) (node (lf 119401) (lf 32792176676) (lf 119401) (lf 119401))) (node (node (lf 40704651) (lf 39863832) (lf 40704651) (lf 40704651)) (node (lf 14642600461) (lf 54041628) (lf 14642600461) (lf 14642600461)) (node (lf 14114132549) (lf 14523743364132) (lf 14114132549) (lf 14114132549)) (node (lf 33872489) (lf 31722100786) (lf 33872489) (lf 33872489))) (node (node (lf 21242383) (lf 10877012555792) (lf 21242383) (lf 21242383)) (node (lf 8737021481) (lf 45111336) (lf 8737021481) (lf 8737021481)) (node (lf 6128983214411523092) (lf 8314937528044552) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33356411)) (node (node (lf 78361) (lf 33860679696) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 25010140206) (lf 8470160935) (lf 8470160935)) (node (lf 48671) (lf 9018488341415950) (lf 48671) (lf 48671)) (lf 198921))) (node (node (node (lf 39131781) (lf 207763) (lf 39131781) (lf 39131781)) (node (lf 8104935922943110) (lf 8954168252889112) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34275684015) (lf 8951012525644864) (lf 34275684015) (lf 34275684015)) (node (lf 65919723) (lf 17614499770406) (lf 65919723) (lf 65919723))) (node (node (lf 23257750155) (lf 25812566056) (lf 23257750155) (lf 23257750155)) (node (lf 16241060825228) (lf 17475986542622) (lf 16241060825228) (lf 16241060825228)) (node (lf 31329718921) (lf 16246162642992) (lf 31329718921) (lf 31329718921)) (node (lf 65922739) (lf 16248963387448) (lf 65922739) (lf 65922739))) (node (node (lf 28089588361) (lf 21244165136) (lf 28089588361) (lf 28089588361)) (node (lf 25816292524) (lf 13219120837672) (lf 25816292524) (lf 25816292524)) (node (lf 111255) (lf 17610473238536) (lf 111255) (lf 111255)) (lf 13378874296035436)) (node (node (lf 15482395) (lf 14588952197144) (lf 15482395) (lf 15482395)) (node (lf 7664855593) (lf 17070124735534) (lf 7664855593) (lf 7664855593)) (node (lf 118501) (lf 22318959636) (lf 118501) (lf 118501)) (lf 205077))) (node (node (node (lf 52240007) (lf 211325) (lf 52240007) (lf 52240007)) (node (lf 14103628297) (lf 65032220) (lf 14103628297) (lf 14103628297)) (node (lf 34544647857) (lf 33878505556) (lf 34544647857) (lf 34544647857)) (node (lf 31871060140) (lf 26351274026) (lf 31871060140) (lf 31871060140))) (node (node (lf 4866635141830415366) (lf 17478949076020) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468057615) (lf 24200636446) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485732934) (lf 15971288404030) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484548789) (lf 31736256616) (lf 33484548789) (lf 33484548789))) (node (node (lf 11416119827) (lf 6345163505949712) (lf 11416119827) (lf 11416119827)) (node (lf 32662447763) (lf 6415948325611564) (lf 32662447763) (lf 32662447763)) (node (lf 127705) (lf 19900934156) (lf 127705) (lf 127705)) (lf 6886012574026480702)) (node (node (lf 25543128206) (lf 12802238992408) (lf 25543128206) (lf 25543128206)) (node (lf 25684698779) (lf 17068247253044) (lf 25684698779) (lf 25684698779)) (node (lf 28627557) (lf 8386957150813204) (lf 28627557) (lf 28627557)) (lf 207143)))) (node (node (node (node (lf 69253) (lf 210235) (lf 69253) (lf 69253)) (node (lf 87715) (lf 8948808133663768) (lf 87715) (lf 87715)) (node (lf 17062723103) (lf 8950049110786102) (lf 17062723103) (lf 17062723103)) (node (lf 27577895) (lf 8315765919867940) (lf 27577895) (lf 27577895))) (node (node (lf 10464723799172) (lf 13425300239376) (lf 10464723799172) (lf 10464723799172)) (node (lf 8245123388097674) (lf 33333734428) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 15694935983236) (lf 55385102) (lf 15694935983236) (lf 15694935983236)) (node (lf 17486886575278) (lf 34405941296) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 7259959083474570) (lf 10464695169040) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999887) (lf 8950045889560606) (lf 32123999887) (lf 32123999887)) (node (lf 28105872017) (lf 6203737748031496) (lf 28105872017) (lf 28105872017)) (lf 66973367)) (node (node (lf 14430743) (lf 17067432506384) (lf 14430743) (lf 14430743)) (node (lf 32930883237) (lf 8954170937243692) (lf 32930883237) (lf 32930883237)) (node (lf 104091) (lf 31175266316) (lf 104091) (lf 104091)) (lf 67501817))) (node (node (node (lf 9703941) (lf 203083) (lf 9703941) (lf 9703941)) (node (lf 7394316839) (lf 8879676339552280) (lf 7394316839) (lf 7394316839)) (node (lf 25954184879) (lf 65107002) (lf 25954184879) (lf 25954184879)) (node (lf 33481411273) (lf 9023439096567844) (lf 33481411273) (lf 33481411273))) (node (node (lf 44899979) (lf 17480959458328) (lf 44899979) (lf 44899979)) (node (lf 31856089771) (lf 66649116) (lf 31856089771) (lf 31856089771)) (node (lf 5912387393181747208) (lf 16246159497252) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 33870417) (lf 9023440975616050) (lf 33870417) (lf 33870417))) (node (node (lf 12853773) (lf 12526286288912) (lf 12853773) (lf 12853773)) (node (lf 12869137) (lf 13217510218792) (lf 12869137) (lf 12869137)) (node (lf 32939281045) (lf 22852686856) (lf 32939281045) (lf 32939281045)) (lf 66976507)) (node (node (lf 14955017) (lf 17350631946256) (lf 14955017) (lf 14955017)) (node (lf 25683650199) (lf 7261198164197422) (lf 25683650199) (lf 25683650199)) (node (lf 34417520848) (lf 8385307078052878) (lf 34417520848) (lf 34417520848)) (lf 206089))) (node (node (node (lf 51718789) (lf 207203) (lf 51718789) (lf 51718789)) (node (lf 14103629349) (lf 12528165338140) (lf 14103629349) (lf 14103629349)) (node (lf 8950050334534830) (lf 27701320776) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 62772939) (lf 31718955046) (lf 62772939) (lf 62772939))) (node (node (lf 11839114384516) (lf 12804950881324) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468586027) (lf 17065557121054) (lf 8468586027) (lf 8468586027)) (node (lf 8177644761352328) (lf 28369779768) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16807938645) (lf 17624163474488) (lf 16807938645) (lf 16807938645))) (node (node (lf 14313150027912) (lf 11976528384016) (lf 14313150027912) (lf 14313150027912)) (node (lf 25816291472) (lf 17479744648232) (lf 25816291472) (lf 25816291472)) (node (lf 126663) (lf 31711090696) (lf 126663) (lf 126663)) (lf 34560407277)) (node (node (lf 49100435) (lf 10878088920088) (lf 49100435) (lf 49100435)) (node (lf 7664849433) (lf 17350639810606) (lf 7664849433) (lf 7664849433)) (node (lf 117411) (lf 23929578516) (lf 117411) (lf 117411)) (lf 218399))) (node (node (node (lf 70153) (lf 217469) (lf 70153) (lf 70153)) (node (lf 14107824649) (lf 45111324) (lf 14107824649) (lf 14107824649)) (node (lf 34410429616) (lf 34157427836) (lf 34410429616) (lf 34410429616)) (node (lf 122479) (lf 31988440106) (lf 122479) (lf 122479))) (node (node (lf 27821153931) (lf 13426116558906) (lf 27821153931) (lf 27821153931)) (node (lf 5444222897855679502) (lf 6767927609027614) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28105873039) (lf 16386429344872) (lf 28105873039) (lf 28105873039)) (node (lf 32943483573) (lf 32811051116) (lf 32943483573) (lf 32943483573))) (node (node (lf 11416119813) (lf 23391656976) (lf 11416119813) (lf 11416119813)) (node (lf 8527424343074466) (lf 7471616935095340) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 65385113) (lf 22048425996) (lf 65385113) (lf 65385113)) (lf 34560931519)) (node (node (lf 8141329) (lf 33325862936) (lf 8141329) (lf 8141329)) (node (lf 33737762475) (lf 27696077876) (lf 33737762475) (lf 33737762475)) (node (lf 28625445) (lf 6203878945082404) (lf 28625445) (lf 28625445)) (lf 207147)))) (node (node (node (node (lf 99973) (lf 209815) (lf 99973) (lf 99973)) (node (lf 5263726381306497570) (lf 6767926803721240) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471207455) (lf 28501911606) (lf 8471207455) (lf 8471207455)) (node (lf 61198023) (lf 16239836557348) (lf 61198023) (lf 61198023))) (node (node (lf 13764334260870) (lf 33328799760) (lf 13764334260870) (lf 13764334260870)) (node (lf 6588487205) (lf 33334785052) (lf 6588487205) (lf 6588487205)) (node (lf 27038279) (lf 14523470733332) (lf 27038279) (lf 27038279)) (node (lf 29153873) (lf 8388197859500080) (lf 29153873) (lf 29153873))) (node (node (lf 2285640201) (lf 6343651677450256) (lf 2285640201) (lf 2285640201)) (node (lf 32128196239) (lf 28495620126) (lf 32128196239) (lf 32128196239)) (node (lf 43603) (lf 8385168833792008) (lf 43603) (lf 43603)) (lf 34559355625)) (node (node (lf 40185479) (lf 17068237815824) (lf 40185479) (lf 40185479)) (node (lf 32796664996) (lf 6556823522405422) (lf 32796664996) (lf 32796664996)) (node (lf 32815701) (lf 34396504076) (lf 32815701) (lf 32815701)) (lf 34560406209))) (node (node (node (lf 18094597) (lf 218447) (lf 18094597) (lf 18094597)) (node (lf 5299825683971458054) (lf 27688737816) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34276212399) (lf 17070933190714) (lf 34276212399) (lf 34276212399)) (node (lf 33347194056) (lf 6697147621204006) (lf 33347194056) (lf 33347194056))) (node (node (lf 7118946179815563) (lf 26222821404) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23801973389) (lf 17488603052060) (lf 23801973389) (lf 23801973389)) (node (lf 28104298121) (lf 28363485222) (lf 28104298121) (lf 28104298121)) (node (lf 12956659814015024) (lf 60870712) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 21258769) (lf 33323759632) (lf 21258769) (lf 21258769)) (node (lf 17064489) (lf 13218315528232) (lf 17064489) (lf 17064489)) (node (lf 8599858840176788) (lf 8174887233413128) (lf 8599858840176788) (lf 8599858840176788)) (lf 66975475)) (node (node (lf 14863981684872) (lf 20411594776) (lf 14863981684872) (lf 14863981684872)) (node (lf 33201942183) (lf 26889195566) (lf 33201942183) (lf 33201942183)) (node (lf 67219664) (lf 8386131711779854) (lf 67219664) (lf 67219664)) (lf 203021))) (node (node (node (lf 10228231) (lf 216433) (lf 10228231) (lf 10228231)) (node (lf 7661178377) (lf 17338547059740) (lf 7661178377) (lf 7661178377)) (node (lf 98881) (lf 34143796296) (lf 98881) (lf 98881)) (node (lf 8812479994762410) (lf 8317827772620838) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 73231) (lf 12530316241966) (lf 73231) (lf 73231)) (node (lf 6589009423) (lf 6415534129699870) (lf 6589009423) (lf 6589009423)) (node (lf 28089931) (lf 55409726) (lf 28089931) (lf 28089931)) (node (lf 33484564149) (lf 32798992446) (lf 33484564149) (lf 33484564149))) (node (node (lf 75283) (lf 13213483683856) (lf 75283) (lf 75283)) (node (lf 5514450355327091730) (lf 55617576) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 23374409) (lf 8175849306094600) (lf 23374409) (lf 23374409)) (lf 17626208790764)) (node (node (lf 9998687764228108) (lf 6555171302161432) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739115545) (lf 7260511774731316) (lf 8739115545) (lf 8739115545)) (node (lf 118435) (lf 16787446984724) (lf 118435) (lf 118435)) (lf 199973))) (node (node (node (lf 4757210232804084740) (lf 211867) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5370334616419582986) (lf 45636636) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 38467) (lf 17488635034748) (lf 38467) (lf 38467)) (node (lf 29138479) (lf 46166064) (lf 29138479) (lf 29138479))) (node (node (lf 23529857679) (lf 51216448) (lf 23529857679) (lf 23529857679)) (node (lf 32124526251) (lf 8949358694788126) (lf 32124526251) (lf 32124526251)) (node (lf 32132404879) (lf 6202088480577544) (lf 32132404879) (lf 32132404879)) (node (lf 8742593090398388) (lf 9023580025183294) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 28628560531) (lf 6415944567515152) (lf 28628560531) (lf 28628560531)) (node (lf 92725) (lf 7471891813004332) (lf 92725) (lf 92725)) (node (lf 63051) (lf 6204150601765900) (lf 63051) (lf 63051)) (lf 17626477227198)) (node (node (lf 17055249) (lf 6345027140737048) (lf 17055249) (lf 17055249)) (node (lf 17205419660442) (lf 34138553396) (lf 17205419660442) (lf 17205419660442)) (node (lf 62247653) (lf 8174203796737060) (lf 62247653) (lf 62247653)) (lf 198961)))) (node (node (node (node (lf 99975) (lf 222127) (lf 99975) (lf 99975)) (node (lf 24338844293) (lf 25004373016) (lf 24338844293) (lf 24338844293)) (node (lf 17062194735) (lf 17350641907766) (lf 17062194735) (lf 17062194735)) (node (lf 62770855) (lf 27960320036) (lf 62770855) (lf 62770855))) (node (node (lf 11278859) (lf 26212317208) (lf 11278859) (lf 11278859)) (node (lf 14641550885) (lf 17480549957660) (lf 14641550885) (lf 14641550885)) (node (lf 60661447) (lf 14525349788692) (lf 60661447) (lf 60661447)) (node (lf 29151793) (lf 46690354) (lf 29151793) (lf 29151793))) (node (node (lf 4464137) (lf 20438855696) (lf 4464137) (lf 4464137)) (node (lf 8386960926004366) (lf 17070925850654) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 108179) (lf 11425701448712) (lf 108179) (lf 108179)) (lf 17625670871256)) (node (node (lf 41758343) (lf 17069311561744) (lf 41758343) (lf 41758343)) (node (lf 8470687283) (lf 17066903497774) (lf 8470687283) (lf 8470687283)) (node (lf 129757) (lf 19901458446) (lf 129757) (lf 129757)) (lf 201987))) (node (node (node (lf 37032581) (lf 214359) (lf 37032581) (lf 37032581)) (node (lf 12530342511750) (lf 34131213336) (lf 12530342511750) (lf 12530342511750)) (node (lf 34275686071) (lf 28504533056) (lf 34275686071) (lf 34275686071)) (node (lf 28628523) (lf 43544614) (lf 28628523) (lf 28628523))) (node (node (lf 4829408839209325572) (lf 34142485532) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 12117892221068) (lf 13215362732062) (lf 12117892221068) (lf 12117892221068)) (node (lf 31325522569) (lf 55399466) (lf 31325522569) (lf 31325522569)) (node (lf 64875251) (lf 67174456) (lf 64875251) (lf 64875251))) (node (node (lf 23794622089) (lf 6132957760207888) (lf 23794622089) (lf 23794622089)) (node (lf 25950510765) (lf 12806265531432) (lf 25950510765) (lf 25950510765)) (node (lf 6165082517612825622) (lf 13074970472456) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 65918651)) (node (node (lf 29031213192) (lf 12802238986264) (lf 29031213192) (lf 29031213192)) (node (lf 16929599868054) (lf 28499814446) (lf 16929599868054) (lf 16929599868054)) (node (lf 54887) (lf 31712663566) (lf 54887) (lf 54887)) (lf 203023))) (node (node (node (lf 43848327) (lf 203659) (lf 43848327) (lf 43848327)) (node (lf 6587435529) (lf 24441802780) (lf 6587435529) (lf 6587435529)) (node (lf 17068593) (lf 65117262) (lf 17068593) (lf 17068593)) (node (lf 34019333805) (lf 8315629286219818) (lf 34019333805) (lf 34019333805))) (node (node (lf 10615528967) (lf 17478143769646) (lf 10615528967) (lf 10615528967)) (node (lf 14911036943) (lf 17065825557534) (lf 14911036943) (lf 14911036943)) (node (lf 16108059722890) (lf 61974124) (lf 16108059722890) (lf 16108059722890)) (node (lf 34022484709) (lf 34411184196) (lf 34022484709) (lf 34022484709))) (node (node (lf 47000211) (lf 17474107494416) (lf 47000211) (lf 47000211)) (node (lf 25146780339) (lf 33341614120) (lf 25146780339) (lf 25146780339)) (node (lf 56994505) (lf 9023572777425928) (lf 56994505) (lf 56994505)) (lf 17626207213788)) (node (node (lf 25677346447) (lf 8877339877325848) (lf 25677346447) (lf 25677346447)) (node (lf 11056284949046298) (lf 8879267780785204) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 124611) (lf 31714236436) (lf 124611) (lf 124611)) (lf 197927))) (node (node (node (lf 4758337233298133510) (lf 219519) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 23533541003) (lf 12531118139420) (lf 23533541003) (lf 23533541003)) (node (lf 100933) (lf 28355620872) (lf 100933) (lf 100933)) (node (lf 34288293583) (lf 16378886647856) (lf 34288293583) (lf 34288293583))) (node (node (lf 27824823947) (lf 55674452) (lf 27824823947) (lf 27824823947)) (node (lf 25682075279) (lf 8879264827995166) (lf 25682075279) (lf 25682075279)) (node (lf 16383207117966) (lf 6202225919532040) (lf 16383207117966) (lf 16383207117966)) (node (lf 33353271) (lf 8390129521055848) (lf 33353271) (lf 33353271))) (node (node (lf 28635902613) (lf 8949219376785424) (lf 28635902613) (lf 28635902613)) (node (lf 7126927893) (lf 17069318901804) (lf 7126927893) (lf 7126927893)) (node (lf 113363) (lf 9018900389843980) (lf 113363) (lf 113363)) (lf 131713)) (node (node (lf 17052177) (lf 8878301950007320) (lf 17052177) (lf 17052177)) (node (lf 8740697655) (lf 6768205708162102) (lf 8740697655) (lf 8740697655)) (node (lf 64346853) (lf 22860026916) (lf 64346853) (lf 64346853)) (lf 197939))))) (node (node (node (node (node (lf 5639) (lf 214327) (lf 5639) (lf 5639)) (node (lf 26147) (lf 7259958260816920) (lf 26147) (lf 26147)) (node (lf 8740695583) (lf 25817546806) (lf 8740695583) (lf 8740695583)) (node (lf 60132005) (lf 8174890991509540) (lf 60132005) (lf 60132005))) (node (node (lf 20573393541) (lf 12391421077520) (lf 20573393541) (lf 20573393541)) (node (lf 31590276779) (lf 17478939338780) (lf 31590276779) (lf 31590276779)) (node (lf 30791799493) (lf 55384076) (lf 30791799493) (lf 30791799493)) (node (lf 17486886587598) (lf 31721576496) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27829026447) (lf 34156398206) (lf 27829026447) (lf 27829026447)) (node (lf 32123999911) (lf 7472302250819614) (lf 32123999911) (lf 32123999911)) (node (lf 21274129) (lf 8172963088050184) (lf 21274129) (lf 21274129)) (node (lf 66973427) (lf 9023586199198828) (lf 66973427) (lf 66973427))) (node (node (lf 14592727393412) (lf 8878988071037968) (lf 14592727393412) (lf 14592727393412)) (node (lf 15718443541) (lf 34136456236) (lf 15718443541) (lf 15718443541)) (node (lf 128723) (lf 25538100236) (lf 128723) (lf 128723)) (lf 34560932601))) (node (node (node (lf 99987) (lf 209221) (lf 99987) (lf 99987)) (node (lf 15692243223684) (lf 7261195211407384) (lf 15692243223684) (lf 15692243223684)) (node (lf 25954186927) (lf 8950049647657018) (lf 25954186927) (lf 25954186927)) (node (lf 27577929) (lf 34402795556) (lf 27577929) (lf 27577929))) (node (node (lf 44898955) (lf 39880216) (lf 44898955) (lf 44898955)) (node (lf 14641547789) (lf 55617564) (lf 14641547789) (lf 14641547789)) (node (lf 10890807817) (lf 28362960932) (lf 10890807817) (lf 10890807817)) (node (lf 28627537) (lf 31990537266) (lf 28627537) (lf 28627537))) (node (node (lf 4463113) (lf 19337852944) (lf 4463113) (lf 4463113)) (node (lf 6589010449) (lf 33331107880) (lf 6589010449) (lf 6589010449)) (node (lf 6128983214008076308) (lf 8385306272746504) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 32831035)) (node (node (lf 6564361) (lf 34129116176) (lf 6564361) (lf 6564361)) (node (lf 5588619561984091158) (lf 7471892081439790) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 58045137) (lf 22317386766) (lf 58045137) (lf 58045137)) (lf 200969))) (node (node (node (lf 43326085) (lf 220075) (lf 43326085) (lf 43326085)) (node (lf 6587436581) (lf 21216902172) (lf 6587436581) (lf 6587436581)) (node (lf 34275683999) (lf 17070934763584) (lf 34275683999) (lf 34275683999)) (node (lf 62248651) (lf 25544916006) (lf 62248651) (lf 62248651))) (node (node (lf 23257750149) (lf 99880) (lf 23257750149) (lf 23257750149)) (node (lf 16241464264844) (lf 6345027946043422) (lf 16241464264844) (lf 16241464264844)) (node (lf 8177645701663940) (lf 55403570) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8813030826419378) (lf 16386402865208) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28097979021) (lf 17063674395664) (lf 28097979021) (lf 28097979021)) (node (lf 23802239120) (lf 48788520) (lf 23802239120) (lf 23802239120)) (node (lf 108231) (lf 26342361096) (lf 108231) (lf 108231)) (lf 13378874296035420)) (node (node (lf 41760403) (lf 33325856792) (lf 41760403) (lf 41760403)) (node (lf 7664855577) (lf 8880641365023790) (lf 7664855577) (lf 7664855577)) (node (lf 120549) (lf 22855832596) (lf 120549) (lf 120549)) (lf 212253))) (node (node (node (lf 43855495) (lf 212349) (lf 43855495) (lf 43855495)) (node (lf 7663276553) (lf 33855393820) (lf 7663276553) (lf 7663276553)) (node (lf 50691248) (lf 34146942036) (lf 50691248) (lf 50691248)) (node (lf 33885115564) (lf 27961892906) (lf 33885115564) (lf 33885115564))) (node (node (lf 4866635143709728262) (lf 12806293058614) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 14914706983) (lf 17066630866974) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485732878) (lf 16383605267518) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34021427925) (lf 32004693096) (lf 34021427925) (lf 34021427925))) (node (node (lf 7121154581) (lf 6415532250651664) (lf 7121154581) (lf 7121154581)) (node (lf 25146779283) (lf 24204306476) (lf 25146779283) (lf 25146779283)) (node (lf 111257) (lf 9017388561344524) (lf 111257) (lf 111257)) (lf 6886012573489609790)) (node (node (lf 25543126158) (lf 13214557425688) (lf 25543126158) (lf 25543126158)) (node (lf 25684694683) (lf 8879680097648692) (lf 25684694683) (lf 25684694683)) (node (lf 27576901) (lf 8601224480872468) (lf 27576901) (lf 27576901)) (lf 197931)))) (node (node (node (node (lf 71301) (lf 212283) (lf 71301) (lf 71301)) (node (lf 91811) (lf 6767789364766744) (lf 91811) (lf 91811)) (node (lf 8471211567) (lf 26891292726) (lf 8471211567) (lf 8471211567)) (node (lf 29150759) (lf 43020324) (lf 29150759) (lf 29150759))) (node (node (lf 7047339141565572) (lf 13426105548816) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8245948021818506) (lf 17341768297500) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8036632260609156) (lf 16383592684558) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 17486885526702) (lf 9020691928090672) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 7259959083474566) (lf 5569595485728784) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681546895) (lf 26885001246) (lf 25681546895) (lf 25681546895)) (node (lf 54894225) (lf 22047377416) (lf 54894225) (lf 54894225)) (lf 64868023)) (node (node (lf 14433815) (lf 8879262948946960) (lf 14433815) (lf 14433815)) (node (lf 32930883221) (lf 6767792317556782) (lf 32930883221) (lf 32930883221)) (node (lf 128667) (lf 31712139276) (lf 128667) (lf 128667)) (lf 34560930497))) (node (node (node (lf 18092549) (lf 206155) (lf 18092549) (lf 18092549)) (node (lf 5298136284355380230) (lf 8950045084254232) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25954184863) (lf 33871689786) (lf 25954184863) (lf 25954184863)) (node (lf 17073763371208) (lf 22860551206) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 53288587) (lf 42749980) (lf 53288587) (lf 53288587)) (node (lf 23264578189) (lf 33341614108) (lf 23264578189) (lf 23264578189)) (node (lf 5912387943877872648) (lf 16383598451748) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33870385) (lf 49839160) (lf 33870385) (lf 33870385))) (node (node (lf 21242381) (lf 13213483677712) (lf 21242381) (lf 21242381)) (node (lf 12868137) (lf 45636648) (lf 12868137) (lf 12868137)) (node (lf 8600134121530564) (lf 12112896221192) (lf 8600134121530564) (lf 8600134121530564)) (lf 66451187)) (node (node (lf 20574972553) (lf 17488070900752) (lf 20574972553) (lf 20574972553)) (node (lf 33201942195) (lf 17068245680174) (lf 33201942195) (lf 33201942195)) (node (lf 57782480) (lf 9018625780370446) (lf 57782480) (lf 57782480)) (lf 208137))) (node (node (node (lf 51726981) (lf 203117) (lf 51726981) (lf 51726981)) (node (lf 7663276583) (lf 13215362726940) (lf 7663276583) (lf 7663276583)) (node (lf 8950050334530718) (lf 28506630216) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 62772907) (lf 31987391526) (lf 62772907) (lf 62772907))) (node (node (lf 23123270282) (lf 45111331) (lf 23123270282) (lf 23123270282)) (node (lf 6589011471) (lf 8878302755313694) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663880) (lf 31193878584) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16807930421) (lf 31188373566) (lf 16807930421) (lf 16807930421))) (node (node (lf 14317311564940) (lf 12388846817296) (lf 14317311564940) (lf 14317311564940)) (node (lf 91699) (lf 50364456) (lf 91699) (lf 91699)) (node (lf 102039) (lf 31979527176) (lf 102039) (lf 102039)) (lf 34560404205)) (node (node (lf 49100427) (lf 6132958833949720) (lf 49100427) (lf 49100427)) (node (lf 8739121705) (lf 17488078765102) (lf 8739121705) (lf 8739121705)) (node (lf 120551) (lf 8315763772384276) (lf 120551) (lf 120551)) (lf 220447))) (node (node (node (lf 5509489161) (lf 219517) (lf 5509489161) (lf 5509489161)) (node (lf 87595) (lf 17340426115100) (lf 87595) (lf 87595)) (node (lf 34410429616) (lf 17350648199246) (lf 34410429616) (lf 34410429616)) (node (lf 29152847) (lf 32793749546) (lf 29152847) (lf 29152847))) (node (node (lf 21378702983) (lf 51213370) (lf 21378702983) (lf 21378702983)) (node (lf 23802500775) (lf 24469072926) (lf 23802500775) (lf 23802500775)) (node (lf 32132931271) (lf 16386966215788) (lf 32132931271) (lf 32132931271)) (node (lf 8883537143515348) (lf 34421669996) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 11422415381) (lf 17065821887504) (lf 11422415381) (lf 11422415381)) (node (lf 8527149196461202) (lf 17066902973484) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 47691) (lf 8314800625960972) (lf 47691) (lf 47691)) (lf 34560925375)) (node (node (lf 17055261) (lf 17337741758488) (lf 17055261) (lf 17055261)) (node (lf 13081846043802) (lf 28501387316) (lf 13081846043802) (lf 13081846043802)) (node (lf 30722629) (lf 11429459545124) (lf 30722629) (lf 30722629)) (lf 210223)))) (node (node (node (node (lf 71303) (lf 211265) (lf 71303) (lf 71303)) (node (lf 5263725831013024772) (lf 24467500056) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062196783) (lf 65104950) (lf 17062196783) (lf 17062196783)) (node (lf 61197991) (lf 16377276035108) (lf 61197991) (lf 61197991))) (node (node (lf 13764334260868) (lf 33337188368) (lf 13764334260868) (lf 13764334260868)) (node (lf 6588487181) (lf 50364444) (lf 6588487181) (lf 6588487181)) (node (lf 54366919) (lf 14523739169812) (lf 54366919) (lf 54366919)) (node (lf 29153841) (lf 8319478382252080) (lf 29153841) (lf 29153841))) (node (node (lf 4464141) (lf 6414020422152208) (lf 4464141) (lf 4464141)) (node (lf 6697148857535630) (lf 65092638) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 109267) (lf 9018487536109576) (lf 109267) (lf 109267)) (lf 34559349465)) (node (node (lf 48050839) (lf 8879675265810448) (lf 48050839) (lf 48050839)) (node (lf 32796664980) (lf 6767929756511278) (lf 32796664980) (lf 32796664980)) (node (lf 24422941) (lf 8390117173024780) (lf 24422941) (lf 24422941)) (lf 67500737))) (node (node (node (lf 9710085) (lf 211285) (lf 9710085) (lf 9710085)) (node (lf 5299825684776764422) (lf 28494047256) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34276212383) (lf 17350642956346) (lf 34276212383) (lf 34276212383)) (node (lf 33347193032) (lf 7330466323521574) (lf 33347193032) (lf 33347193032))) (node (node (lf 72205) (lf 83484) (lf 72205) (lf 72205)) (node (lf 31856089765) (lf 11978407432222) (lf 31856089765) (lf 31856089765)) (node (lf 31325523593) (lf 55397414) (lf 31325523593) (lf 31325523593)) (node (lf 12956659812966448) (lf 61921336) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 19499129481) (lf 17336668010512) (lf 19499129481) (lf 19499129481)) (node (lf 12866065) (lf 47212584) (lf 12866065) (lf 12866065)) (node (lf 8600133718083732) (lf 9019312169836552) (lf 8600133718083732) (lf 8600133718083732)) (lf 66975467)) (node (node (lf 29031214228) (lf 11977602119704) (lf 29031214228) (lf 29031214228)) (node (lf 13081309170838) (lf 17069319426094) (lf 13081309170838) (lf 13081309170838)) (node (lf 52837) (lf 16374323245070) (lf 52837) (lf 52837)) (lf 206093))) (node (node (node (lf 10231303) (lf 218023) (lf 10231303) (lf 10231303)) (node (lf 14107824679) (lf 17475986537500) (lf 14107824679) (lf 14107824679)) (node (lf 8740696625) (lf 8951013599386696) (lf 8740696625) (lf 8740696625)) (node (lf 121453) (lf 8319477040074790) (lf 121453) (lf 121453))) (node (node (lf 6316368399) (lf 12805219316782) (lf 6316368399) (lf 6316368399)) (node (lf 14911036967) (lf 6556271619103774) (lf 14911036967) (lf 14911036967)) (node (lf 20747787) (lf 55412804) (lf 20747787) (lf 20747787)) (node (lf 34021435093) (lf 27968708676) (lf 34021435093) (lf 34021435093))) (node (node (lf 13380115) (lf 37769232) (lf 13380115) (lf 13380115)) (node (lf 5516420955310679586) (lf 127016) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 23374361) (lf 8389841758244872) (lf 23374361) (lf 23374361)) (lf 17626208790748)) (node (node (lf 81439) (lf 6766277536267288) (lf 81439) (lf 81439)) (node (lf 10981448363298840) (lf 17066905070644) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 124651) (lf 17612083851284) (lf 124651) (lf 124651)) (lf 202021))) (node (node (node (lf 4758336132710927364) (lf 213375) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 5372023466279846922) (lf 14179586563100) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101059) (lf 14519709476872) (lf 101059) (lf 101059)) (node (lf 17074804271) (lf 14317294481456) (lf 17074804271) (lf 17074804271))) (node (node (lf 27824824975) (lf 52528712) (lf 27824824975) (lf 27824824975)) (node (lf 25682075303) (lf 6768202486936606) (lf 25682075303) (lf 25682075303)) (node (lf 32132402831) (lf 18826139656) (lf 32132402831) (lf 32132402831)) (node (lf 8883330578753716) (lf 8319482677219408) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 28635900563) (lf 24196966416) (lf 28635900563) (lf 28635900563)) (node (lf 7664330277) (lf 17067439846444) (lf 7664330277) (lf 7664330277)) (node (lf 38427) (lf 11701116228620) (lf 38427) (lf 38427)) (lf 17626477223102)) (node (node (lf 7614993) (lf 23125317656) (lf 7614993) (lf 7614993)) (node (lf 17205014647962) (lf 17070126308404) (lf 17205014647962) (lf 17205014647962)) (node (lf 64344805) (lf 8314941286140964) (lf 64344805) (lf 64344805)) (lf 201009)))) (node (node (node (node (lf 75403) (lf 198981) (lf 75403) (lf 75403)) (node (lf 30783396517) (lf 17067434603544) (lf 30783396517) (lf 30783396517)) (node (lf 17062194719) (lf 17488080862262) (lf 17062194719) (lf 17062194719)) (node (lf 64868007) (lf 31181557796) (lf 64868007) (lf 64868007))) (node (node (lf 11279883) (lf 12391423174680) (lf 11279883) (lf 11279883)) (node (lf 14641550861) (lf 52465692) (lf 14641550861) (lf 14641550861)) (node (lf 54365831) (lf 14526155098132) (lf 54365831) (lf 54365831)) (node (lf 33873489) (lf 16241715605554) (lf 33873489) (lf 33873489))) (node (node (lf 6581132809) (lf 17062869086224) (lf 6581132809) (lf 6581132809)) (node (lf 8386960790473870) (lf 17350635616286) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 109141) (lf 22315813896) (lf 109141) (lf 109141)) (lf 17144231350488)) (node (node (lf 48053911) (lf 27686640656) (lf 48053911) (lf 48053911)) (node (lf 7664854567) (lf 8949360842271790) (lf 7664854567) (lf 7664854567)) (node (lf 66435797) (lf 5851894829828110) (lf 66435797) (lf 66435797)) (lf 203659))) (node (node (node (lf 39129733) (lf 218455) (lf 39129733) (lf 39129733)) (node (lf 15829952974498) (lf 17070924277784) (lf 15829952974498) (lf 15829952974498)) (node (lf 25684696735) (lf 65110080) (lf 25684696735) (lf 25684696735)) (node (lf 29152811) (lf 13078997004326) (lf 29152811) (lf 29152811))) (node (node (lf 9431338016052228) (lf 12391424747550) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 16241464267940) (lf 41439262) (lf 16241464267940) (lf 16241464267940)) (node (lf 31329723081) (lf 14523746509872) (lf 31329723081) (lf 31329723081)) (node (lf 65923827) (lf 16380765699128) (lf 65923827) (lf 65923827))) (node (node (lf 28089589385) (lf 6344063994313744) (lf 28089589385) (lf 28089589385)) (node (lf 23802501777) (lf 47737896) (lf 23802501777) (lf 23802501777)) (node (lf 111315) (lf 15961199505416) (lf 111315) (lf 111315)) (lf 8954181570909370)) (node (node (lf 79387) (lf 13214557419544) (lf 79387) (lf 79387)) (node (lf 16930540702870) (lf 65100846) (lf 16930540702870) (lf 16930540702870)) (node (lf 58987) (lf 31981100046) (lf 58987) (lf 58987)) (lf 204047))) (node (node (node (lf 52236935) (lf 215971) (lf 52236935) (lf 52236935)) (node (lf 14105727525) (lf 24979722268) (lf 14105727525) (lf 14105727525)) (node (lf 17331155505) (lf 33876932686) (lf 17331155505) (lf 17331155505)) (node (lf 34019330733) (lf 23935345706) (lf 34019330733) (lf 34019330733))) (node (node (lf 10615537167) (lf 12806024623156) (lf 10615537167) (lf 10615537167)) (node (lf 6319525391) (lf 8878440194268190) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 62498414) (lf 106063) (lf 106063)) (node (lf 34022484693) (lf 31193092176) (lf 34022484693) (lf 34022484693))) (node (node (lf 47001235) (lf 23123220496) (lf 47001235) (lf 47001235)) (node (lf 24609384083) (lf 33887942696) (lf 24609384083) (lf 24609384083)) (node (lf 65385173) (lf 5850382732893196) (lf 65385173) (lf 65385173)) (lf 130687)) (node (node (lf 25677344399) (lf 8947708622027800) (lf 25677344399) (lf 25677344399)) (node (lf 11056284949042202) (lf 7050092735397940) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 124579) (lf 31982672916) (lf 124579) (lf 124579)) (lf 200999))) (node (node (node (lf 4758337233298133508) (lf 221567) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31587130027) (lf 13218315528220) (lf 31587130027) (lf 31587130027)) (node (lf 13578310213) (lf 55382024) (lf 13578310213) (lf 13578310213)) (node (lf 34288293551) (lf 25547537456) (lf 34288293551) (lf 34288293551))) (node (node (lf 27829018251) (lf 127171) (lf 27829018251) (lf 27829018251)) (node (lf 32128197295) (lf 8949633572697118) (lf 32128197295) (lf 32128197295)) (node (lf 16383207115918) (lf 9776433994760) (lf 16383207115918) (lf 16383207115918)) (node (lf 65400563) (lf 8601235755161704) (lf 65400563) (lf 65400563))) (node (node (lf 28635900549) (lf 6556819495873552) (lf 28635900549) (lf 28635900549)) (node (lf 15717393957) (lf 27693980716) (lf 15717393957) (lf 15717393957)) (node (lf 113355) (lf 23659044876) (lf 113355) (lf 113355)) (lf 33881725)) (node (node (lf 19799807111184) (lf 8948670694709272) (lf 19799807111184) (lf 19799807111184)) (node (lf 8740697647) (lf 25012237366) (lf 8740697647) (lf 8740697647)) (node (lf 62245573) (lf 8315216164049956) (lf 62245573) (lf 62245573)) (lf 199987))))) (node (node (node (node (node (lf 9735) (lf 220471) (lf 9735) (lf 9735)) (node (lf 84643) (lf 17065823984664) (lf 84643) (lf 84643)) (node (lf 17062723127) (lf 17068247777334) (lf 17062723127) (lf 17062723127)) (node (lf 118375) (lf 8315628480913444) (lf 118375) (lf 118375))) (node (node (lf 27017941637) (lf 12528860032016) (lf 27017941637) (lf 27017941637)) (node (lf 6556273527833738) (lf 13218583964700) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 15696547384002) (lf 16246153205772) (lf 15696547384002) (lf 15696547384002)) (node (lf 17486886587566) (lf 31990012976) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6132957785691270) (lf 34156414590) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25681548943) (lf 17068241485854) (lf 25681548943) (lf 25681548943)) (node (lf 21271057) (lf 8313700577454088) (lf 21271057) (lf 21271057)) (node (lf 64874167) (lf 9023998516062316) (lf 64874167) (lf 64874167))) (node (node (lf 14592728181380) (lf 8949356815739920) (lf 14592728181380) (lf 14592728181380)) (node (lf 15717386773) (lf 17070929520684) (lf 15717386773) (lf 15717386773)) (node (lf 108187) (lf 26343409676) (lf 108187) (lf 108187)) (lf 67501821))) (node (node (node (lf 6836920372497540) (lf 211273) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8034429470852228) (lf 7472301445513240) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25954186911) (lf 17069322571834) (lf 25954186911) (lf 25954186911)) (node (lf 27562537) (lf 8175853064191012) (lf 27562537) (lf 27562537))) (node (node (lf 53287563) (lf 51195928) (lf 53287563) (lf 53287563)) (node (lf 23801976485) (lf 127004) (lf 23801976485) (lf 23801976485)) (node (lf 14112033289) (lf 55396388) (lf 14112033289) (lf 14112033289)) (node (lf 28627505) (lf 32795846706) (lf 28627505) (lf 28627505))) (node (node (lf 6581131785) (lf 11976528377872) (lf 6581131785) (lf 6581131785)) (node (lf 12869161) (lf 12530312829992) (lf 12869161) (lf 12869161)) (node (lf 32940337861) (lf 9018624975064072) (lf 32940337861) (lf 32940337861)) (lf 33355323)) (node (node (lf 14955029) (lf 8880637338491920) (lf 14955029) (lf 14955029)) (node (lf 5588619561984085014) (lf 17067440370734) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 67484369) (lf 6907563439311886) (lf 67484369) (lf 67484369)) (lf 201993))) (node (node (node (lf 51714693) (lf 197987) (lf 51714693) (lf 51714693)) (node (lf 7661178405) (lf 11978407427100) (lf 7661178405) (lf 7661178405)) (node (lf 34275679903) (lf 17350644529216) (lf 34275679903) (lf 34275679903)) (node (lf 62248619) (lf 26350225446) (lf 62248619) (lf 62248619))) (node (node (lf 11839114384516) (lf 12392634017836) (lf 11839114384516) (lf 11839114384516)) (node (lf 89647) (lf 23126890526) (lf 89647) (lf 89647)) (node (lf 7614145052117128) (lf 16383602121778) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 125557) (lf 17623358165048) (lf 125557) (lf 125557))) (node (node (lf 28097979017) (lf 8877338803584016) (lf 28097979017) (lf 28097979017)) (node (lf 13217941772432) (lf 33334785064) (lf 13217941772432) (lf 13217941772432)) (node (lf 126675) (lf 27952979976) (lf 126675) (lf 126675)) (lf 13378874296031324)) (node (node (lf 41760395) (lf 17337741752344) (lf 41760395) (lf 41760395)) (node (lf 8739122729) (lf 17070930044974) (lf 8739122729) (lf 8739122729)) (node (lf 124645) (lf 23661142036) (lf 124645) (lf 124645)) (lf 218397))) (node (node (node (lf 52252295) (lf 213919) (lf 52252295) (lf 52252295)) (node (lf 14107828777) (lf 34124353564) (lf 14107828777) (lf 14107828777)) (node (lf 34410429616) (lf 66187388) (lf 34410429616) (lf 34410429616)) (node (lf 17349179197612) (lf 31183130666) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 21378702987) (lf 51211318) (lf 21378702987) (lf 21378702987)) (node (lf 14910508559) (lf 8949221255833630) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485730830) (lf 16246167885892) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34021427893) (lf 34420621416) (lf 34021427893) (lf 34021427893))) (node (node (lf 11416121877) (lf 6556269740055568) (lf 11416121877) (lf 11416121877)) (node (lf 32664022707) (lf 17066634537004) (lf 32664022707) (lf 32664022707)) (node (lf 65385161) (lf 5992632050796556) (lf 65385161) (lf 65385161)) (lf 6885977045520137278)) (node (node (lf 13078081645710) (lf 39866392) (lf 13078081645710) (lf 13078081645710)) (node (lf 33738815147) (lf 8950048842350644) (lf 33738815147) (lf 33738815147)) (node (lf 27576869) (lf 9023436949084180) (lf 27576869) (lf 27576869)) (lf 199979)))) (node (node (node (node (lf 75397) (lf 220475) (lf 75397) (lf 75397)) (node (lf 7125357093) (lf 24199063576) (lf 7125357093) (lf 7125357093)) (node (lf 8471211551) (lf 17069321523254) (lf 8471211551) (lf 8471211551)) (node (lf 62771943) (lf 13078728568868) (lf 62771943) (lf 62771943))) (node (node (lf 13763258682500) (lf 42803216) (lf 13763258682500) (lf 13763258682500)) (node (lf 8245948290253962) (lf 13219120837660) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 15696546595972) (lf 14521860114452) (lf 15696546595972) (lf 15696546595972)) (node (lf 29153897) (lf 8177091625394224) (lf 29153897) (lf 29153897))) (node (node (lf 7259959083209862) (lf 10464698314768) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196263) (lf 17069315231774) (lf 32128196263) (lf 32128196263)) (node (lf 54891153) (lf 6696318960945160) (lf 54891153) (lf 54891153)) (lf 8953906156129462)) (node (node (lf 40185491) (lf 8949631693648912) (lf 40185491) (lf 40185491)) (node (lf 32930876053) (lf 7471479764576302) (lf 32930876053) (lf 32930876053)) (node (lf 17209452237978) (lf 31980575756) (lf 17209452237978) (lf 17209452237978)) (lf 67501761))) (node (node (node (lf 5511685) (lf 210255) (lf 5511685) (lf 5511685)) (node (lf 5299825684777029154) (lf 26883428376) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34276212407) (lf 34140126266) (lf 34276212407) (lf 34276212407)) (node (lf 33347194084) (lf 12116922753062) (lf 33347194084) (lf 33347194084))) (node (node (lf 44906123) (lf 24201947164) (lf 44906123) (lf 44906123)) (node (lf 31855040165) (lf 33887942684) (lf 31855040165) (lf 31855040165)) (node (lf 27030030985) (lf 14523475451942) (lf 27030030985) (lf 27030030985)) (node (lf 27566641) (lf 51415096) (lf 27566641) (lf 27566641))) (node (node (lf 12853769) (lf 37763088) (lf 12853769) (lf 12853769)) (node (lf 17064493) (lf 33331633192) (lf 17064493) (lf 17064493)) (node (lf 7755433910044820) (lf 23657996296) (lf 7755433910044820) (lf 7755433910044820)) (lf 66451179)) (node (node (lf 29165431433) (lf 8954167179147280) (lf 29165431433) (lf 29165431433)) (node (lf 24608853655) (lf 8879679292342318) (lf 24608853655) (lf 24608853655)) (node (lf 67221720) (lf 22854259726) (lf 67221720) (lf 67221720)) (lf 198925))) (node (node (node (lf 69127) (lf 205711) (lf 69127) (lf 69127)) (node (lf 6587436553) (lf 41434140) (lf 6587436553) (lf 6587436553)) (node (lf 8950050333482142) (lf 65114184) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 65918635) (lf 32792700966) (lf 65918635) (lf 65918635))) (node (node (lf 23122482308) (lf 51206188) (lf 23122482308) (lf 23122482308)) (node (lf 14911036971) (lf 8948671500015646) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701662856) (lf 31730751544) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 13096641922902068) (lf 31725246526) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14317311564936) (lf 12526286295056) (lf 14317311564936) (lf 14317311564936)) (node (lf 7933291059) (lf 33336361000) (lf 7933291059) (lf 7933291059)) (node (lf 126615) (lf 32784836616) (lf 126615) (lf 126615)) (lf 34560400093)) (node (node (lf 12803069781130) (lf 6344065068055576) (lf 12803069781130) (lf 12803069781130)) (node (lf 8739121689) (lf 8954171205679150) (lf 8739121689) (lf 8739121689)) (node (lf 124647) (lf 38826004) (lf 124647) (lf 124647)) (lf 205089))) (node (node (node (lf 9808650761) (lf 221565) (lf 9808650761) (lf 9808650761)) (node (lf 7931189803) (lf 12392873352220) (lf 7931189803) (lf 7931189803)) (node (lf 67207856) (lf 17488087153742) (lf 67207856) (lf 67207856)) (node (lf 33349199) (lf 34404368426) (lf 33349199) (lf 33349199))) (node (node (lf 23526186631) (lf 17480968371258) (lf 23526186631) (lf 23526186631)) (node (lf 25682075307) (lf 17066899303454) (lf 25682075307) (lf 25682075307)) (node (lf 32132931215) (lf 16799283079276) (lf 32132931215) (lf 32132931215)) (node (lf 8883537143515316) (lf 34422194286) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 4973805503337735172) (lf 8878438315219984) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8527424074368146) (lf 8949360573836332) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 63069) (lf 8174200575511564) (lf 63069) (lf 63069)) (lf 34291441343)) (node (node (lf 8139281) (lf 17475181236248) (lf 8139281) (lf 8139281)) (node (lf 17205419664554) (lf 65103924) (lf 17205419664554) (lf 17205419664554)) (node (lf 30722597) (lf 22323153956) (lf 30722597) (lf 30722597)) (lf 216367)))) (node (node (node (node (lf 75399) (lf 217409) (lf 75399) (lf 75399)) (node (lf 5263726380768838660) (lf 17066897730584) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062196767) (lf 33870641206) (lf 17062196767) (lf 17062196767)) (node (lf 64872167) (lf 17614231334948) (lf 64872167) (lf 64872167))) (node (node (lf 71179) (lf 17339223439376) (lf 71179) (lf 71179)) (node (lf 14642600491) (lf 14594320924700) (lf 14642600491) (lf 14642600491)) (node (lf 60658375) (lf 28358766612) (lf 60658375) (lf 60658375)) (node (lf 33873513) (lf 8389847126954032) (lf 33873513) (lf 33873513))) (node (node (lf 6581132813) (lf 6554757911556112) (lf 6581132813) (lf 6581132813)) (node (lf 8386960926004390) (lf 33864349726) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 108227) (lf 6203875186985992) (lf 108227) (lf 108227)) (lf 9024343486091480)) (node (node (lf 41758355) (lf 8950044010512400) (lf 41758355) (lf 41758355)) (node (lf 32796657812) (lf 24473267246) (lf 32796657812) (lf 32796657812)) (node (lf 32815645) (lf 8601223407130636) (lf 32815645) (lf 32815645)) (lf 67498689))) (node (node (node (lf 18098693) (lf 214357) (lf 18098693) (lf 18098693)) (node (lf 24607805063) (lf 65089560) (lf 24607805063) (lf 24607805063)) (node (lf 25684700847) (lf 26893914176) (lf 25684700847) (lf 25684700847)) (node (lf 120427) (lf 8174891259944998) (lf 120427) (lf 120427))) (node (node (lf 3896777227) (lf 99868) (lf 3896777227) (lf 3896777227)) (node (lf 31856089741) (lf 12390725865502) (lf 31856089741) (lf 31856089741)) (node (lf 31327621829) (lf 15971282112550) (lf 31327621829) (lf 31327621829)) (node (lf 124531) (lf 62446648) (lf 124531) (lf 124531))) (node (node (lf 23794622093) (lf 17474107488272) (lf 23794622093) (lf 23794622093)) (node (lf 17064465) (lf 33333209128) (lf 17064465) (lf 17064465)) (node (lf 61017) (lf 12250335175688) (lf 61017) (lf 61017)) (lf 66975419)) (node (node (lf 14863981684872) (lf 12389920552984) (lf 14863981684872) (lf 14863981684872)) (node (lf 16930540709030) (lf 8950597792862254) (lf 16930540709030) (lf 16930540709030)) (node (lf 58981) (lf 17611278544910) (lf 58981) (lf 58981)) (lf 197903))) (node (node (node (lf 37556871) (lf 219505) (lf 37556871) (lf 37556871)) (node (lf 14103629321) (lf 23365963804) (lf 14103629321) (lf 14103629321)) (node (lf 17071673) (lf 17350646626376) (lf 17071673) (lf 17071673)) (node (lf 32823853) (lf 8389845784776742) (lf 32823853) (lf 32823853))) (node (node (lf 10611335695) (lf 51207214) (lf 10611335695) (lf 10611335695)) (node (lf 8468585999) (lf 6767377853209630) (lf 8468585999) (lf 8468585999)) (node (lf 11618137542525962) (lf 55418960) (lf 11618137542525962) (lf 11618137542525962)) (node (lf 34021435061) (lf 31189946436) (lf 34021435061) (lf 34021435061))) (node (node (lf 39660179) (lf 33323765776) (lf 39660179) (lf 39660179)) (node (lf 5516420680164066322) (lf 66123816) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 23368217) (lf 9023160460562440) (lf 23368217) (lf 23368217)) (lf 17626208786652)) (node (node (lf 16530959) (lf 21246262296) (lf 16530959) (lf 16530959)) (node (lf 95803) (lf 8878992902876212) (lf 95803) (lf 95803)) (node (lf 120515) (lf 25540197396) (lf 120515) (lf 120515)) (lf 204069))) (node (node (node (lf 4758337232222555140) (lf 215423) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372024290913567754) (lf 33331633180) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102083) (lf 14522125405192) (lf 102083) (lf 102083)) (node (lf 17074802255) (lf 15966568214576) (lf 17074802255) (lf 17074802255))) (node (node (lf 27829019279) (lf 54101582) (lf 27829019279) (lf 27829019279)) (node (lf 23802498703) (lf 25005945886) (lf 23802498703) (lf 23802498703)) (node (lf 16383207118022) (lf 8313150821636104) (lf 16383207118022) (lf 16383207118022)) (node (lf 8883537139837108) (lf 8389851421921360) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 24333593221) (lf 7260369503938576) (lf 24333593221) (lf 24333593221)) (node (lf 7664330261) (lf 25814925356) (lf 7664330261) (lf 7664330261)) (node (lf 63003) (lf 22853735436) (lf 63003) (lf 63003)) (lf 17626476174526)) (node (node (lf 17054233) (lf 7470927055968280) (lf 17054233) (lf 17054233)) (node (lf 8809174868251802) (lf 17350641383476) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 61196997) (lf 9018628733160484) (lf 61196997) (lf 61196997)) (lf 203057)))) (node (node (node (node (lf 83595) (lf 200005) (lf 83595) (lf 83595)) (node (lf 12392634598532) (lf 8949632767390744) (lf 12392634598532) (lf 12392634598532)) (node (lf 17062190623) (lf 25818595386) (lf 17062190623) (lf 17062190623)) (node (lf 60657319) (lf 31718430756) (lf 60657319) (lf 60657319))) (node (node (lf 19682827) (lf 13424765463576) (lf 19682827) (lf 19682827)) (node (lf 6588484109) (lf 33338462236) (lf 6588484109) (lf 6588484109)) (node (lf 8106588688450694) (lf 15971277393940) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33873457) (lf 25548061746) (lf 33873457) (lf 33873457))) (node (node (lf 10876100105) (lf 8876926486720528) (lf 10876100105) (lf 10876100105)) (node (lf 90673) (lf 17488074570782) (lf 90673) (lf 90673)) (node (lf 15725791765) (lf 6696456399899656) (lf 15725791765) (lf 15725791765)) (lf 17625670865112)) (node (node (lf 48049799) (lf 28491950096) (lf 48049799) (lf 48049799)) (node (lf 7664854551) (lf 6768204634420270) (lf 7664854551) (lf 7664854551)) (node (lf 48719) (lf 11289067800590) (lf 48719) (lf 48719)) (lf 206083))) (node (node (node (lf 43324037) (lf 210267) (lf 43324037) (lf 43324037)) (node (lf 15828877395078) (lf 17350634043416) (lf 15828877395078) (lf 15828877395078)) (node (lf 34275686047) (lf 33873262656) (lf 34275686047) (lf 34275686047)) (node (lf 28087851) (lf 15965226037286) (lf 28087851) (lf 28087851))) (node (node (lf 9432437527680004) (lf 51199006) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 8315629705185420) (lf 33327435806) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 29180138121) (lf 28366106672) (lf 29180138121) (lf 29180138121)) (node (lf 64349875) (lf 15970863194168) (lf 64349875) (lf 64349875))) (node (node (lf 28097979023) (lf 6414432739015696) (lf 28097979023) (lf 28097979023)) (node (lf 25950510737) (lf 33333734440) (lf 25950510737) (lf 25950510737)) (node (lf 111303) (lf 16236078460936) (lf 111303) (lf 111303)) (lf 129661)) (node (node (lf 8141339) (lf 13764315330584) (lf 8141339) (lf 8141339)) (node (lf 8668436843023510) (lf 33868544046) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 58947) (lf 22050523156) (lf 58947) (lf 58947)) (lf 206095))) (node (node (node (lf 39657095) (lf 199555) (lf 39657095) (lf 39657095)) (node (lf 7661177353) (lf 25786601500) (lf 7661177353) (lf 7661177353)) (node (lf 33849905) (lf 34145369166) (lf 33849905) (lf 33849905)) (node (lf 33885115620) (lf 44593194) (lf 33885115620) (lf 33885115620))) (node (node (lf 4865508142411944966) (lf 33333265972) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14910510631) (lf 8948808938970142) (lf 14910510631) (lf 14910510631)) (node (lf 10892383759) (lf 64071284) (lf 10892383759) (lf 10892383759)) (node (lf 34022484661) (lf 31729965136) (lf 34022484661) (lf 34022484661))) (node (node (lf 7400970914441363) (lf 17065553451024) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32662973107) (lf 34156379176) (lf 32662973107) (lf 32662973107)) (node (lf 56994457) (lf 6202226456402956) (lf 56994457) (lf 56994457)) (lf 6886012574028586078)) (node (node (lf 21381065870) (lf 12389920559128) (lf 21381065870) (lf 21381065870)) (node (lf 5660817893911712794) (lf 25817022516) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 8530729332999330) (lf 32787982356) (lf 8530729332999330) (lf 8530729332999330)) (lf 202023))) (node (node (node (lf 20573393543) (lf 11221713563664) (lf 20573393543) (lf 20573393543)) (node (lf 25144153739) (lf 47212572) (lf 25144153739) (lf 25144153739)) (node (lf 11406618186253316) (lf 14525346642952) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 34288291535) (lf 26352846896) (lf 34288291535) (lf 34288291535))) (node (node (lf 23529856647) (lf 66160252) (lf 23529856647) (lf 23529856647)) (node (lf 32124526223) (lf 7050089782607902) (lf 32124526223) (lf 32124526223)) (node (lf 16383071587470) (lf 19094576136) (lf 16383071587470) (lf 16383071587470)) (node (lf 66974455) (lf 8601373194116200) (lf 66974455) (lf 66974455))) (node (node (lf 12389946041476) (lf 24465402896) (lf 12389946041476) (lf 12389946041476)) (node (lf 15717393941) (lf 28499290156) (lf 15717393941) (lf 15717393941)) (node (lf 128733) (lf 8315625259687948) (lf 128733) (lf 128733)) (lf 17347443265)) (node (node (lf 18979) (lf 6345164579691544) (lf 18979) (lf 18979)) (node (lf 8740697631) (lf 17067442467894) (lf 8740697631) (lf 8740697631)) (node (lf 62245541) (lf 12116654317604) (lf 62245541) (lf 62245541)) (lf 202035))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc5da1dac76a2a7876d838cf8e42290d9837ce1682b60db0ca8abe0da60af3c4a0ad7dfc8767df60d72778215834cb0280060cf0449e51832c10a03f804d401d006831d0ce40660c33919fe182fc07606560bb33ea0b73828e122ef503340d903182cd0f2418d0aa41860af3958ee582aca9e0f060a73caa091828c69e0dd609f3509d09826c87e78960973c3a0932cd8b5d298c2f6298600f2d0883e803608f1ad8729822cc2a3186087051804d820ce5a3aa607f3818e3581ecbf21106077216a07602b83c981dc85a8019f8e81cc38a013606f2139e2581acb3a2985e9f28a9e9d819c04e818c38e0ef4f9b40d8f99817c3be816c27a0dc500b42e9009815ce0237e8bbd7e9ce623aa50e37e990e1814c86a3b98b1a0f0604f39a8e662ef604b02182fe811c03a06760431709d0d80fce6e21f8ef180eca2a2984a5b28a8a5904ac2b61b44127049801604a60372cd8ea980ccc1e80bcbe6318602b33e8d022ef60273698dc22ef60231ad87d9807ce4a3a2601b1a79d3d805c6b61f860132b58369803cce23b1600b1e28749801c85a800c33a0f05fff2b59fad7fec38e07383bd403d0364035ff743990e17fcce060ce9fef1ad87717facb4237d880e3b05fe73cb88d17f8cb4237d883a3b05fdb2ae8b327f65fdf37d880e7f25fd324a8999432d0ce43250d34349fd2291506f41b8e8a42e90d17f6cf2e2d75fd72b59fb57f4d0ba41b5fcf21c833a7895fcb2d08e463bf9f9e3b09fc74329fc343390e97efce6e37f8f1a2148ee57eacac67ea5fbb2b18ee62bf8b5d7edc3220da5fb33078ee17ebc32a0da4da33688db62ef4f974228f953e2d0ce3e25fab2cd8f222d75fa743990297e8c32a38587717e7cefe7e6ce463a25f970c89e257e4caba38d5f8f0e383c110ac07210a5e07052860a7815f8b03b8fb73ed90be3d15f8730f8c3a2a85f833268d0d7dfce6e7dece163b94e431048c3e3905f77021819d7dcc4fa2ef5f6f052818d7dacbe63175f672fa8c5d7d8cbe63315f5f323814a1588519172c74230685c97d6cbf63335f1f0578b1d068c41a7c7419b066801a0685f572b38aa17a8cc363269ea21215e931069e917d4cc023774c3330c89f17d3cc7a170813a13a5f4b17b8c2a7b45f470f593797a4c2b61c69e917d0c13a16e84e9172c3fe12385ca1175f370559f357cfc1460675f3b3f28fa17cdc5e21455f337b28fa17cbc2b67cac0860bf5f2724c804d240c8e228f8901294ca520c25f231068b9a2ea848600b86e17c7c02a00e84862e786e17c6cbea3185f170ad80962958309390c0ce1204c970258c9538cce322a08e417c4c39a0e5804d3d8d0c23d85f0f3f48f3a7805f0b09586717c1cbaa3435f0318180c21458b9a1215eff08b86717b7cc1e7b75efb3ed90be3f986717bdcbfe33043bb0ee820d7bcc08a067509b42d9099241c8e22f68a3e2414ff7052819d3add0be3fd4ea73a98afe3ad5eef09581757bac0921ca5ee70338aa17b8cc9a30786127b7ceda3435edb3078c6142ccc1e3175047411909e42c491f23a891d7b5c2220645ed3030847d7b3c47611e802a2e6851d7b2d0be3ed4fbf3078e263174f3b3ce8fbd3e7d09e3e75ec723b80c627a8c3224f5ec33218c8a2c75ebf3ee8fcf4308fcd7a9c40e1769eba1118b862e29ea57aec016006847e2e685157adc5da14446a70aa86a57acc8ea0268c0a2455eaf23a809a30289197aac8ea0268c0a2474fcb42f8fc93fed0c23fe400f102800e02786ae1cc84817a9c47e7a8c02a1454f6b4218f697a7cb322985e9b3d99e9742d90417a4cd7e1b75e8f103809a30284457a2ca3e4fb4fab42d8fa97a1c3da5354bd72f5806a10c5e13328816214650933ce90922e05e073268515334cb322ac8b59332ccca2e28cd1780c40602a85ba1185dff3078c59086cbfa3a84217085802a08658976258a0e78458977848a0a6255dfb77e9dfd4d4d2f24d48d9a4d55dfb7819dfa3489e0177fde0677f5e134ce8a064cc56f70298c16118564b5928c4e5bd5e077818d463479e11781de0634b9e0d7a0c15a2c7561f0558c8e1474c6b31a961d79fcac22878b5931acc4e55f4c6731a8b863195e7b28a8ab22a85e771829e733268d1179bc7c21b88baa1475e6b3278515799de663578d527615e6773b8d4a73c5e631fa9e5f39d8e722ef5e5b78a83ce267c38e01349932678a7e2644c9723a8a56300891d324cc963248b1d795cad20db5e532b48371419c38e0594f433d09065793cac22849e3e7918afa3b68b55792c4f21f95e472849e4324a89f978fc92a28489f178ece6e3ba5e373988eb178cda2e69684aa6995e2f326851d346cb9e2ea8d863448ef1345cd1a2e68d151f7cad60dc43770e087b50d8c3762a183611f6c7de2c687d978ac32e0e283cd32ec6221214cb732d8cba2ef5e270e483c1788cd323499dc5053de22053980e1e297c5788d45250b8782508414f1e787925ea4147051814e2c75e1f0ad86d9786c3fe10a5e170218191) (ReplayFast.packedGroup 6 0x8a8cc06376629f366a01d8a6ce063c6a1122178e3e3b98eee370a297307a04d8a4ce3e39a8e668a3cc1e2fa8bbd8a2c82a87460170e4a0158a1c08a11362832fda27f3208bbd89ec8663b961133c6a11189dde9623f4cff30a80161204cf733f8cf62ef62732fe891589bc04e89ac38e07d83bd899ccde3919ff687f8ec606987f20f262634398361897c93e2a8625b0b69bc1895caca0da6253378a24f36682da6ef624b0c6a0c2891cdf629d90ed890cb9e377623f300890d437c7b6407d01e437623b3c5a11135ecd7a377623739b8ef188cc32a035837188bc92a27b622b0ca8371889c61679c62232a69e51887c08e244621b078804d885c1f207f804d32ec0c232e621337f8ee1883c9ce08e8d691b3c6ce362620b37da19d881ca9e0dc62030c8837187fdff64178e463378ebe29c89cd87ecc823315f7b3c39f7987dc88a0f061f3023891587bcb420c58df641590f63af60b3271a0b23af61eb0508195046c08204661e7385888a3bc61e321fa1d9877c02e0bf61db39b8ee5875d0623e461d33388ec5873ca9638f61cb7fd904d871c08606361c338386be36261bf2b98ebd42fcab242f4e7739d9f35864c03a0bf4c930cca191279cc9227989b586ec92a27c61b7020891186cca9a27c61af050819d42ec33e42e61ab0d29a7d42bc9ce82c8ec53d0cf4242b61a70ac83bd868c32e013619f3918b45866c3be0e48895865cc4638e61931ae82bd856cc022454def33989cd378cdee2e38de181dcbce7865f9f0cb82bd41dcf3e41d5f472fb89157d0cb2e8075f030268c0a1135ecf3958ee17aec6b61da5eb702589157a8cce220d8ec979bce4680356f73818e39439c07a0208a5d433c33e430c0ba2a850bf2cc8b5542ec33201350b72afa159427c33a81d400f104800d1d3cdf61d350970f79f45423c41a79b442b2f88429422cb2e7e750871059ecd420c4167c0507f1009f4141ec4167a846a710286a5416c4ae5bd50371059eb93b0c4127ad4bd70ff8bd5116c4021164cbb1048cb91abc40a1ab46ab10286a91acc40a1ac4463100846111ac40211a445f100845d13ac40613a44e710184e513bc40613b48ff23888fd109c3fe10944330ff8431291ca262914a432898a41292ca262924b472d08ec10eccb460ec4ec72d08ec53afcb423af4ecf2d08ecd273cb3e27349c72cf89c5272cb3e272442f0ff842d108c3fe108501f40d901d415d08a4154f8f4228f8d004d0b60044f8342d8f813d3d0b63d3503f430903d3e9d0c23e94a7742e8a75412d0ce4164af34398af1405d0e64054fdb4398fd9409d02641249af42189ad3dfd0863df4f574218f55404d09e4044f874278f852e0d0be2e0502342f90213dbd0be3db4b834238b8141dd0962e04af341f8af1416d0822bc4a7741d8a75415d07a29d49af41689ad3cdd05626b40133cd8011119c402119618f1f085122ea850e00e86dd862c3220f04ecb2d08ec984bcad684b412b1068129241c06e2415f4f1019f4d7cdc4167cd5ed31049ed1781c416781561f105961d79dcc3679d5e6b1059e6978bc41678b444f103844d112c40e112490f23a890d246c8ea2464d8b28c8d890afca360af44431038441111c40e111443f103843d120c41212044871048485143c416143447f104847d11ec41211e4477104847529aca2a29a4a5f28a8a5d299ca2a29949b723c89b5244c8ea244491723a891524fc8ee24f451f105851d144c416144451b1058519145c41614546df10686dd1b8c41a1b846db10686d91b4c41a1b446d710686d5787c41a78761870ca87dd83bc87283b60df217a0dd7d7c4167d75f4b1049f49784c4167845ea71539ea5860c31e0d9617f2b08b5d85ecac62d7492f24b8aa185dc1e685cc39221e83c585bc076045616b2e78c5d7ecce127ec5f7b3959f79859ca9e0da616324a8aa1857c70a1c39c19856c36a0dc82e683250d325a8aa1426cd9a43450434269041855c1120c89e51434ca262cb90d1854d072436614f2fc8c61852c32a0db50d33a282da434614707381da01361430bda0d981ec40e81e613f40c88c184ed0e2230613719988c184cce5e3968bbd414d0ba4144fff42d8ffd7f0ce4e2d0882237d8ec1406dfc2406612f3818e3d828ce4e208a0a184ac29e0ef80fe042838a26761273c3a121298cabe2985f7b2229f79848cb36816611f4288d69256c92225650ab2ae90a9846c40e1c9611738f8c262a8611337f8e35842c72684287293cfc0124218f3d298cdd2298610f2f98bbd842c092111610707b9e3d41cd08a41c605b2b28b5d692c0c60845a276aa9a261259a49417d0e64176017398a015701c322816474f20d874d42aca2a70150a742a90a5840ca862a78e3581acdfe3b95c6721f9f95701cdba81a5a636989c661249c05298ca2a2ce8a6183fc3220ef83720da81ce83f5e3371b84d678c60ff0b8a0c91d3c4561d360fb43c8fdf42a8fdd83dca2a29860f30be82ea01360ef0cea0eb0e483cd839ca9a2a58771)) (q (ReplayFast.packedGroup 6 0x8d19e51954c68223747cb1f28b1d953e40e15e654b3988ead951ca2e23b9d6f3859d6d950cad628b88ee3819d6f0ca8aa1752dd4a75b86ea710629390b8cbe3218ee1684da128eaa29270884ca68862938ea9c09295cb32297491b29589197facefe7fa4e932b18f1637fa23a3bba2923b94e87198a5412b7ce862b78e91950ccae35950270558c9a409653f3bd88dd065c01600a819594ec08e2fe891d207d31e207930d94dc71a0da65331438512006a51194bc41a10587e9416cca62ef4403100905994ac6b622762af0a0a2ad949c0b604565230a1818d947d0e23b2651b105851a2eb804d945cbf211151930229191944cb8a111650f052850d942cbf2941c08a11165037cea45993fcc2a11e64fb3d38fd193dcbf293cc07e11164ef03ba4eb3d58fb1939cb9a33164e330a9f6918ac62a30d8d09937c98204764db21588c9935cc2a12064d32db86ad933cc2a932c0b612064c731d84e9930c7121fa64bf337978992ecc3611e64b70b88c9192cc0c211d64af01e811d92ac0b611f64a702d8475928cc2a11f558708980a2039557355c958620c968155cc83e20d9571927c682232649b1ae8771925ce2637664937cca475923c816203880257462ff8bf81755a8c82e5a8648b0eb81bd921c0a691a648330d847d91fc7421174467029846591ecc7a13a647702a85ce91a647302d804d91bc356039646b3068461919d2324a083d249664630559e2d917cc367b4645b0188421713cad638f5aa71c09c45687da1e13084be6a95a1f71384d668764572b38ad604864530d6a2e9913c156181851505ec06623f9e9a05e644b0159e19911cc8e1559f35910c9727ac502718585153d6d0263d6643f04d859213a50071e2900590ecf2e2d9828e237643733c8ec590cd1f647c804d8e2c67e232627b35f86d974ecbae8e0a27a3425c1701d826a8e246ef74e87021bb9c1574edc261bd9d3990bcc8232f63ef02c835a8fb642b2ae8b3a36e8a59909c9762fb808224664232f98bf638b641f0ac8152013628b393a289906c33a21683c9905cabe04282f20d964136be9c021529d09903c512147814a1625d7f0208bee25d891573add8273a8d4e75f640b3238bfe1578cc57bcc55a7bc640790187861e293d5901d4221e5966d900c45620d9c798ffc5e614548d719d88d58fee3aa7089be61299a218eae3aa12384be69063ab69e849271f5a2f2fe8c023a95a1368b84ba12884d26845a2f8ea84c61259a2d8eae3aa68563f7326a2b18fcdc3a6c5853e74163ef01e81216c0dc1272e85326c063eb1cba3e70ad86e15adca3e5ad63c38f9a3c26bb85366b563c314ea3c18f9db1a70f853273463e309b828a27c63d7006803a0c04e13005802e0c04cfb384847a1208cfa8f563df12584a27005b0b7679cc214e9b098f6c39e2c763d700c803682d63d301f91932ff8445463d19246351971828479464d1921a791958f3cc0611063cb54881724c463c705c92fd8f0c54a6fd63bf022843d8eec7b26c263b7008818d372c60a8eb421b2ce8dca0868a598ecc5e68ebcc9a14463ab12b9bd582be0ae2a0a0a58e9c03a0c263a32ff84418e7c0860c24cbb30d8cb98e6cb322ac8b5d8e5cc223874e770e487e21f68e760f16393025804d07dc20207d804d8e3c08e8e2c1420646387024809a29763832e88bae344637f2e28d118ded7e232b96c92b9c41a10587da46e49c72b989c58dbcab22cca36a35f9e1e8db63772ac8b328d9ca5a8d9a0398dcccb63ab636f3778c02297636b80e8a5a0ada36702582fd8d8cafe2c087e58d7c4f215e635b00581918d5c9b20136353021808e29761478d0a146267e3420f283c60cd899d8d3e0b63bb634b07481de01360bb05082113bacee682e8ee98d1ca862a68995078c93a07889f18d0c38a0cb83c17e7c38a7e7633f21383c58cec32e81b6337828901a7f0633301d81918cbc2d24e261a30cda1a18cac3d258e63272868b61814cf1e814632321881e60f2605382a8b5e2a08a8681460ab2c08afe21aa0aa21a8ee58c7c8620f2631b2b08a1e2d9631708283c58c4cbaa331630f26d8b1d8c2c69e2079d3d875c1ba87583b18c1ccde87b63030878a1a08362ff3ea8f658beca862d762ef8bba2fe8be9cb18bfc52614f9aed8bec5326be62ef700a2ee6fd62f7149854273462f314d9d098bbc52a6b562eb0ab83418b9c0928b8cc0611355a7569883e20a95d1569d5a620b972556ae2de208883a56a62df20c881a20d95f925ec096247496325e89622a862db3098c222a862cb508a2ca57262d78549f998b4c3de4d162cf00685158b2c3de4bc62ab04e859a1395e4b2129e49403d00e43e50070c5869e2088df682890061d24b478aa89890c3ce4620b9f427f18b450c1c30e00783058b1cac681f62c34328e898afcce23b262bb055804d3cdd0923cd50830559081426ce464265ef73239ef5875e1d62734b572be8b558adce4e20a8b458acc14a14562af02da16d8aac08224762a723c8b1d) (ReplayFast.packedGroup 6 0x5e1ccde5e167331e5874d90dc83e90d66b3022a6b18a9ca2e8a962a38a8872197ec41a97e672f392934f32b8e8d081c1ba4d341fb07e82059cace162178eed9c4e71243a60872a48326821635f19ea35d9c9c3620dc8a9a266a723025898d9c7c31e0b883659c6c2ce291671700880460bf4a6b80e8a6a2ad9eb19c4e0c61ee491b0258919881ca82881670f024843d0e5c2e20e5670b05682911dfc41a104877d601c8166016707127a485898cb322ac82f6898a1599c0c32a83366ff05a83a59bec0c212066f72fe8bf629666f3281892206e8ce63d0482720997619bbcb9a330506f2c9906d37bc92237b669b2c9a6998b0e2c243a66eb02b804d9b9c10a0d846c3015842d0e5c3961b066e3194866e4b766df0bb8361944c08a052855a94485155e2d78a06b92dd9b6ca9a0dc66d713f87e99b4cbe210c66cf32b8add9b2c66e19492219b1cf3281666c30f893819afcb2680766bb2878cd19adcaca2d64f4335a8f422735f532979f5280e492f386892d9acc55a7db66af3738dae2ef66ab32889b5202c80a76766a72e18d117a7cab27a75fd32b0892a284898d7c9c8ee7c94b47284892a2b08b467f466a338588863bc41e328681e19a7ca1a334669b0b4906d9a5cf328e666933918e4a6124c5b2f98c597e2c4020299f8994ac72e2fda5a51f9c7ea94a87e59a3cf3e3f1668b2e58bba37766870a889de0a46683022a619890cb86890667f7069d361bd9b9d437d0de807667b7e1848198ecb8698e66772e88bb6387a5dd958cba223b8bae23ca56199cc0ae0835a2f68b890d99bcb8a2e68c5d99ac09211266672608c651efc40610287bd587c60e58763eb8fa8725998c142083665f2e28b8e39e665b0ad86dd995cb962ec8cc5994cd763778b86387664f11d847a0329f85856cab27a7a15a295661325c90e624563132e3a31186ac40e1058575683da0e86a660b3c4a6117d1cf1e982496f25b9f45992c2b61f866470ad8771275c9d62c766432ff844998fcc8e32f663b2e68cbd936c67693666372a08a861dc663328689b598bcb8a2ea8ddd207c81e20b883a4be662b02b8115761cb8a2ea8dd9709cc06159a5056e8dd8670984c669f5a0f0d383566835b9b0d39bb56e0c7521b84c0311b87791d6cc02023891d1bbc6ee6e89b821ba9b991d5c75a1d58aa1989c56e33266232e38baa32f61ab86a9ba16eadbaa0d29a85987cc8e144621b075a219986cc06112661724e89fd984ce563ab4207081804d78ec85278e660f3789ba5982c8522346607214a1d925ecbfa25e660324a899997fc0b604765fb103872197dc8568e265f3219a0ad97bc4de1ee648f439836540bc6521fe8ce62308d6a429902d601c80a1ff9805799e48e79995f997ac016006820d7f4cac22849fd1979c86e7ae598766199d234d99d9978dd9e73487b275165df23b8a2e2a865db061818a01361832af82e686065d317785da1de46c31b0a5d1975ca7a2a48365974c31e0af65cf29e8a920da61672a0a165972c41a1048775744dcfe7448a3e6e35d1775d88b674565c797188ae22d9cf9971dd5a22c9ce5799c7fe799499b266898e2fb891d970c0ae01d811d03ed0ea83187b503dc0f600080f996fc72e1c88d7e1b85e2721e9e258bec3c60f28b028be61bb285a1b996ecac22848b5996dc3ca0f18a862c08b5996cc33a22083c990fca1a2d68a7e2a189f22c583bd18bcba610484162ec8d0a18b5e671fd88025795ceb7999ce987fcefa87f62f30a386957a8c52a90f4cfb3858cf93efcbea3ef5aa737d9ea10cbc32e0ef470b1c29aa556ac5268bc55a75698eba56a5e6f3be9e6d26bc8e626b50970f99095246cc022465feb3919fe9465cc36465645302ca4518ffcc9a8ff5ef30529ef18b1c07e10f623b3cba2c587dcac688e60170cea1f510ac87280543ff0ff842941ec60a41e4d1b3608d1996bc32281b4a572ac8a5596acaca82962e71c7a2e58d5c32a89549c733789c63b149fb27e89f624ea355279cb1e05689e5257c0ba257893d969c72e1c88d7e37665a30e483bd967c3220dc9ffa832659b28b88ee2b58dfe2a865973caa399964cf2636f8ea5963dd6a775870670f519f46791fd41bcd9a41b658b8548a4541bd06e291658743aa5834329f9945cd17247e657b2ac8b32296656723c8bae23b8ba2286a56627c5d3b23a88ee2e88b922b08a1e317898945ccf2e2b18b662d78afe45c8cd6884a57a286920633791ed45ccf2e2b18b5e2bf8b6645c9d3a286a579467ccae4675d3b2eb8ba274e8d0945ccf2e2e88b9245ca57a95fe31a318657b45b83d644851733cb91727729dde714cd467745a276899c5213584c670a517345c8bae2e48cbd95dcdfe3c69c4d95cc8ea2ed8b922af8a5e29682f63775d3b2e88dfe3c69d3995bcad6844656b0d68aa177bddea7478d2a77b656707b8d0e27b656334389fd957cb1a3ab51733ca8b368169faa45c5d3b74e8ee145cd1520f49171714daaa72b8492714655b68884a67086557))) (q (q (ReplayFast.packedGroup 6 0x2c6a1e542bc1e696c4cf333c90ad657d97e65e873a657691334a8d4e6755fb72b29fb5826c87a7e549e720aa5ed0f1e09a21f8e6e2a789e60f1690f0e48b1d9c6cb2a9c661e337fa1e1a42c02a06469073ca8b61a40cac63cb8b65a3fcdfe3c5a1e185ecf2e85e60f383ca039a3ecad683f68f70d8a1662609c4d838e0e20e9631f0c8a31da3cc82a43aa0c697b67ef0c89ffa9fba0c9a3bc5466a54e2f2e18c1e37a8e2d858cace85868eb20a8cf23938ecda39c9de34567cb0c8a7c999acc0699a68e34ad8efa5aa9faa4ac68df2a8896a0dc5fbb37f9fb9a36c41a10487699decbca9de400b3068c7a16f800941fdeca3f29e022dd907da35e4ae0da8125a34cac62d968cf7779cde16f9ca1a32c88e0828ef22c48b1a27f8a9a0f368c73818ad684b8e362faa759a30e7367878d862c7464b192a7a5a2fc64e33985d5a2ec31e0b8a011a17c6b62119ebaa1787d9784de123239f1e14666cf3ca88d1962caa62c9a58a9b358676199869a2dc03200f8211a2cc0b692b68af0c883bd5d7c6565d768ab366a831a29c66a4c857eb5fa8ce65c868a37a695c9a27c7824c1689b05682117a6d63a3669635060de9a06059e708d822a67968972538179a24cc4e4cd688f0c990c1a22d6aa313989d6fcc53a6fc66ef2e1a6ed7d6dd867d66887623988a36697c524fc96602e893d1b0cbde1b05abf104841618c59f767d824a6af60870ca83222245ff30c7a085275c3b6275487321c9ff17d5cc623178e067d55dc37709e237889dba3479dbd770ddc27728d4a77462f709b83bd56ae8868bd95aa72c68877009c3e14b9bf5967dd76712848e72861a70c883729678276869688300786e1a1fc4be1299bdda1ec7c29875d7375c9b9d857e15e1bc8706704615f70686fa74d5d738579d711b7c2b678788461b76877214a0ad95bdc4e2faa56da1ccad637f83223c5a05a2bd8afe2c08aa28849ec60ef686f0c8a5a1a1ace061dc68670ca8771a18cb2e4d3685f1c9a85b7a988c9a15dffe861807a0c261d7248a1d5a14c862232684f0ce885686288ca0f2a41e17b8a821de684b2b5832a381a23a3cba05a4119c4e2bd8962a11cbea844e2da3184d033c68eee8448ee638f8d022faa04da10cafe81640fb1a780fa7f065ef0e0a5eda0fce4a97b43773928375874ce4687449e72798ef19f2caca9f2a7817fbce067fb683b033847da0dcb9e37a50df39290dda0cce4a1a790dd308ceaa38c8e36308a131a0bc3260419e51a0ad0e27f068277769c4a14d9cdda08cbe638c681f3918efa3af681b145884a1465f0f7c3907da05cdfe3bb68131818c2a7b4505b28b8a322c18b0a416680f7998ef1411caca2d94d9f1488cc5240ca3e240904636764932588c6524bc32a2b4892d753cc2a711ce4212080ca2a85b97924842d1c3c02a006811d1bfc70e6df9c461bf9c111c3c70e6e586fa6ef470f1c386f6753680b00a801a04568072f7870e01a842d9f4c05a9f480eda00c13a7d381c63df8fd59ffc02a006847e13d8445002c46200284e99fee38e705898d9fdcefe9ce6317218a315272c86a82b49c77fd905e33789ca0eb89c59fcc3220dca59e9fbc27a0e283bd9facb9e1b76787286a7859f9c32607683bd9f8c3629848cd19f7c2aa0b767db7129bc21bd9d519f5c71a787678b00b803a08442b30ac839d74ec84a9e2491f04486822478a1e0a8491f0449e520c9831e2479d3a976491f9ae8b962e980222478112317a5559f4e4ea0ff67cf02d84853d6cbca25380f63d688fd9f2e41e0f067c72b5a41f0dc836a02b807a90767c301fa7bf2fc84499eec156143648f28d8a2a0c24bb72ed80261b7830a85987710bccabe0bca48d9edcd7e1b5612b0c8a12999ac71e99a6643028805208980ed587e642162961e15d6643024a64211285822e28156183851d9d2c01a0846413904a74983dcabe83d647f126a47d327cc9e14667b37539c461ba9d71272d05e7fd89c99ebc85a23467ab3c7a3999e9c456175493b27b89f624e820d9e8cad638d679f02a85a6118679b02d81219e5dbfe70884a26f664139e5a41214f9b199e5c54a1509af99d2dc3e9d2a411897df8689767933958b363c38ea99e3cc9e144678b19d88c986fc2b20bf619b28a8a3237a4a730c8a19a9e049cb27389ca29ca1bd9e1c1ea90f8afa2c089f22a683bd9e0c3220f2677f39b8ee19dec94e23f67771f09e2d9dcc75232e60ff83fa76f0e2a59d9dacac63c58b5d7f2ca6e7f24ca33288515386c76a1dc8e1a9da62a38a887299dae4aa0dc67673c788d10cfc33e1dc67630ca8e069725e673158c5281358076019e651b3ce0e1b365c309aa5c17c8c38a0cb41a31d486021f081a27c8851d883ca0a88362673bea265892cb42892675f1c5a75b35f8de9873ca7e873586736698659d5c79a73967531e7878a6046197363a1959d3c58299085759d2c5466b56747024844d9d0cc5238f673f2fd8de99cece463a3673728d8a321b650773129075271ceca29c89c5) (ReplayFast.packedGroup 6 0x3889d899d2c78e462669b95c9205966c80295765730c8a599891c3f644143170c5a2467f0655f3938cde3b151d3474833a6f1635b0fb916d8a9c8ea009804a295a57a37182fd6f1ce066f1578f2b1978d869ce62869620f2aaa699299cdc629961a70e4a2a52afcb3295c4a672af8a656f1cac6977588720a9bc55e4ce065e3c33a97757833a68cbd5dccb0a2a8576f2c0a55d5d9d88633997615d1e35287a57272ce8a59504c1724d24f3717b9ed11b0c7061b04d97301a75d33bc54e93c4c7331d9ea1312c0921114a773c988dd249c9222498f351efc8621ef8a76869976a5e58ac28294a7721a88621ef97823be97665de8f2ea348a1234597723379ddd1efc86221a97821ef88623bea9811efc85a218972e5d19fc25db8a7621887f23128c724b587be5394c7329d8862a5f83465c992dd312c8623128c725039faa5044c7396a977d312d7467f0894229d886231292224b683222b28f2e85ea8d22c08a22880a8d608083bd312c7f25d1976ea5e87bf28390ea4328b269cb90f2429906243b90528318e4e2d08aa628983820dd9f421ef904a3a387ba35c8d962398c7204f84ea3f48fd642489ae2498cee312a20e256576f5db88625dd576f218886a7f6979a5d1a39a3bd9fda21688621fc97365db940e0c8a2560bd94eea5997215dbc86229d92da0fa94ed5d1c84e21897455d2da5e5d0c24267f573b050a35a82e57330c280169d2572753c83ea50451b30bd9fd529de786a61884e216886221a87f229d97265ce97323938efa3378ec643a90caa62973529de786a6191b2213886221a87f229d8efa5e04a7729d974a88290ea432977a3cba31aa6297415d2d79a5db8f2e8c64a770c58aae5d297822898b4237da20a43b8a7624897715d2d79288290ea432a98e5d2a98a5e3698f7f697795e4d79a7f69791a62cf2e85e8b22954a72e5b06987218a9835df8862a5fdfaa5de61a77ea977d46cc86246c9405842e11a84251b346ca96a0c8885a21a8aca99da1a546ce96a21891b1a5ac3222b5a43a0dc61a70c8a2562b2a1a60c88aca0dc810a895a5aa2138862a5aa0fe09a961e33296c210fa411a5ec8625396977686849e6f76973a5c9b9e0d59a05a5cc34e0d29a71a5bcaca0dc696b9fca1a684a69670e08e4e03e69632088df68029fc181be0a62a1a06da56ccde84769475c19faa5c0686b1239ced9c9c8829f249db2768d15802d00e0c5869e8024a670bd8a659a9e8561b2a869897c88e88fc1e69e05ee788f890e2fb8e317a1cf2e23656f35bc9ee6897a6a65bb9e860fc94d57a1e6a65bb9e86563a1564ae66a796b958e95fa56f4ae83d6535625f5bc9ee689794d695ba6a65b8a7260f5a5aa2b292c25c1970a56396fa0c88a0a89990c67d09702363a9023cb83722608e319c9ca124118f2e5c0657f9aea57d9a9e6a69ae92b99a9d2ba95fcaca28781129c9656f3c7a0528c6a57d897d6f27b994d689796ee0fc92b9897de7e2cd8b02044a31a5bb94d60f6a25e3c5a156565625f3cca18656383220f083be079889586dcf2e95b5ee74fa9ee65bb83ee5356047021a0460c05ee75bc94d64fa9702a408a1ea5152c35c092c23be9faa5c15717244a1b60d8559b2869045536cc829a9a1f94b0e95a4b09faa5bb8f0653653f77b9a25d4b0e95a5bb8f06a5897165bb8f067ea92c25bb8ef6566a31aa1c93f5566cf065666963a5683f25bb695ba56970a3bda05295ba57f535958e0f592b995be5768168afe7ec8dfe95ba57da56d70a814a7d74fa94d60f4958d828c5e29ee501b37d8e4e828901a3b3677b21288d99cccb26a564d7f35fa7d5329cafe3296717115878671d642b215a4a97e4c85623650ab0c5a7313a8c86223647ef14287ed36ecb3a28aa42a36e90aa38c9f9223a8bee025a7163808dfa86f8bbe84c8ea18f9e3e61b8872e00784458e4c1427855a83044a0cea0b83620c7a391694c05a9de59fb6a09a5217099f9a57dc7e12e9c5da56caa62916817a1f9a398a5cdfea05a2963b969572bfa769a54dc626d885ba72c694f92ea64e2c2a211a52c61e92e491302589115c5dfaa5c569470fa92b9a50e3a28f38ea54fdd3f65bba9420fb94d9a50cf065bb53f75bb8f064fd4ea37b08ea1566c3da5665e0316e80aa78081be3df8fc5a4fc3b6054893b24e8215a4ec28a066693717ca481a4ccabe296692f01d828287a692b1cc86e1a49c0529de53330949331a48d38205c9235a47cbaa37a691b28f94699dbd34205c954d75ecbaa333520355598d248192022b19faa9e198d662f8f0675e90ae5e08d161948ce6a469ffe8699d0d75ed8d29e192064809832a4783ee51da8fa5f98782a489d7a63492064808ac60f6963207983ee51d83229db83bd75ed8be22997822258d163399d79a48e91e9e198be85d97821948ce6230902a3f683ee51da86e06985d611596b1a47c8061fd978285d985d796e216796691b0fb9475a45de8e29961e70fc93492d5cac22848b5688b4aef2bb8ecd65ee016)) (q (ReplayFast.packedGroup 6 0x4fbca7a2a4836e28a93ee5b598f60d2992d5b5ca7a2a4836e28a93ee2c38a2e2a387961e996d65c396ee8a6a85e8018e3623197125b9959220b98fd63bca7a2a4836e28a997e64998f27a253d315a9981093c90663e89062a48a7a093836e64c8a2aa468352664424f1c4824e66d509312987cd093cbda019997604d8c766628d720938f66092817d093c8e22fc99761019091003c9062fc997628a863e14a800e093903a11196fe0248a3e63a503b05a8581093c16a65d852a18f858228a84465918092132a75e64b400f664890640e800e1c49931003c906103a71a65d852a4f498fa093806604d86e666e998a91e87ce35c8fd265a8ffe3d38c2a003a02e25080ed4f4c40e9c6852a2f6806604d8bf2132849a64198ee91e8c2a3f49e96318894223f503b28f82c229e8a920db8a2a66498fa96684ca4f4490765d840e93d85229dd856a9c6a8026608136241903a3f2a47a66e68039dda4f6019997604da80191ec59e91e6803103a71a15a85222f688e22fc840664c998266e87121678c7a66284ea35c8fd2424de9642488fe3038942318677793d8d8e05a99762c38b0a2a38a922bd85823aca86a66d999264c871266287eaa00877665a873a60b97fa3a087b267099a6231980a54483f29dd92fda1aca3e28a83a255268032fc840e2a38a9230aa4aa933905a1878771822cbf282267f728a9ea99ecca9229e83719e5cc169e7677b0a3828615f670716aa7059c6cc1e9c667772bd8a7a0a38b599d7ca3e5bf674b366970d9c6ca3228b8be689f66eb09f86919aacaf629e8b5d9a6c0a208e80ed3fbc5a63fb65df01d8a2e28d81429ba58ff64d835263f659b64c835263e58f3649835263c657329e8b1d6fec9c291d9af33f18f7e0715adb7429afa14e9cb16b3dace14f854614a9bf96b3dace6b685266bc5acf14b85426b3656714f854665565637aca66a29665231e9966d343cb862e28d0d946c036010820d75ccf023c198e54ccc94a4cc49e32a289e22c7470b75c870a6df87066ef64635578d9a556615f857a7b1917c32a1dd644f0f695c590fc02e00e820d90eca961dd642b2fa8de57afcb3690b47cf31e85be9219ebe13a47cb1f387c95e2c2b60c042075e281aa0815587170a8011dbc8c61db4f5b0168f59484c05256146271899211406c822406578f14b978d7bdc55e7bd46c312f86c17eecf167ee641709ca38d8a7caaa9c6624701fa799874c6129dd616b958831580fe5660c55eef07aa43d78cc566942519315c9191779c1629aa4ca30588ca1738c6067b48b9a9135c6f2b1a439717cb268a75bdb30aa42a9335bd70c8a4168515b9301da1e91b3ce721b35b6b01d814a9485b2b02da935696c8961ef88a15e4c622917578f166813a93152133b6a8e5481d47e0fa955d240cbda24051ff47f920678c84ce1329a41481d1fe68d9c5e1349c7d47fd1fe481849e1289a79481d1fe69684ae73b51ff12684aa1299a6547bd1fe47ba79612684aa70251ff47fa95e12c84c271b51ff6f69bd61339be547bc48a125a869477c4168d091d2946850e00d81fe26751db2c78a920f051d72e2a91d474c4160068042055899d473c44210f8b8a0068519462d42a4e094368cd94751bddce270386f66e4517f04383653fbc48a09086723fb8faa3ce9e1a2daa79d45dc61691851730e89eed459cb8e85a51633c188128745157341a8c9446cad688051172a09ecd297ca5a1c78a5d441e41259143170c5917e45c978e47951032c991d10c5d11a46291020c591060fc9161441d10289183f26da51030c5911689191020fb9105446d18a47e9122446a0520c5916645d91de0faa5ae45551670c591ee33791da2b1a0a62e48bae32f802601081922e8a05234280368cfa5ae0849d3a045919e6ca824a6ac511b459911a0c591d689183ea450518b47e918a473920681491e5473cac65e49faa0c591ee2eb8ba23ae8d0a47991fe47691ce2138f2e3378efa85d9de620d91ad462d1fa80f8eba2b19faa5e491fe473921295c880e43e903284d918980fd20647e8316476a17680f5a1713384c268565734819fea47364333378df63af638331389598d6c67e9de603f37fa38280f633f0e4a33d891c04200da86e82682110c5c31647e5d8b3c0a5996dae24644d5b67079a8ad6d5ca568b9a579453db666da873a6d548d721988d544fc866233431744f91e60c58ac63cba05a4118b02453917245f514f0108036862832288088620ef827a084431745391ee762913e479a2a60c591eb45b83ea44843173cb8ac62cf8026012804200da17a829a31a2c091fe45fa43247aa0068148a262aa892247392063be8315762d13e45c91420f4916544fd13e45f978f0f6916d44fe35a44f9d89474cd9a7f7513f20087f64748dfe95c978e44f5d8b8d6914e47b8bae2e8a5723429d8984dc78e84d5d8b95c9faa484a54276291cd484cf023c19211762dfaa47fa69a337916e7f090ea43290fa40c8ad60c8a5de2cba7f69d288c23539d96) (ReplayFast.packedGroup 6 0x1a9c45e9aa82aa1a98be61cb8a3228aa495117c12e117474316a8eb51acc2aa65346a73a6872d165c2aa0039976148a5663239f620aa812e14f995a34d9951141c54666d44e765099de28f99cd0aac12e0aa845f66d83cf34a99b90aac00e9029975027c00e65d809e126849e0f3845e15782a9117c09e122849a65243cf027849a04b99a234a999d0aae3d263d409f65a812e00399761b983ce017845e027a81230a82aa95984e612c999e2f58d2a3ec991a3da8595139cc2a0aa995a34a99550aac41628c8a2e0aa409f11784e60279951139c4b212e9999117c3ce00399761058a2a11784e61a9a4aa14184f69ff9e8e30199b666f99aa151a75d1a9d8fa1329991141ca2e28d807e91c44e71058a3228b8c8e2ff8bbd117cc2a11784ca1349999117cc2a117990213398f5117cc2a2e1800e65d807e111855e11799d2133999d117cc2a04ba91110ce5ce89143cf0f38c2a64f84ce64b43cf1b9800e65d843204b83ce63a84ca64b43cf1058b0e2c28a2e28d8a8e2a4807e92a80b60138606180850613da7fe3bc83ce64d8bfe65085465b8958e20b970910cca2a101991e14f84ba12d993e63aa812909991264e813208b8be20db84310aacc8e843412f04b9991093c4a29e5412f003997632684162a38a9211786a614890262db824e184a3ae14587c200a812e64c991666c998a920805e133840a0aa996a1dd85a602aa7961ce91a69a3424f00399761058c9a1178b6e1a98546148824e66d99b213986b1093c00e65d8416326845e2db86a61488a8e29e824e38e87422414b6f28c8a2e3078bf22ef47431d099a5241ca8e2a484521de849a59f424f1ca996a09386b641e46a7117800e65d8c9a1058a3228b86a630d860a2ef843a3019196823a3ad1a9c45e0039976326841628c8a2e1a98bbe10e8bf213b96451a9cc1e13b845e591800e65d855e32e44ef12684ce65b445f0039976105863e05a84ee148872e1628b7a3038c36117872200399761b987c224186a665349073e89eca65a99a61aac5a291f445f18f800e65d8416326872e11784ee05a858a2de8c3647b8c0e14886e645d994e1a98fa27b299169e79969165c13208b817d13bc00e65d8c9a105863e1c8872e09386b641e845e004853e653445f28c8a2e8a3424f28c8a362a38a928eb86e218286121de401347b9645003d93205a9992004800e14a84da18f86e6093872e15d994e4b086a63e88fca670845e66d84e73208bf63a68cc1117c52a04d8c72931978e165845d093c16a6648012106800e136863e1c5824e160a71a29e8a8e38e8a2a66fa7f666c99aa13396b5093c0121c5852a1368a2a2a38a7a66fa7f666a8a3e0938e3a5c3445f669996a9dc9915101c062017991d0dbcfb23da817d027c4ce65240130049989003c01214a8136003998e1179929003c406027871614a81361368a2a65a99ba66f9992126836e1f399b263e800e90999a9101c52a04d8406647995a117c05e1aa440702786e6004840614a81366639962651a47a122a501101c52a01884063e886a63d98421101c52a04d8a3228d9eca3f2a47a668997212c85927a884e62dd87aea4a845d027d932004998a1b9809e101852a04d99ba664994e91e9f3a1a944071c599bd027c4da28a836e02799b20039eaa66a409f004836e017852a04d86e61aa841214a813628c8a2e668995a67586a630a8fa23f2809e31b8c762ef8be6676409f13b84ea1eb8596027436f34d99b9027ca3228d998e6e099c9004d9320db806214a813610186e60aa8b7e004a47a3f48fd63ea8ffe108843212e848a2db8b721ab8f3e1cc809e659a4d666640132df836e004806214a81361b989063d9c48a65940132df80121ec99962df836e018852a04d86e66688f66241c9069164f671878c3612da4aa63d4b7f0db806214a81361b986a6241c9063ec4b7b28c8a2e8a0436f653999200487b21a6852a136863e05a8a3228b8a9229e840e2df8b7a3d9872a66999ba301861e30d8bbe92a8c820dba59a16093e13d9c59a66e97926454cbb66c8d4e66d4b7b664852a04d86e62de8592648805e45c834e0e88f663e0a7dd2ded9921a68a8e2a487762df996a2de873a14a84da18f816a64c85820e894d12dec73a10386e628c8a2e2ff99ba3208bbe3038cba3ee8ffa3f39ea22de86ae0aa99313adcc1a1174cbb126873a1174b7f04d852a91e8fd63da8cb91aac6aa91e46b335699c1004c01264b852a04d805e2df82aa017852a04d86e61ac8b7a13b86ab2418fd5004c52a04d86e600486aa3d78cbb64c805e45c46ab3f28eb613b84e68aa8b7a16486aa1ac87320aa991232e9921004c01266e4b7f40089073da91711a9c06212c8421004d93204d852a91e8fd23ff84061b9805e0aa86a61ac87321ce8b7e004809e34d99b29359969093c9060938a7a2a48bf21488446024836e28a93d228f999296683a24e153d32fc84460249931093c00e2418d8e2fc840e09393d2111964602498ee4fb96d728f9931)))) (q (q (q (ReplayFast.packedGroup 6 0x667e216267599b024a6e5665cb3695ca0a5663c796900571f5c794de0b393fd63adace63a597f0e08e4e137882a9c4a2b565cc07e93da2e238c58eb63a99721529bf165cdad214d9ae565bc01e06759671ba9d55658ce061de595b7e1a2da47b5957006a3a5652cad681f57132dea1be8c3564f30aa4aa5935117445a091593c32a8619e5231954cf13685d152ec2f60d854b702b8216084838e862a8093b3df8692a4b4734390b23458d0e2d14b57652a05252d86761a0863e52e99560c8a5ae96a8aca895964e88094ce2bd8b0286299220ef9c1623180ae411a4ae280a8e62d5898225997122a896b237c8ce25aa8e321c7858632a995a43c8ecea078e4e5a4595b4298d663be96ad533caca8808322895a05a2d688c69e08036533a8b5655d3ce4aa83ea53054bb216a0d285e96a900de7ca2b28036009831688094ba2d654b752d994b1a092aa65295795a5e39a0c254b75a588c619d86828e694b6411a05a0c88aca2c0a2560ef83720ac94cf01e80ae52eca1204754b759a969621a885a213868265594b64f183ea52e54b71a09696213885a21a966a65587be1fc94b64d993de4f08ce240654b70fa94b65338df63388e4e8028ecd655e8e24a892b64a7a96248759532e79f05652c3d6530433f11e847e385833d5a5c8d25a0cf2e5aa5677024a65a2e38449598c81a80647077569c3259887061c09da67a49bad598dd5a70c86ea74f556f4a694b20f5956d594d56e4ef83d252c564f59d964e5948822598567759d882a206968159dd67620d9695651e18a2c0a05955cd572651939555cd572650d94648755730f799412dbd5722db964d651d9460f783d2492594749c83ea52259430f593655e0c58a15d88de2fd8c8e5e0593f1ad846e1da593b64e84be1329c0964edcee12d9c2164dcb5a2d88ac63cc57338318375360c6d69ed8d829e842b39e29731054cb0e0ac8146054829164bcaca880592b3c788dd3c2ce563c28ead649c3220d959231efa18963adace7039cb614c9afd410d3f61dd4cb32f498ea4108cb1647c3065e287250e6c51632885120e68b1d646e5f2a1d8511644db3e12a9b39641dbe672a854a6b7590359f87a61e3942d63fc79a19188c163dc84e23458f395e9eb67a758ef18580ae277827a5c458eb2f4806623f5713055821159fd3d65a7879259f4fb70398fb6921570f2f384c678656e731e85be13a56b72e1a4e555acaa22bd827e2d6555b0149f89362c26e82e46c71b18d8951ec3d253753ef2a883bb02f83b93b7cbf23174c772b3898d242cdd680e440719f82a1053cafe9da814e3b784069ea8305241e57a2428a21101c406053a0524fb8ede2418e663958afe31d955aa2883d251e555b2bf8c76378947a0b29bbd101d3ee3b789061018e5628e8d9a0b68306a558de26ef4e6b3998e6a80aa34d1bfcdea1bf552f15f80114fbc14e8148ede2418afe50783d24fb550f85e942145dd1764e754d31c2a65a8574e836a79aa23a09a954fbe76a57253e32aca3654f4c01687751a70f483d648951770fa92793fac3ea4a24edf2bf8ede05345b316c9a39053e9560534f678e683053b5c2da0b2944d2dec01a8644b1b91983ea0f593a9053c14e61e49072c689062bf8f1e816a76a4e24b1b05395322c6814e241a8424de4b1b05389064de94fa39b951e2c68ed63d98e6e3998b7a1b54f677e8950e8c2a18a5264907a5595023958f663788346556a4622414f679ea814e54c4cbb0b4952d1a9ca8632ea101101ce561a984062bfa05a1018e560538fea3c5988d3b7cf1e8164ed32fb8bea296440745d8ed23c7a72a1018ede3d98e562bfa76a9ea830637891a64e1c78a60d51a70b283d27a69ba545dc4063b7814e39583d258444073b78f66053a0523958e6e6118e662c6a0161b598129d484053b7ce562bfa76a51f4ed32bf8e563b48ede8169471400c3d257d4edf3b4a39a3b48afe0d183063d982ca3b7814e395a76a234900145cc3ea0f4928d400cde2a219bbd3facf1ea104f83007811d3d9cafe9da8e565fb414f2c6814e3d98f823b5a1893e0e842053c14e2bf8f829da95013e0cafe9da814e0fb94213d9e9560539502053a44d3cfcdfe2b1a1f632ecbea38f490728e83066ef82da8cb414f39ba95632e814e3998b1a80586d6549845e545414f39b8e662c6a0161b58afe24188a60539d360fb943a1a7942d32ee95632e8eb70f6962932ee95655345b316c9c9131dcab27d44c7338ea7c21c24bd72cb83828389f412dfcf168e64b7b39b8e662b5832a7e8a65a0da4b730f695f528bc5ba1709c99241c3228168ed60f046b340590291a9cafe9da955d16cc4c66f74597899a959117c782101c69e74d42ab0c1a25904bc60e9ee409f2a38a921dc400f0aa812e00399761058a3228b8a8a2a3845e32386a602787220688c42241409f1a9812e02799ca34d99c5027c12e02785b266e409f1b9809e0aa840616586b21088fa63fa863e9719f092dbd66220e9569241cbbe2fd872d) (ReplayFast.packedGroup 6 0x39ec3d25524db30caa5d135edfaa6304aeb2b2a22a427807a8d546472ba86465dd4aeb25590ae2ba4a5f33789c684746471918a5e51a46470fd83e24cf86465894a5f1948ce22978aeb5898a6b0f69549191cce247d91f255283ee51a8aca29a863e1919776079a7f284a464719196a529ad54a0fb946a297cefe3918a5e3b190fa84f8efe3918a5e3b190ea432a0c62b291f647c8a6a2ba954a61483f27f3933e609a0fe1e097d92bacaca47d91f22d68b22552a01e0fc83764cf86f283f97d929acaca47d91f29fc8957255933d297c7f22009f9661449570fc95491d7cb36a41471b1869ed1004e6ba2ac8b3200482eb2978a69004e6ba7f68c662ba89569eaa03e334a39a965801219f88c609f828e0a2868233282ea1c68412267a7d635d875e5aa4d777719c3a1529b151d7cc6631a875e1308cf31319a711d7c75e6cf83ae707475f1359a1e0eb99f11c6e6ba7f68012334828e1a0875e9ae9fda8e680122318cd209f828e0a2a5961a08cca9eaa03e255867e0baa3c2105899e4d38c661c68c6a33c84c2131849668d4cf364483ae6879c1d1c6d9068eaa5590baccca3348a1a2cca6ba28a801a1c6875e8f09de6143851679a8b1e2e28baa1f498f20ba8ddd1d7cc66591964a8fe471b0058cca2ac8a2a993903611fa3c27e196ca1d782eb0be8721004e6ba7f68b329658ab200490e68d482921c68cf216282ea15d4cf33198cca73898ea591964a64e9a6669e84b2688471b2cc8ab200490e68d4a6ba7f68c669659a12054dc0e054858a0bae6f698f41533329105004e6ba7f68c662baa59600480322e584121058bb20488cbe15e8cf1004e6ba85681527f68c662baa7aa9658cd20ba871a0a1a3ee04880b602e9e7a35da63a162a412004471b0baa6ba85681527f68c662ba89563348a1a9eaa5962ac8a2a1c68db223296529938d7a21880ca8ba4cf30048ed63fda411257dde61f2471b3198ab228aa2429949c46684966d0bae6ba85681522ba8b323348a1a9659fda28a895e0baa62e33c42eb9eaa03e2578e7a9aea15a0549fda3198cd2286a5962ac8a2a0ba871a2328856211904e414978209c818697690ba90e80d1414ccca0048ed6943a41139ee6ba85681527f68c662baa5963348ab228a8286048802a02d90ce3838dde1c6876a47b97827038856211850d257ccd2286a7aa2cc8b8a0548dd62e3a6ba8568aea9658a2a5c48e7a21188c9054cb329eaa03e3348a1a9658ab29ae8a2a7a78a5a63c80962e28b962579052638a85e9979cde0548b1e26d81469c25cdf216a145638cab2257a7aa9ae98f22e18b8e7f68c6628a8e1e7119653684934f7f696a9414c95e2aca6ba63c8b8e2e19fda31989569ea8a2a4148e1e71191fe59a50532578ab22cca6ba63ca6f62e38b8a2e18a5a7a780967f68c662ba89563348a1a9eaa59628a82fe86f971200ba00639e90528d7847e6849651414d6ca812a411257ccd2286a7aa2cca6ba63c8b862e28ab22e58b8e2969e9e0258aea80fa5967f6a3ee048895e79e802a00b8e1e26d909e8d98a2aa17a65e8f6504f1d887664fd4a5f7ac8a5d35ed3f67e18e1d33ccd7a5c44aeb9ae9fda255a2625f749572559fda9ea98d1255dfda3348a1a25598b52b6ce467f890ea4328e8d255cab28e68cd29eaa03e9ae9fda96586e672d8cf29fc9cee3918a023bd8cde627962a248883e5de895660a8df690ca0b243a8aea2b690ca4d397027f68ab28e68cd29eaa03e9aea5961b99cb69fc962a20e9cee3918ef603e9d3a61549577f6a39a3bd8cd22809cee9ae989e2488ab22cca7aa80fa5961b99cb633ca7f258aa22a55380d65aa8b2e31389c641390c62559f9a23d8d8ea4c4cf373b8e463348a028e68ef67f6a6ba74f9d56627946e2489da6615905258a90ae906977a069882a33c505373790ee41498e25aa5da77f69d3e7f3962a51b83d2553483f20f81ba33c5d577f68cd228698b574fccd22869fda9aea39a3bd8a0273b98b63918cde60a989e51b8df62488aae2b8e0b22b8a1ed73be5967f698cd737c82e95758e32ab80e28e0548759083d2521579f73798e2339979d737cce292f4a6b8e1a5629868a6972dcb969a298f1649c68221388c9278caca64940c70318a8a2c789e2a265c23105841a21287d9361c6da1b4a736361a90d703e2ee15d9645702c08a9ef5bf39d296cd4dec49671d4ed768495aa5914cbb3b58cba4de5be76b19bb614e9b896f6daa271284c67735ba76c99dda14e9cdd368cda23a95b836ce879e1e693d56ced42294897c500ec03a8e75aff2c087e96b9ca2a8d49f3d35dcd763875adf92ca4a60a45adb005802a0675ad373585b66d75acf30aa6f96a7dce66c1854675a59df0529f5e3278ead672c14a67259db0528519675c1560a659d3052a819673e61e9e38ead36acb3a3968daa3aa596f00880460c0a5f914adada65b99ce14a9b19673dcd265bc54614b9aed00ec03a65b59cb01d819d671c5a671659a36f687750d7c35e923a569)) (q (ReplayFast.packedGroup 6 0x27e8cd63b190ea3e2a0c60e987ba05a84da05950430f6961a588957a2a98c4e2819d8a256e1ca256503740b97d680f88a69e19036200940259a8ba70c8a78680f8ad6a3ea2022e984122ec93ce3428a720ef9abe2c0828e64d50379e18efe5fe91027fa880e43e966a40ca8fa84d9181311e7860c88ad638190367ffa8568558a360ad904126fc91243883ee51c83ee50d83da0fb93ae20083823bf8e462d08ac62ca8a269e18c3e381833a5dc91621948ce243a90f283190ca4128fde4298376422869a36394661dd8e3a1148c4617589be35a4c3f2008efe50a9fea43e903230f577342b9405438c1b60fb83da48093b93f6c8828004af338d9f1a38f491306d8a3a0f68fda2b590e23819fce9d8a186244810a03f87f221ba03e58b96325008e463bf95b245890ea432a8625638af257150e33f683da5dc98b6635962e80f88a629c9f9692c87f24f38f025f8977e60b96ae6a990e263f58b75dc83da85d962d5dccfda0f6902e5dc952d5f5c3da54bcefe576957a7fa880e54b577380f88a69e1a17629c9f9692c87f24f3940259ace463bf97d659a97a290c952f438a135500cefe2ca8d9a7f290994f3cad6a3ea1568808b962e9840e1058bb209da5c232f8c6263a952d40bc3da48096313f6c3da0fb8fda7f393ad3f6c3da0fb947251d93ae85d8b3f2cf8efe501916243e903250a8c3f84d93cd2cfc81220394012bcdf120ca86b60e58776013a4aa13f8c3e5dc87e9291e2d62914807381832aa3187711fec382a2a41b706d99121fe8eb62b2a5460ca8e16972888a9f247fb644a1261fe880606d8f060fc9355201c7fa3bd991206da05a4118b022018aca0c8a05d201cf060f696391fec1b660a83f206d934269281b65aa878e64488060c89c661fea13640a977a11598ce3f6a7865aa8b2a289985662d83823928b3ea2f8af206989be0ef902e2c09e7ea22565f19486665975a4b06d83da0fc991258aa25e223912644aa7c9201c1b63ad47fb1fe97fe201974d688c65219b92d967cca3a39f8d9a983591306d99070fb946d37bca0637b58e30fc92392e0cb823d158cb0b394215c7c2da5c747fb1fe87f65cd515722391568d08316667515722391560828a9e0f258c76d8a04272c58c30f6927962cc0761c3819161dc44a15f545f15ea682160507725893f506dd07606d514b2e798b13cfcf163cf50d7341831680a507741d83f243591470f69285435cdfe3c58ad638f8f3e816a31a2bf9fb231850773c58ad637f8322a1c90468168af62a88962873505f813a211290c88e40749cf2c383bd26acb020ef41b706d82c5269d3b60f5923d0b5c3ee0fc923d0b1c3ee0fc923506dd876a3f9faa3c5a7868c69fba223888a0fb81b63c1947106dcf162b18b66280a76a2bf83ee7ee87f250d83823c5a2123358b2a87d8d8e63082c60b58a2651c940650a946645291465178e4a9af90de1948b3e2a9892243190da43586a24178af241c90a627389a626a8a4235a81b623e9075630d472517a6be854a73162ccbaa344589b3138d6961dc3ee0f693ad36fcdbe87d563789a8202013533f4cf90ae58d585307680d1609c9de69257db7b284015e0ca1a0a74e0f38387715ddc28e41147ef79787ee2ef57335cc90e95c4c10a9b756ff7f1a2892c4cb122c59e495a9ca1aa345653005a909589ca122d9554b218820a8be546b37fa4228a4534f2be8b123aa51f71efa2f937ace3237e8de947ccdf62b8510734c9d0520fc83e1ca50e721688c9433c7be9e04aeb216a8da2ba4e870e08b2e3a1509fa3ca289414cf2e23746b31fd869e23086b21ed50379d8a542a3e501f8d0a2160f24f432ec804d3b5c1123184e879cb901ea0f4def06e8ded39edffe991a85535ec86e2444a6b2fc8c0638e495727f8315244c32a7fba6a5191c20a0c5432f0cb86463c598c1191c32e19198763cb98c120fc2c29bf8581191cd7a63198ca19198262039fea43e90320cb8ef684d96a50cbc91251a8ed60cba902630432f20f9626244946a0cb97761efa2fa0798a690cbca0235e98c620f962681498ca3be891251a858e33889568cfa2fa614885a8a2982643b90f240290a642a832e345a7864cf8e865bf834f2d588dd0cbc83e5898d7a631a0526328efa244946a765834e0d598c26f49ab685e807a2c0832e0c0495720f962635e98c681498ca3be8ce2163a8e6244946a76583566ad827a29a491320f962635e98c681683224118b020ef83c2244a0526488862632a8e63388efa777491320f96268168b020c883be06990462808aca35e98c647d91f261d8f06255a7868c6a7ee079827e62c989a0d997762488ce624486523d09d1a2539a69255c95661d4a6b40d933d20fc83e414933d20fd8c24278a6a61d8e7a51a8d7a631a17a3cba8d286d8b228c68a0228698ca62698b2391892220f977619f88da212985227190c69cba5525bf509f39e946a29a987635e98c663090524cfa1b63be98c9414c3d655250370fa95493b5d8760fb9549) (ReplayFast.packedGroup 6 0x608981a1998c4e1654a2f3919fea03e90fa3d09689276c0060cb41b70cb93ae3348a028e68ef62cca76a7ea8ac628e8b3e38181b6276922e48fa6ca48892422cb8ce28a290ea43c90ca4299f9a8658d69276ce060ce9e7a2cca76a33489da8e68ef628a9faa2b1a7869ae93f651d9472391940650d86522048ce28a2838274390ea09fa0c66de8a2e1ee41b72cca76a8a990ae22081b648b92424879226200879a7564b3f28e9faa2cca76a51d947230f943528eca3a7f38b329da9faa51d8b3e51c4a3b7f38b329daa2a67eaa17621e9e2685c90fe48f922a490a3420cd81f22cb9fde28e8d8e4f846b30e08e4a1ac4f4340ca135359cb3228a9e7e9a793f51b3c86ea3686cd1fbcb327a793e28da82ae1dd46cf1b3886e979993e11c9f121fb4ba73c8a399299cf1637f8ac69089ebd1fbc6b6979886e10487ed26fcad637182f6299836285989bd1dfc8869a8a8da435413f0c88b320bc8cd246c8a2a2b18e066f1a7627ffa18679e82e604f89664fd893e9fa87750bec3226f1a7629c941b7381833a220877e37181b60be9e9d28ecaba371a0f127edeb215f49bf75f8e39203c80e1cc947246c89fa8cd904259c47730c89ffa0e48e621dca7e62c78f4226d45d39d8a54242d41db5df982e11596ad06dc33a3818451001c1da06d80060fb8f023bd94828489d7110ac3ee63841db0768ba6001842a1748ffe59788c35aa879a230902a7fd98568a29779174d06626f842b0768ba6001842a0f6962a7f3977a175982910ad06682680063ad41db00197de0f683f22e980062ca88a610a85d22cd90662b28b5a280908a3ff81da4a292da68893160c88ce28a2838239390ea43c8f8a83190a61eea5ee35984da4af8caa0da82c20e9869240e41db0018ba64228ffe1748b364198aca2d683da06d9e7e58aa03e2b288a65aa965e31981da88aa0fe0a3841210391ed076c89629ca342076827a09fa4b228e840e698508b41989bf0f683f22e9800626f912644a928a4c5a726200930641096a926fc3da001962a4198ba6001a23e42b96aa1fc98564109829174c3da001962a00185d241983f206d89bd35ec9aa2d649bf0c88aca2298f3281690462c0a18a0ef889688a827a4d045d300183da58a90660fc800606d88a63cca05a2c09b664d0442b0f683f20fb8ba6001908a51b90e258a89be2cd8aca2d68a02398842a0e4a86e0c88d7a06992da68893063389aa643c8fde42985d235984da32a87ea94d9e35438e09a58a508b41983da00181b62298f3258aa05a2bf83f20018d7a4d049bf1fc9f9626f50670fb800651b50377fda19d3ffc812200974d364c2da6324d7b0e5a86e0e481da94b8a3931fc3168d24a3b0c89ffa9e1831628e4ba700181b66344a3b832804e0bb89e126fc81220595b526cc2ee10d872126bcb721de49a3204880e4b2413f0c8a26a58d813e01349132a99099001dfaa00147b728e971d1dcc1eaa1b45d72048f021949aa61e0a13911bcb721dd445322087721de86ba11b9e590b5c80e20092f90b1c32603f8371001c2c624481b62ca8a2600189ae9b882d626c89be0fc8e4e2008f022d083822b188a644b91324b78ce28a290ea43c83da3e2a0c64128fde4a387ba1ed89a20c884da1a6a0129f2a2020b0889601e83a6381816a1dd845202d85d606983be419a07126fc3f24d749b30fc931926bc0060b1891206d82d60fc86af4d7931a44b91321ab930a9c98ba51abc8023c09fc243e903284d92b1001c3f226f8f060b18ac624481b600189b24c483da1ab89ae43aa28a4b549af0ca8e06200a0c64328376422869a36392aa1dd46af26c8ac622988964a18a728628322448911e90740072448d7a001a762950a726451400735e89be0b189120f6928643888025008f0600192e64109299001c322200858e3c18ac67f582e288082c20bb800643aa19e4408df207f813f273a88d001c80250083823918b423c18b2a2898f8a83190ca41283a60dd87ba422a72e04f8c7e36484ea3f48fd63ff8f6a26b817e762800643e86ae40c9035440dfea762910e444a26e4c050e33c192fa2039fea43e903284d92a135ec91226c42c70b189120fc93452e9c3da4a342c70b1891226f83f22e993ce35e90e220494026304d7b4408a3a35e51030f6927e44092794f3df961fc94024ba4ba72b18ba6381832a7f386b67fb877621b90e245890ea432908a36392ab5938e39438c3da49d4ba74518f068269f961fc8ba643e90324bf903784d92a92e9dfea45892c92dccaa27e1a83926fc91206da1e50b1c9120b149b30fb9235244c1b628e891226f89b22dc8c460f6962d2dccba660190362dc83da56095e23c09043a0aa13540dc3da5904ba7229a7862e998d63c089fa60b902f8cd97e127ecf0261896926008cde199878e2038df694788c126cc9be24481b628e83da40b90360caa7627ffa18683382c231195ee20094020358efe39183da80f8b2a229904228699362c089b292d95c526cc382042a0ca88689b2))) (q (q (ReplayFast.packedGroup 6 0x5099456506945a4ea8b2e391887a85ca342069820a51281b65138d9a04f9f9906dcb2e2cc8cd24f88a023639f9a87f90c504fdfc690c40fb03e87b606d838a04f804aa1295c904fc006570813e5f1438b0e2804aa129629012c32a2168aea6f18abe012438b0ca8aca001838a57a95ae585889a20a99a65838e0626b438b001813e623813e298838904fc32a2b2813d298c0065d6984220a881a9a59889206d09a7178a6e40d90c50e2c32a2b28006624813f381813e7ffa85628d82b611b41b700181b6506939e8018b0254341b71ed8a2e0e293b64ee939a4e993b288e8d8e5bf81b50e2e0062c0838a85e881a51fa17a2cb943a503a28a43a90ca7e69c5e36393e20cb481b8018b0285e94811eddfce0de88462348f2e58a437b7f382e7001960103ec2e603e87b620688a20de9fe6577437b206837a56995c68cd8a6257d437b59095e656f95ce57e8b2e8b78382a0c8d9a0de963d206c81a2cf982e5e88b2e391982a7f58f2e7f682c2651832e41b87f21ef8d9a29ba5868af4b3f2068b3e24197dd2cfe3362cf985a298e3362cb8a62882832e43a8d9a9604b3f0c887f220da18a9e0974e46b91aa9f14a637f69855206d8321a7d7e663583222cb8a420cb8d9a61783821a790de1fc881a862a78246b979a46da7c5290dfda63447b70b987b527ed3a24ee939e8cd93a51edd18a507437b7f6832d03ec0061ed80fa57595ea585a33657040fb2b28896001a7828628b020de8b160e28b5a361a8e627e80fa3389da220a88365fd40fb5ca973e03e971927ec8965d897ce605966261247b7001943250694268cd94590b9c2e61eda5ae58a89072b28f2e75d88de6708b56993a59e72884aa1299dce9f09aa123ac8c673947b70b987b64ec939e3cb9fda0aac2aa0cb47b78cf947651ba9023cb9fdaa399dde0cb83066f08ce21ed42e700196020018a2e7e5a86e1fc82e69e1987e2cb98823918a4243a90ca7e68e8e3638caa27e88e90b9c00628e987e7e587f20018b2e3918a4243a90ca3a39f9a32a8d8e0b988eb5ef8d9a0cb42e70c8a86e7e58b3233482f27a7a9320b988ea905890696e96362e598f1241cb320bc8cd228a895e241869261d4a43391a20a3b18ce25ca4a3b001988128bc00651149fb28a8b32334a9329ae895e09f827227e49db0c581ea85a46bb0b886ba7e749d700fa3b526aced231744e339484e21ee49a32ca832d25bc882a3686479e086469f24957834a6c524fc9aa81649270238191240c06e24040fb39380f904fdfce04f48f32299b8123bce0636c48e72299901230cf0e445488b1c49675203c0565c347f709a9b911a9ca9e1a94773023896d1b5c5fe09fa0d51ace3e61b5404b0128bb51abc8e624945d32b4a8dd117cdfe340442b23a9a810fccdfea0340fb20880f90fbc13a78043db8c48ea50f1cb16a4f43936ec83a26c541b72cb9f9a7d095f9031df026d54007001832e0318cd20f68b322ac81b658a83920c8a0f60bd8366375a612295439306d9905031c1b65f781b60fba39a3bd86b22ac83c682585d20fc86ae031815a1fd8322615a676334a336482a7f1056d43a508a33652040c72aca0963348b3228a8e6286983922c7946e7e5a09a0c8a86e0bc815a27589b62e68baa3878aa2031893e86087710f1c1b65f781b60f186ae17483ee1ac845e2cc83220bc8abe10aa6ba7fe9cb642d445f50e94228db845d0f1c8a68e681b63cc83da2cc8a2a0f196291acc5d206d982910ac1b617483f2a27842a0f6928a0c891264c1912a8e68ef622993563cc9c66290931668886b10f1c3920f145d306d8006174880e0fc83da4cf480f2cc85d206d86ae0ce888242b83f210aa5b28d082f2449912a88547f706d93411abc1b63ad45d3001832e2cc8ab22d78b5a0f685d206d88a61fd833a3cc8e16805997a2229e7a0e383ca1ab98251fdc1b658a46af222833a79f997a7b183c9174c0060cb81b6641a0da06d8eb62988b368489f7a3bd83f22ac8b5a28a81b6174935a482979a4839eee9ae9bd69fb8d16637904e5afa5623198ce668945d306d9fce3ff965e23097dd0bac8ee23c89550b5ce6a3ba41b70f683f20fb800606d89da0b592860549faa174962d054e6ba9a78b323348a2a7ea8ac6381832a8619e7a0a1828e0ba893e6568151174cb329da952e58c45979a789be3348ac6381832a7ffa1863599e7a1de877624f886e2e7a6590b5c2d60fb85968e68ef62cca76a26f8cd20fc88a617486ae04f889629c89a2a399da233892ca4b3a3364b146af7f383f20fb85960b585d226f92ea4b585d64bf45d32cca76a4d242d70fc83ee16582fa4bf9faa2cca76a82686ae26fa39a3bd82fa17482d67fa90fa40ca1364a8a3364a645d32cb92f64c3931e1e083821fd869ea0c8d8e7a7812a74d45972cc83229da8cd22b188a67fe85d21659c0629c459788f87f26d9837a26f8b320c89ffa174a1767eaa69e8e68ef69da9202165880e60b45970c8a6ba9a78cd2280a39a3bd966a28b967a) (ReplayFast.packedGroup 6 0x332819e8f0a41210586861779bd51edc3221488cca06686d28f0a4126c684161a385de467901d1e2ccca6ed46d300181724c8469f7109b1e14c9cd506dc0fa06d8a3a51d98d20f597e67f6832e96a934a95f98d60b68d9a96298a506dd7e603e852228e81b61a78f2e7f6832e0b69476a128d8275d9bc275486f21ba9de28b99c491a7ca3a1a7832e51da5aa37898e696a8c3e1488cae3329dd51a7c1b628e948258fa5aa2cc8abe0c88aea0bc869e218a34240786d2103a68a857469f96a869e60e41b728e947696b963103ec0fa0f481b51d2c78a60e435f1939d0506dc0fa06d8e7ea5182aa3caa5aa0d7a552469435f3caa5aa2f542ab7ea837906dc0fa06d874a0aa89067f6832e0d797065bc8aa642696c90d7dfda2b28f2e1fb835e0f587b629088db60ba33661647b70d79fda0cb837e29192ea1ed90ea83097a11edcf2e1a088da1fc8e4685e8b22a408aca83190ca1ed8e8e3638caa5ec8e3238d87ba88184da9f0a779291d09a3668a6e1ed830e4319ff683097f9241c0fa241832e2ca8d025c196f26fc8aa61ed909a29190c60b09ff68d5a0c25b14d030cb8aca340a35688a807a0c282b60f58d6663397de4268d9a29b8aa60c3984e95f9315359c32a2b29d3a2118e19340cd026334a4329097ad340c32e0f597de4268d9a2a987b64319ff6830930695f981d241c0fa207c012201c3d64d042ab06d88067f68f2e0aa941d201d42206d83d6201832e3788306893947d201c01248e474b5f980fa06d98d22b18f2e51da39a0f587ee1d297091fbc32a381a22a201a8c6668a12d1d2c35e6358f2e8e6832e8168b220df8d9a1d2868223687f2617a83260c474b4c3931e207a8310d7dd3a24141b700197be00196ee06d837a28b832a3818ac61d29ffe861a856655807a0d78a360ada0e61dd9f8611b871a187860217aa74e064a0ce0a1904e64d8afa27d474b05486fb00183d64c841b706d800660280061e1969906dc00628e8a2e06d883a60241b7001987e0f5800660280060c6a0c237d90ea43b90ca40287b61d28d8e36686fa4c8832e2cca69e9aea93261c98f27ac8cde2e18b8a3429c2903ec0fa06d87ee3caa5962aac3462aa4bd796582a91fbc1b600187ee7ea97c51fbc1b603e834600182ca1fb98792c4cce233797552b8c0060fa92811fbcf2236e83066f041b703e87ee06d474f43b900a1d34aaf32fa54d27ecce672647ef27e87ed2aac32e0c1896527ec3467f6830627e4a4340b97b527ecf2e7f6832e259c2ce6f047ef1fb95ca1fb963a0b287ee2cb89660cba8a22aa8a4658f49671fb80123fa49570fa92e91fbd7de1fb97060b283460fa89662169fce63989560c1935661aa78642b98da34597963379885259d8e624499264d549570049355244d8368cd98691fbc3ea1fb881b391a20e0cb80124d047ef0d187ee0cb830689447ef004934906dc0fa1fb81b518bca0618b47ef001960200187ee5ef462f2ab8df618b47ef00187ee61f8a3a391a20e0cb47ef1fb800661f47ef2cc800625583ea2448a3a00187ee206800661c47ef3348a02381833a3918b2e28a8ac60d189ba89993f64318e8a36387ed255ca3a2cc80060fa87fa244de7e4c847fb001986e00187fa206e7864c847fb0018cd22809872191caae3918006337892247c980918bccde2488ae106dc0fa00183469a5832e0c1a88637882ce6ef40fb06d80f9165c64e9e9438b19da85106ddfaa06da5aa0dec00661e41b728b8f2a8298ab20cb83063649bc103ec0fa5c180065bb81b6163838a3cb837a8e6a05a2c096f264885950e2d3f256580065bb96f2250a09a01288628d086d25928c66191918e75041b703e970600196ee06d8f2e0dea39a5bc85960cba5ae0e28cca2a99dda426a379165d58a5678912564437b00196ee4fe93e67f696f2244832d06dc1b64fc95965bc97060de832e2a9838a42696cd0e2c0065bb804a1a796dd0ded6ce00196ee012837a5baa3365b6437b0018a425bb41b700196ee4fca5ae56540fb03e838a0de862e06d86763cb9f9106dce0600181b64ea95ea5709612585832a165960a20687f239e45970ca8e062b18a2a79ea1867ff8596334a88e259a4ad06dce0600190ae0ce88820be9432515941a516923206d944e0c18cba3668bd6095822a1de9b8e17b9b3506dc0060be888296ca342069820a06d944918be4da001960e220895600194510dec38a21b862e0de86767a1462f0e29d3a0019fce583438b163838a2c4867627e862e3cb9fda23689a20cb87f21ef87fa5718d02578881a5744d038cd95f63918d9a8b0a2091fed5fa59095e61fe95cd18bcd0218b95ca577a33657c4d0358f862f16390ce218820a18b864530fcd9a63949fb27e88627a1815b056942d2c4c38a2c48a392edcd9a1ed4a63001984629897c92c4c0062cf8b125ef4b3f00198092c4c0068cd983d298e33660447b72cb9f990e2c38a74ea09a0b9438b13c838a2c4884a8d887da1eda17a4ec47b78ce8d850e2c006)) (q (ReplayFast.packedGroup 5 0x148819a1d294126c146473cba36e00485220318646332819a904a3c223191d2857a62e14646478db884e39d88c9056cb3228e815a1fb8a620fa86d279f87f9056ca3a2cc800605683d264d9e7e5848a0228695fe19196051fbca3a14880061b4a78685d86fb2418cca2c48d1677441b74d683d658f415b1be8ae104fe2c610f80920d8404b2e39d7900ec1b603e813e00ea5aa7ea946d00ec03a0128aca0568f2e7f6a9020f587ee280881e4ba959a5f88e46a1890c67fd89c683097a5207e9022809fda0cba17a2c88f2e0df881e95f959a24488da8d6979e628982e62e977e0c6883a87549134268bb62a990c67fda0c2606481f0f585223329346148819a32b8ada8f19b31056d7de207832e056a57e633909a2a9989d056c32e3788522332815a0bcc3d64d1415b148819a32b8d9a9db9b2d012d41e0568f2e148804a004832e0c18cca0aa82da6f3404b3cb9fda0cb83060b68049056d41e0bc832e0c18de205642f314880120668cca0aa87b648d41538daa15d00ec03a7ea803a96a942200e8f2a96aa5960cb83060b6804a829875e2868a86054a3224ec41533459bd23388cde502404b148a9220669ac900ec1520bc804a5f795c61488cca00e404b0bc852233289a2012962e00ee17a2c08f2e148832296b9fd644699460ef803a65c812e8f0404b268962e96b804a24449a31488cca0cb82da2b28d9a32b89a23cb87ee6f39e0e764a2e635f996671549a33789dd50bccb328e6852203180120668cca0bc9fda58b8cae4a287b705c9b190bcc5220c8a5ae0bca4128f088c6477415314881521ed8f2e33282aa77647b70cb8306378941e056c52233282da0569bca0aaccae51c415b366947d054dfda00481521989235054c0121488ccaa48819a4eb852203181528f09afa2169fce0cea0a20f241538db815a0048ab22cc884e39da33e5d19af904fc1b603e813e0aa8522001837a332890605487b65ef85220018a4661f89a22b68b3d291e1867ffa85675aa2c60ad88f770f86ea75147b7001941a0c18cba6ed415300186d22418a2e054987e0018b2e2b6980904fc1b603e837a28b9faa1ed8522001813e57096125828b2e391909a3668bb60b68a6e2a990c643695fe7fd90723af8a4a33588f633796067f49e4604381128b1869686b8a43332a41104fc6d2311a786001987e5ef832e61c980a391813e2ed46d3148800606686d23329b1a241ccae61f47b72e982e614880c62cc83220bc87b680f9ffa) (ReplayFast.packedGroup 3 0x5681520c186463cb832e378a24e6ef8c3e0fa93520f4a8a22169fce42b9bae619882a5e5415305683461488b322ac80c619181520d182ca14880c6332801206687ee2dea4128f08f2e1b48ab22cc8a2a890a62e14685161db89aa1f487d635d8b1e26da5ba0f48c691b4c01214880c62cc885a0ce9fce8d09f8e4f88cca066a62e146a3c1191c00619183d2580464705685220018a3a1b490ae9e186f9056c2ca0d1815a0c186463cb832e378a24e4e19b9d191c34605683060b2800614889061e2415b0d1815a3cb8012191874a0f483ea206928d1fbdb7e6ed854a6b1474b))))) (q (ReplayFast.packedGroup 2 0xe80fa054815a0b28aaa0048522191819a6c9464705c92e90b2c15a054803a0d180068e6830625997c1056c15200e83460b28f666f0415303e803a0d181520568f2e19180120c1832e37882ce6ef83d2a28a7861b488628e246d334597ea6ee46470548955056c0065ef81530d182ca) (ReplayFast.packedGroup 0 0xb2c2fe86fa649056cf223ca8379054c5221a540fb)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,33309),(2,5378642594998538279),(3,14524141822477),(4,55935633),(13,7753640345154192),(14,17478939851288),(18,33886689964),(39,28369841842),(49,28635650213),(61,9293627408785417),(62,17488617209885),(70,7050432593597062),(73,26883465353),(74,12806297577109),(75,13150429730447),(79,24204364441),(81,17209452206731),(83,66975412),(84,25816277037),(86,67500573),(94,1803977871144786442),(96,11437948347356164),(101,23123270279),(102,45162637),(104,25682597543),(109,8953894185008157),(118,17341781440551),(120,27836097159),(125,3735817413582200452),(126,3735818307338051204),(129,4546888381588585999),(133,14179607584911),(134,9024618896928981),(147,20217631886863),(170,17337737828888),(172,3826312857559310479),(175,12252775786643),(177,29031211655),(178,4510297532808637060),(181,4620673727438872226),(185,25811237917),(186,62490254),(188,17336668012061),(190,17135757508249),(193,28501422229),(195,1182883855499109613085),(197,105667),(203,108628),(207,8987845910420647),(211,34410420776),(215,15966568209961),(216,40183944),(219,10312046829900804),(221,11056491107476509),(222,65110045),(226,25949985439),(228,15962819579933),(229,25146241683),(230,4511847916955588779),(236,10066995192540174),(238,6732192562617994),(241,4294758343465836687),(243,31999187505),(246,17626207217324),(251,1838984329988415503),(252,2356453844546052783266),(255,20075359784997),(256,20217631100425),(257,7331635779672200),(264,10277415978813956),(265,10280715588489253),(266,7085618310226570),(267,10280715587439108),(268,7437668863781001),(271,24204364420),(272,30648916133),(273,30646815364),(274,30648912516),(275,15692245060228),(276,1163494791976428825816196),(278,10347922430381574),(279,2356453067808732438178),(280,10351220965264902),(281,10351222039006729),(282,10351222040579590),(283,4439156313402465430),(285,24473325190),(286,30917876903),(287,30915776134),(288,30917873286),(289,15829952974470),(312,11055254156893722),(313,4403831274281687125),(314,10492233332577802),(315,8177296429310505),(321,16246129318413),(323,12805221734026),(324,16105367754923),(325,16103756617354),(326,16105367230090),(327,16105367754378),(330,16241463466029),(357,5444222898795205134),(364,8174203805127206),(370,10351841726713381),(372,8671395410424470),(373,8736112142895),(393,17693038444175),(394,1201689695196010413642894),(395,2310319818867502617),(402,2787442124183145030158),(423,8385584916651053),(425,34425129623),(426,10351223251427879),(427,1053377462044435694602),(428,4404043547412096684),(430,12599999410835),(432,20081805642249),(433,8813030826404499),(435,2254616898496063954564),(437,16452052925583),(438,16654588274322),(439,8527906587371157),(440,16655125669522),(443,8315765930383413),(445,2179928567371789265456),(447,1192272524470409933957173),(449,13081708100661),(450,32792193077),(451,26881365641),(454,30920232591),(464,10351840516657191),(467,6903986900071895574),(469,7614282086575795),(470,32939018893),(471,66429121),(474,25549431974),(476,31327619725),(479,8989227292389039),(493,8313147047033361),(495,25954172462),(498,7755020111804075),(499,2001149307240846345),(502,25550480554),(503,33460399240),(505,1201790395014556603202714),(509,23123008137),(513,33323761181),(514,8316583026126367),(515,20080191621641),(521,2346201392622937601567),(527,352166043108153000311078795802),(540,17136296487583),(546,25011505813),(560,66976494),(565,17626462248621),(569,17066897736249),(570,17686859640880),(571,8773508116862617),(572,17066629300793),(573,8315765919871541),(575,22278551144964),(576,4124415236532245),(577,17343106547757),(578,8072368540183188),(579,30657319109),(581,30654171780),(582,32935873173),(583,8739562842305169),(585,26478713482),(587,15902437633689),(590,2198916658883004014218),(591,17613566848142),(598,6903179861900956168),(599,7755020648674987),(600,8671395412546198),(603,24607800985),(606,31865277077),(612,15970888681608),(614,3898583485611839620),(615,6838846670838916),(617,4545198019899832856),(619,4439156314343300246),(620,12462161474181),(623,33476143769),(626,34291942047),(627,28361698446),(629,23128252557),(630,17480965242513),(632,21380802696),(633,5660997938939976221),(638,16377536339494),(651,25809664536),(656,8878579522803757),(660,7789308166874244),(661,55937172),(662,16797136956100),(663,2310318582052708383),(665,17556949555933),(666,17144227410085),(668,4582425151189889678),(669,34022458032),(682,9021791976569369),(683,2328513157380949236388),(695,26130613856364),(697,13080902530100),(699,13449173378038811),(700,9024343482413256),(708,7261198177066560),(710,6766277557256221),(719,25817541661),(721,8953905074508462),(725,25950509608),(731,8949360850665000),(732,8670227172249238),(735,66974421),(736,4777833921411843106),(768,8668436842228871),(776,1211263826925866708993186),(780,8424967100011662),(786,30646815381),(790,17074301029576),(793,65131208),(794,17069315248670),(796,2301059779064566452789),(797,8775229331048584),(799,3717134510257938052),(804,12599998097555),(805,64326293),(807,17273598334602),(808,27291900075),(809,8390129952855210),(812,2237627805679769613),(813,4566173758381447842),(818,66181804),(820,109264),(827,15691842144905),(828,9359956398629),(829,4602202692574348450),(830,17556681115815),(831,31320526469),(835,34154072750),(837,34154060974),(838,8988741414250158),(861,8319476780027949),(862,14871366020238),(863,32931145365),(866,7260167389125254),(869,17350247147173),(871,31871060013),(872,2365749661415635518626),(874,34426185429),(879,34291970741),(882,16448964613799),(888,17350658468020),(890,2365731647772771330228),(891,22962927590943),(899,16724382278806),(900,28494080647),(907,620162357056083571276622004),(908,34425137384),(912,52260007),(928,9023998518163976),(929,2310245324263545373),(932,17556937735330),(936,17618136293023),(937,34426185964),(944,8245948693173927),(945,13449243308645438),(946,13449243307596862),(947,7614278859041929),(949,8213794818171529),(951,33347194021),(962,17557489047772),(973,30916562575),(974,203559),(975,66974437),(979,203529),(981,207625),(982,3699106088230921),(984,201485),(986,207629),(987,199439),(991,207631),(992,13763663172230),(993,204565),(994,213789),(995,219933),(997,219935),(998,221983),(999,204577),(1001,201509),(1002,203557),(1005,524607676662008246438916),(1007,34558303977),(1010,199467),(1011,201515),(1014,24607800986),(1015,217903),(1019,1154648567740374532),(1021,23130348164),(1022,201523),(1024,4546183591933524505),(1025,4472477100292633),(1026,215863),(1027,196407),(1028,204601),(1029,211771),(1030,4475982331013661),(1032,199487),(1033,32123213455),(1039,201541),(1040,2310315899571957289),(1041,67215513),(1042,7516303143849202714),(1044,65372848),(1045,7732335187937758230),(1046,4295746193206367394),(1047,2365785690349556040866),(1048,217935),(1053,2273154490202551045782),(1054,16448427742887),(1055,13689750181400079),(1056,12530075127439),(1057,12806296000167),(1059,3447165995216348298),(1060,2001606773200131081),(1061,25809665553),(1063,2310319816176327197),(1065,217969),(1066,10915890115400217),(1067,24607800977),(1068,33348768484),(1069,3843903803834835594),(1070,6838365632402564),(1071,67218128),(1072,8670227165942407),(1074,213885),(1076,4439754863674731657),(1077,8988677133917858),(1081,25952084127),(1089,15966570062384),(1103,17626462249135),(1106,32677665966),(1107,4293701090009443854),(1109,17546997218948),(1112,26267918565935),(1113,65136361),(1116,8877338803583513),(1117,3248161327198256157),(1119,7613657560721541),(1124,62212749),(1125,32125834919),(1129,6343651677453853),(1139,12806027040421),(1141,17350253193396),(1142,8811238468959898),(1146,51191833),(1147,15966584522793),(1149,17618131819566),(1151,15966584508457),(1153,17350634043409),(1156,9291426235685385),(1200,45154860),(1228,7046780912146953),(1235,34426185931),(1246,11421540700709),(1268,24199113351),(1275,1163698193149234830712458),(1284,8946743038458381),(1303,8636413163690666),(1306,9024756609571544),(1310,6345151156338201),(1313,4584534561286322205),(1325,7261060742585993),(1326,28635902600),(1331,5446372444967296526),(1332,8601641914812469),(1334,16455818632364),(1362,17620019797663),(1366,969752721797568010761),(1370,4439155487956083343),(1371,12390749988904),(1372,21246320680),(1377,2002345645007969798),(1386,16241463478317),(1415,1765021082466888523404),(1417,34416467657),(1421,1912738515754624294532),(1427,16036245622425),(1428,37821063),(1439,8738942885065256),(1440,67469864),(1445,17616384369796),(1448,4582417027367194655),(1449,34425118353),(1453,62246572),(1461,14519704529477),(1465,10492576661261834),(1468,45125676),(1469,17143959761079),(1476,24333591173),(1477,28506688153),(1481,17418833472196),(1484,13484212781605917),(1486,14179603914381),(1488,9776432161288),(1490,12113722483208),(1495,4546395797679268369),(1497,4582918419585228352),(1499,34426181787),(1501,17615982764681),(1504,14248592088200),(1505,8739903877471790),(1506,14592593963652),(1507,20493046666767),(1508,62738063),(1511,8954175513229423),(1526,26745981390345),(1556,3572702457211719815),(1573,27701354577),(1574,6633809821015760937),(1580,26881366665),(1585,8385998039310383),(1594,8315629300946989),(1595,16452051345033),(1597,34410428063),(1606,8989432367896747),(1607,8599577370372740),(1608,13284240077358),(1610,66945712),(1611,41759368),(1613,17488627736768),(1614,8174890991505929),(1616,10878116188176),(1617,34409627289),(1618,17625670315673),(1620,34155126446),(1621,28501420683),(1623,7436158243466800),(1624,17136699133078),(1627,28501690008),(1631,2310319541298420253),(1633,8390129547567212),(1635,3428585057336185369),(1637,17419635098266),(1638,22186107525),(1639,3501490389229839492),(1649,5992757277250575),(1650,23130348169),(1651,4620602807860943019),(1652,8246431608559245),(1653,7330467011696779),(1654,16105367230093),(1655,4620602807860418189),(1657,6202088480580111),(1660,2290644072760118110740),(1661,3175539957498389006),(1662,4293417964945825288),(1667,16237696440345),(1668,8174891275718697),(1669,3176313734648058376),(1671,4186036773160776233),(1675,17626198806725),(1684,43514104329),(1686,8949980942916654),(1703,16241455558701),(1705,26268053302831),(1715,31320526479),(1716,8385581939973674),(1718,45161095),(1719,6415673745810060),(1721,8811240354044045),(1724,5316995104567464966),(1727,17209580414122),(1728,6274522591290413),(1730,8316591367289901),(1738,32124522121),(1742,8738942616629812),(1749,28639844517),(1754,14385500985993),(1765,1025597568283200200196),(1766,16237689074201),(1768,4259572110838493225),(1769,9023439905030189),(1770,9017388024492057),(1782,9023164220768297),(1785,8315214024956436),(1790,524930602805904386298886),(1794,31320001165),(1797,37558921),(1800,25953132195),(1801,32929827469),(1809,8671190059674791),(1811,17625670865049),(1812,16386944719977),(1819,33470882441),(1850,16248989638712),(1860,8598479468276272),(1861,34405941313),(1870,25953132205),(1874,16379169266741),(1875,8671396218104999),(1883,8986886527348377),(1884,17488635036225),(1887,61180553),(1889,17350658479828),(1904,32005804240),(1915,4295746327951757392),(1918,9023998812868724),(1919,17074569464008),(1921,16447085301389),(1924,4511953470075001003),(1925,20036262538),(1926,10280714513697284),(1927,16654588274325),(1928,31736307823),(1930,25543124622),(1931,16448965138058),(1932,31319214733),(1933,17418838718651),(1934,17626474054331),(1935,27836125838),(1936,16383207117454),(1939,17551302426254),(1941,13833189533832),(1944,2125489689979423114394),(1945,4602520039787431074),(1947,26267918556703),(1948,16454879108267),(1949,32132126375),(1950,33073499286),(1951,57774737),(1952,8811239533256331),(1955,51730597),(1961,23801450149),(1962,55675557),(1963,28506688165),(1964,52529829),(1966,13081847360166),(1968,16318114931866),(1970,199463),(1971,17626478013678),(1972,30915776143),(1973,18960943121),(1974,32139233480),(1975,9058839049895598),(1976,17693044735659),(1977,17625661935813),(1978,16791892478597),(1980,44911245),(1981,33885083301),(1982,5316502733550800912),(1983,2805059747909703048717),(1984,26488166565),(1987,1913118077396995599),(1988,6838640511356036),(1989,16862759970453),(1991,8811239545853579),(1992,41756302),(1993,7085755747341444),(1994,12389946041485),(1995,12393570708109),(1996,151333),(1997,16104159270543),(2001,66945723),(2002,31319215759),(2003,20493313791503),(2005,4205462954568150678),(2006,8883537142196396),(2008,31871062700),(2009,33350341350),(2010,33348244198),(2011,11842739051140),(2012,2236207379967984883362),(2013,23124581002),(2015,34426681015),(2016,17486885510315),(2017,15903245291158),(2019,25543126155),(2022,13378874565257308),(2023,23932512403),(2025,17626207205563),(2026,129785),(2027,29039080084),(2028,17626477220583),(2029,41759380),(2030,66974398),(2031,34290893499),(2032,26268053304887),(2033,196477),(2035,49114783),(2036,27835861128),(2037,33461973652),(2038,65383105),(2044,2309813013807095421572),(2045,211839),(2047,33468265108),(2049,25952075418),(2051,13449243308613151),(2052,33460399252),(2056,13081847360170),(2057,4494221511301360290),(2059,31870799048),(2060,32140284616),(2061,34426189044),(2063,66684561),(2065,14591654439565),(2068,66945695),(2069,8777913827689634),(2070,67221657),(2072,21380013195),(2073,1792258112351079304324),(2074,17626477228734),(2075,34007774879),(2077,10281058111080964),(2078,31320004773),(2079,17625670332599),(2080,17626207217372),(2081,6768549871301271),(2082,31325245093),(2084,67238616),(2086,25144671897),(2087,16241447983185),(2089,66433217),(2090,17626469597855),(2091,34291942078),(2093,8989020060222626),(2094,7259957204163206),(2095,11839114384521),(2096,13449243309403679),(2097,213819),(2098,3500503712831706249),(2099,27017948305),(2100,29712019103),(2101,8423450695245967),(2103,34291942071),(2106,13081841052814),(2107,25146769038),(2110,196399),(2111,3897948306243662481),(2113,14252096446097),(2114,16798201504940),(2116,8213655783575702),(2117,4620463863129810070),(2118,32796664995),(2120,67238553),(2123,17625667169945),(2124,8918925657080994),(2126,13484419343478832),(2128,28636441241),(2129,6838846670840452),(2130,14868009003144),(2131,31333126309),(2133,27019522705),(2135,32795871285),(2136,8777841881485974),(2137,64828052),(2138,34142510222),(2139,10464724849286),(2140,25144671886),(2141,25144671889),(2142,65386689),(2143,67221705),(2145,33468265096),(2146,25543128217),(2147,6732608645453995),(2150,17350251357876),(2152,6836922120737924),(2154,23667754636),(2156,14321487261326),(2157,17556937454225),(2158,14252096430734),(2160,17212682104501),(2161,11839786261130),(2164,16449637537418),(2166,17626476149947),(2168,17626476934815),(2170,11839114910340),(2172,30654171789),(2173,66974452),(2174,32140282028),(2176,29032788616),(2177,64828040),(2178,13449243309407287),(2179,4512205958834713),(2180,17626477228782),(2181,3500961729889246852),(2183,28506688141),(2184,27030008456),(2185,16454879106703),(2186,29039080072),(2187,16383207118025),(2188,29039079945),(2189,17556546616507),(2190,33484276407),(2193,13766353039497),(2194,1182883853432964804127),(2197,40184980),(2202,27824827531),(2204,31862131332),(2205,27295072946692),(2206,16860746704530),(2207,4367909821669803170),(2209,15692245060237),(2213,2365785690005681306786),(2215,23380213643801),(2216,4548370807282558100),(2219,12185801661065),(2220,16103756617357),(2221,13449243307570735),(2222,3500820990655270020),(2225,24204364425),(2226,8738115030163508),(2227,16103756617349),(2228,17336668012057),(2230,16042699105430),(2233,32928516757),(2235,12117487982637),(2236,14388186929289),(2237,6238580965450381),(2239,5279768801946375172),(2240,7365512199476358),(2241,605636478914483663171097),(2244,63822508),(2245,14250881662618),(2246,67211921),(2247,13286388871822),(2249,34417516177),(2250,8883525435537945),(2252,19364385929),(2253,4512334934207005),(2255,25953123982),(2256,49888915),(2257,15969947823752),(2261,48050836),(2264,29712021162),(2266,4403268670215775896),(2268,1211263844870033907473058),(2269,16796187963538),(2270,17341512473140),(2271,16454885153966),(2275,26478714509),(2276,20036263565),(2277,8953906156130998),(2278,131285),(2280,31856875685),(2283,16448965138603),(2284,16448965925035),(2286,6694659355858444),(2287,24204364429),(2288,16240656586797),(2290,12801165253133),(2291,32930617509),(2293,28494080651),(2295,12116667159079),(2296,7297072978272909),(2298,8601641915345572),(2300,8174891000975405),(2301,16447354001037),(2302,8174203805159465),(2303,16447756654218),(2305,17066629296695),(2307,4259643996797228708),(2308,16241461893165),(2312,9024343484254936),(2313,31328406153),(2314,8742593091709108),(2315,33885641444),(2317,6886012574018330143),(2319,11978433962127),(2320,28103232137),(2321,31856088719),(2322,10280714513697289),(2324,12528190827145),(2325,17140310936708),(2327,16929599868057),(2330,10351839440555526),(2331,4757809466641222660),(2332,3500680253165605508),(2333,20218434833935),(2334,10492577332614666),(2336,32123735686),(2337,10351839440555529),(2338,4866107376249082886),(2339,28367202948),(2340,8742660597195414),(2342,8668436843801747),(2343,25953917585),(2344,31318429318),(2345,24473325193),(2346,30915776137),(2348,24473325199),(2350,32125836455),(2352,4510191566036743317),(2354,30917873289),(2355,31320526473),(2356,10773365787747858),(2357,31320526470),(2358,25952083629),(2359,8212340430670980),(2360,33348244135),(2362,150281),(2363,5280754788997532676),(2364,30646815369),(2365,31317904009),(2366,153353),(2367,31320530087),(2369,30646815373),(2370,31317904013),(2371,12805221734029),(2372,23398795917),(2373,31317904004),(2374,13423693340815),(2377,11496591528580),(2378,4548370463685167252),(2379,33603536538),(2380,12805221734053),(2382,31865277069),(2383,50684033),(2386,17626205108411),(2388,34410420881),(2389,15969947824776),(2391,13449243297348667),(2395,23123220511),(2397,17556947698329),(2398,64072388),(2399,52769425),(2403,16799270754357),(2404,17419509793461),(2405,66431681),(2406,14519709495833),(2407,17614509244457),(2408,25140472974),(2409,4548369845209876628),(2410,66421401),(2411,25953123993),(2412,24607800974),(2413,27967176334),(2414,57777865),(2415,6556824489765010),(2417,49897537),(2418,33065617046),(2420,8667955000596118),(2421,28360124552),(2422,3500891359399975558),(2423,14521590422153),(2424,8316592448919611),(2425,12875151531686),(2426,11978433175173),(2429,25952083601),(2430,47531668),(2431,13766347526788),(2432,3898583486417932420),(2433,17626476151483),(2434,17557485631681),(2437,16383071558791),(2438,32930613892),(2439,16311526185131),(2440,66184941),(2441,33885086349),(2442,10464725373572),(2444,16108462350986),(2445,29175148210),(2446,66181863),(2447,33885112491),(2448,9293627406424585),(2451,14871640497319),(2453,62216355),(2455,17488635873978),(2456,6132957785692806),(2457,33347183241),(2458,64309909),(2459,65132265),(2460,6132957785691273),(2461,8953901983034518),(2462,7614279932783750),(2463,12254117392437),(2464,32930613901),(2465,8423313521318024),(2468,8950049647425088),(2470,4758337853920645636),(2475,4566279105339288226),(2476,22994559117),(2477,57778329),(2478,55939729),(2480,20418149916),(2483,66421438),(2484,10278585284708868),(2485,8808967500543115),(2486,29043274376),(2488,8878438315229745),(2490,14388186930319),(2491,33885114028),(2492,2309507622560095775),(2496,27025814161),(2497,20218437193225),(2499,24204364437),(2500,13484006623171610),(2501,11414829030953),(2502,16455825729186),(2503,14867740567176),(2504,3898442266671648901),(2506,17626474054327),(2510,13378874565253212),(2511,8883330581113012),(2512,9024343482675401),(2513,15692245060245),(2517,12103365976105),(2518,8883328695494835),(2520,33468270233),(2521,66945726),(2522,66974428),(2523,33323768333),(2527,17626476174523),(2528,25543127694),(2529,54345361),(2530,14179604701327),(2531,17273598859435),(2532,66976500),(2534,13766349623940),(2536,17625670871193),(2538,66955969),(2539,34410426015),(2540,55390856),(2541,16861284100275),(2542,12805221734031),(2544,31320001161),(2546,13357122403993),(2547,15829952974473),(2548,665327331016819347974),(2550,9019453372170293),(2552,4115038294068507284),(2556,3898476965178192529),(2557,55413413),(2558,3898442266670341773),(2561,20081801185813),(2562,20438914697),(2564,31317642895),(2565,5851894029505062),(2566,8246431608559242),(2568,17625670343397),(2569,9023439911321645),(2571,52769415),(2573,8883329102358708),(2577,8636211846025366),(2578,33470901913),(2579,3501596493847543449),(2581,8775501788295826),(2582,13288405290661),(2584,13378874295999005),(2585,16930540709017),(2587,25140474510),(2589,34291942075),(2590,8351845675784363),(2591,11429459808777),(2592,16655125669509),(2593,4548368743013608000),(2594,65114217),(2595,8670227166728839),(2596,8739487528276496),(2597,970257933368670032905),(2601,13213483688489),(2603,21381067406),(2604,13766348841097),(2605,14179608895631),(2606,33467740819),(2607,5443132182185135118),(2608,3970287446398940309),(2611,9023577350799407),(2612,67236560),(2614,49901219),(2617,17486880005263),(2618,13449173369910831),(2619,8312864250272264),(2621,9024338508722836),(2622,4492423457056567953),(2623,34290890399),(2624,65380545),(2629,8599858830199444),(2632,10464699625485),(2633,22279221418505),(2635,12186470390409),(2638,28097992845),(2640,17626190403749),(2641,45152300),(2642,32128199847),(2643,4620675173498576039),(2644,6204154116071471),(2645,66975481),(2650,17137095488145),(2651,40184968),(2652,38866969),(2653,5851894027407908)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28363,get4 s28363 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28363 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x545878e531517f0ca82ee45f535f0f5935d4ebc3d64eb546738c8e36260a205515c3d24a1544f3be934550dca1e41153bb00193ba58054273be987d2c6c0062c6479f1e7936e1e093714fce05a2bda31a2b1a12e652832aa114e6f4fc8e6d1e7c7921e794f54f9d3e6554540b0019321500d52a9b0949d4fece0691753f70e1951d4f8d3e258e53f33c08f064d7528f4a48efa4a353e73c18efa54d53e33be963d4f3e5ca91c8db93b2cec63b28e463938df6600462b18a86354eec3d251153b700183e652753b30f592a54eac00655553134c49879479d83e001952145bd1e6001916d45ad1e200191690b9c2e6527490b0f4963d0bdd09e56e415b2b28b320bd890a05653a71e5980d4e7c37e57a481f499881e528539b0f593b94e1d3864e683ea0f794a14e6d2660f492894e1c6d24e253534d499e667d5353097824209599e14d2c82e20a95ad2c4cb125d9534355d96a25a1533f393a7114cbd502557938a0b499f14c7e342667509f393909d4c6c0065445313001954d0fdc0060fd93814b9caca88a48a700192e5208c006229882252752fb001925d4bac00655452e70f8949d4b3df863cd40df4b380da03794614b3d33603892394b2d53e03893894afc95293b880d4aacbfe312529b3d58bb548bdefa118504f413922d4a0c0064a9527b7319b8a28f9cd9498d5e23be95e548bddba6a3894e76a4533733853270e439b323839a987451321188561445227052a0bd483d94e660853e642439b3988399482da921299d65480cd9a66051f36b19b0e28f9b21477cbf6a0851d370e9b1614c9ccd3afc48e70c4cbb3af8cba718454b1529b2546dcbf2445d11693f510f4439e3a9ca9085443c60a443507b30d860a7e0459f16798c5359cd667419ce61359a5d12ec4ba7009a5e1319d05372d07a2118dc946cc98201fa5fd445cc2a92880ce4454e1b2e18b8a386847d24bc07e02d8dd624b811d46bc4d675a51ab1309d69467c7be49d4d035d28d0208d9b61465e206713518f30789de79c518b4b48006493514704890c302c90c1164c592a54513301fa61944bc4a21269d653afccba3af9c0136cc0a636c502f40b9ac208d99e9446e4f293d911944adc966a591271299d6930ccca23459f824098c31448c44210f8b8a8b3511f13584ae71d4ee737fa21217e8ee5446cc0638c51170329f55443cc36465910e11f511330a8edd443c02a7df9e2d440cbf238c43530d482a943fda566a5853a67a50e337f9029437e59a66450cf34b9c51426c28201da5fd425c48e75a508b72f9d6a14d9c1941cc5ba7344f673d9a81671d4f673d98492a1f9c193d9da1a1239a71125cf661259d661239c3941bdc1a1249c75362c0c236250677719cce14e9b15413d04e76b89526a2504f251894a6a4501f4079dc5125c4963d94eeb3ba9dbd33cccf240edc3a68684d67064cf333c84be1309a9140dc8f21e8945133cccf275950337309c3214d9d9d125c4aa1259c1940bc22a09299fd3ffc47a11d8b86005844516ccffe16c502b3b8a77e9e3501f70e85367334fff8fe849612b9a193fadb4214d9b5d3d9dc926f784c271d4f4376f9c361529b113badcca14d9c35341cc9a3078bf23418d113b4d4ca53c845654649c704c82262714ebf1249a5d341cd060c58416184a2953adcc1e7e0491324494893a2e39a3794e7b3078c2e38f4e2f2e78e2d39dc5221444e6f4cb8efa4ca4e6b2fc90b1394c55a8fd4e1b00a8515164ce1a6d785926d24e1b16699c5385c94e9a64dd701fa52536ed0ba1dd4db301480ed366c00e64243bb055860e0ee4d937279c8e28f9b85361c11e0498ad6a234d8366f96d666a4d6b3f28009359cd666a484ca7594d6713484ce69c4d030979741167dad2167859a6de4cdf1509dc512ec4ba68684d270e44bb12e84b66a44cbba5d84b61229a39311c9422884c3f0999dbd2fec5aa91a4bd70ff9db12f2cc8215585e6987839a3988e6e3438cc11b5c28e17f89de1b5a8e61a4886a52d4bc7015a44a3ec8f560298bb7098a46d2e9c5e63268ba508fc0a208f81c52e9c5528ac4b7b30a85da92a4a4702b8a452cac98228e4aeb02d8abd2b8c28a2b6c56e0664abf01d82869374aab2ff856a93c4a6f1258a6341f8fa20ff4183019818223f4a4b04c824e02a9af1291c27a0474a3b307a14d05ec9462f28179271cbc6a2549b72fea1f126ad4e655181ba52749a304c822605d4967277a225195c656538866e4934657195865249649572b0962524fc32224f491349283de4d941af06b926206e924d06bc1aa06b94e9236d2d606e933920ec5326c9482354a83e6497481f0f79389205e8a65a647ff20598821ff985d206c81a52692460fd9361206d09649683e24854817205882e60f47fb49b8ce249347ef5548cae53547d749a94a60f7938d1e2d38252783de497476f51b874b0f496291bec1724d146d348e83d64ec46970018b2e61f46477f088225cc415b2958ab22cca7e100ec15a00ea39a2aa415b05680f9) (ReplayFast.packedGroup 6 0x4039555085c7961f5924649a926e1d3924d081d2164e393724e4936a52381ae06981aa8cf9361076c0368148f1e9ea88d6076820608583ea0f4927d085c32e0b388d21e583d20fa919e1159c7630e9b9d081e05208193a20f59229081e0523c786d237fa17aa408ac638f8afea539fb28848af283589564eb921a48888da1159b49076e0521e241bb7218c3a9299ba906ccf1e81492164dd93724d8936a0c6838606a938a0eca17a3e48afe3f7a212335859506bc836338951d00dc03606b8b5641441af00da84a00d8f2e237867623487f2a40a17a2bd8ad699381ae0ac81b22289a5a7ed832264b893e01e80ae069a8e604789562608316a2da78a713958237c81ba635985a62e81daa3aa0faa2f41bb06e84563be983106ecefa27e98bd06cc0367f681ae0aca17a2bd8f2e23786762b5a64e2348b022bf8afaa40852296b95f614083722508956a3d85d23258d7e1fa855215581b220b962e345930a4d78206115914e6d49b4e6ae8cea32c41b33cba5ae0ac88de19d81b256c88de19d864906ccf2e237a17a2c08afea40a8f6085895619da5ae57d85022bd8ad699381ba1a9928606c96211a9d60e6d2845649845d32b594650dcca220dc85d1140e5ea20196323af437394b8ad626c8d7e1fa85020dc8a9a2a786a627f9eda38f43732b5837254b807a3e0a0265a549b338d8e322a58e023188d0e27f45d32b5a1660d8a0129e88af226c86a6a0d41bb3cb88de19da17a2c08afe2bd8ad6993a902255a8f608583d606e4217153a4c217441bb96b88de19d8216a3d95f694b8ad62bb89820d68e3254b8d7e1fa85028098a4606e960e6d284563be930d2bbc8de19d8d1696b821657d8ad688183723afa7a20c7a27a29181ba339914e4bf4a474bba7164c042b385e8af63cb88de19d8ad6993a9022bf8f3e814a5768849fb2318a0d625582b120bd5ba0f592dd0acc2b256c864b0f592d50acc2b24a1962206c9b4a11595d90acc3d62369b4a11592fd06bc03685e8af63cb88de19d8ad699388d2a409fda19281ae2289fb664b893e01e8a46a39895626082b238c871e20b8ed25e79c9920bd5563bea59d06bc03685e8af63cb88de19d8ad6993a9022bf8f3e814a5768849fb2318a0d6255949e06b9b4a5398456544464b00d8f2e237867623487f2a40a17a96b9fbe20b926a54694a655994f20c68df606a8ce21928fe23f78f9643c8aee0ec482f5278af62b5a64e49795f62c08afe20b8ebe55589b253981aa3be913126ce8ba2b5a166a3d8d861c398b22bc89b210d908e98e858544cc2ee58c960e153a4c13afe8ba94b8ad60d8a2060dc82ee9e883260138d7e9b5482f17495562018efa58381aa539480790fa5ea58c96960d845d32b5913238c8e369f0a20506dd0d284440375aa85d2589a4da00d885a58640378d592e62b2832a9d98036553880606d8ebe20b882a56d4ebf75699a63b3876a722888a3af4807525931500de8da8348035174d6aa60a880658a83222b2a05299d95a621895921ef845665a9c761749c9213384c27189bde231856a7288d4672555a77ed992e01e8322862a7ca232a7827e38b0200c8676084a5ba047518f4d593164d6918e5698b2e43a93a64bc56330858a12291562796b961b2019629584cefa4d5560f6db9b5a1239b45201c806553530b0f59309582ca7e9b656074b6900e4d64f1b3c6a0a957fce4a88355fb3be96b152ad3da3be93dd51dcefa51d4b47287a1062d1a22d0b6c2da68151a70f4923945dd1a645d52433be9241525c3d657c548f3be9391459d16690a49f727c89f624d9f814a4c2b65a5474f3be874d1f5c7d649dc3de52a949657e948d45cc3d245c929249d927e57ecefa4034e4382da1d930ec47a11d8e4230e8e120329e79403d0aa20d900e882474f0c6874e83055f7946a16957bd66e31397d1579c72e579872957ae8ee69755e71c4a915578c58a160843a7dc4f8300b8f81575c2ee0d8807e01e872d44ce66a44c8361574ce9678455cf1488199547d51e6a9559b5668361571dbb20e48a3e8879dad570c41a84650d338890d156fc04e7c99851569d35a8cd9305567c8624c748871158885174cc66459a396174559b0da8ad2047801e01fa5bd565cd1e749559392c89ce993558b1068b961038bba3768725560c83e01396360558d16a3340db1e880da6804e0fa489b251afc6be383555b4ab930666392d94e9cf8a83190ca1ee518f4c59fc24c14a4b08b8a49200cf0220049e739389e51e7c0061e750431e993a5185c61646349a301489a1362c5ee3624453972845131cc6e631c4803200904154dd64e93f552f380a115117c866117552312b9559528c006528483f082831688547bb39183820dd9f9a9ce87ba1a68d8e32a84da20f551f83e85950cde4b211d833683a4ecb3388ec945fcad245f550f0c8a8ba81954f752a8006585534b200934953ac6421969655221dc7a6f884be68f477f221a8da3159e661df8da687054cb8a7832d52dc3d251b54a3)) (q (ReplayFast.packedGroup 6 0x2cb8f2e4b0919a56392ba3c6a0065c296d22d08e4637d98f62349ee65b887f21ef9db60e09fc219188fa43a90f66c99d761a8873e831904a415816e13886ad1d2d4d600196f25bb9702a408f2e4b088de18fa56e286867e59196c25be8c4e9bc46d3219a7650d3c63e0d383591a0c006551421b3958b3a3c38eae36a821a89f9ecd19dd3b255d45d34618006456439755d8006522438b595800652b435f0d79d1e74a8d2674b435f0d78d4a34c9d310d7d596748435b77b8d423549df50d3cd363579df10c3e41294395a90bae4127db95a90b6cbf277f40db17985e20ba403703680363caa551036c0361a0905263380361a080da927884e218886a27682da0c380120cb90522378ef61fc87be2168b260d3835a51b835e0e293a643a8ec90e2d7fe403968d0d7c036036a49e21a868241498d10d6c0361a09052553434f00d8682237864a00d80120cb868203690522378ef6927884e0d3952657f94fd0d3c0361a080da927884e218886a27682da0c390524e2430f7ed992e0c88aca83fa7f235e826a58742db2e5840e2ec8aad0b4c64e62642cf313895a95740db03680361a0905107bc1ee31f42b338aa111036c0361a0a53e55380da1db41db79f8afa2d140db55381da03680361a0891e23280122b2832e0b182b20b388565aa8c665dea88a0d742cf633962a5aa98d231998566278d6631399b27599d06126982a7248df699e830e0d695c50acc0362b282c6004958a80f868223287f25c4884a21183967c4804e97684fe15d858210ea63a7988cbe1c48c8a89581660c481a663398d20ac95de56d81ae55f42b3391837e0ec8f9a43ea20a8039735076c0363c7a551036c0361a080da23740df00e94fd036cf1e3bd80fa553403700d9faa00d8b3696a81da03682b23bd82d2272a0a629e8a822a18ab22b088de0d388d21d7a7ae0e2a49265b812603787f21ef82ce36b8dce0b685d20fa95161d3953d174d42e5209152518845620b8ce23139aaa30d9a410b6d23a4c1874e4cd42d300da5aa4e142cf1f58ea506ccb361d7a17e28840db0ac8ef600d88da96a8b3603681b20d3a59685f832e0c1916604980de0b39a0a0b695ed06cc0360ac88d619d81b207680da96a8ef6520942250e940e338901a50ba7ae1b440db2cda5aa3bd950249994c64e2a59685f832e0c181260b480d9076c5d2076803681b8749174c1da00da06e96a86d1076c03681b87b906cc8d619d80362cda5aa23682b23bd89caa1da0de82ba60a9ed87f215a834e965830606c917699fa4061e8942d06cc1b2076a67e17448db00d82b23bd8b363aa8e5a7e9a5aa3a988d615a856e5349502965a17e0c18c6657b8391235e53e0ac47d715a87d520be1328dc48073f794cd1f5e0828fa478b3638dd253242b300d9faa1e282b200d8b363caa17e0d381260378c666ab8c4e54f83ea518478b96a80350acc78a00d928a96a8b363caa17e0d388d2319923a21682b2a249d8d1e2c0367ea878a0f580360ea87bb96a881d1e2c036499a5aa469477b31398ad1d3c79603884560499a7668d9086a52a4b267e46a77219a4e12f9bed192cef63c780f9174d25252483de4db45973529d0504ae15e04a8709155cdea38f43371cb82b61c9431b41b9a710acc7964c142173808ace9d0421320c87865c841bb1239a2900dc2b206e82123bd821600d88d221683360c64373523938d084c21606e80360aca4da0dc9fce216833a834a00623288d20f29f8e85e8b0e2c582122a08df24b3876a1a6859617483ea85e947e85e940e1559439174c3ea52045974d693564b69316155c82a5cca2b50dcc2b200d83720fa93ad0dcc0360ac945648d42b306e80361e2885a834a17a55342131de97920309ed22dc821224d8b5227b421706e8207217a765076c7a254041bb00d81ba2d5905223788ca3bd8f1e07682060fa92ad081c7f24f6921e4f093de2cba20a43a8f8a83190ca0f5939621393c68cd87ba4ef41db53081bb085867623288621fc88de3bd905208181ba07680361b483ea463421706e837208583ea4bf42170dc820606e81da1e582b23bd88d2696845608583ea1404217085a179140d6124d642b30dc820606e81da0fa82b258193550dcc03650a820607680360dc947651c437351b82b33cba17a2b188d22bda64e6968456728420706e81da00d9d3a08182b20fa917221388d23cb93050cdc3d20fa928d081c03607681ba74e82b20818f2e234884e0fa9171081c03607681ba74e82b20fa803607681ba74e82b245c884e0cd955a1e582064b842b30dc82b250a43733bd88d2213831b0c6939a3be89a50c6d24248f42b30ac8f2e234884e4eb92350acc6d28cf81a652081ae50142071159c7506ed51200d81da081938206e867641488ca218881d06ec79606e8ef655388d285e9a5a11582172bd8ac69939c7506ec2b21e588d206e84566964207076803674e8206085951a0c6884e2348f2e545431b49d9255085c206085884e2348ef60accf2e55794e6) (ReplayFast.packedGroup 6 0x237816e2b2a0a63c7a0fe34388a20f68b4e0a18a1a14a87c2257865a661995e14d43db00d82ca04f971211188de3c78bf23438bfe0f6816d137c2ca00d813e5c484462fc831a47f8bfe2e288ca05b885e1448d0e14a82860f6c65a0d7431b0b2803604f97121118b860c6a4aa4b98ffd0c6c2ca00d813e5c484462328b8621584820bfcaca0b142cb232803605b82fe011a412052a81a2e28b9a0c68c5e47b860211e88460b2431b0528ad60b1830e47b8ed67dd83610c3c60211f42ff00d8cca23288de3a682fe21288560c3812a1b3430f23282fe215884a2378e9a00da3128fa42ff2378e9e3a68e9629d88ca00d82fe1b397121c995c2a1e8026232803605ba2ee7fca0ce31991ee1d487490bfc8de3a688ca00d86e6857870a8c486dd0b2c0360c3816d086d9d6a0640971e1980d012c0961c286e68579e1e00d821a0f68049086c70a1b9a15e78780963ca803601240971c280be02186e604aa15e96385861f487c2025a8c22cd821a00d88d21f187ed086c0261c286e604aa15e02f808616187d2025a8c22cc83060c88b361f0a58e01e80167878baa2e38a9e00c82ca9e88e42086816e1529d72241421b00986e61c280328579e1e2ea812a2e385861f08e422e782fe13c831a0869d590c6c6e604a858613ca15e1f080261b980321c2a15e7878baa04a8b8e39094a2a218b9e2e399523179df90b2c0261c286e604aa15e02f80861619e1e2e780160bf87c201e80320b28e925aa831a528878660242cb1b9812a857870a02f808616187d2025a8c22cd8f321b9812a1c280be02185862a68a8685787d2025a8c22d384de7878b9e2e38a9e3188e39025c6e604a870a02f808616182ca05b84f200d8afa78d80962a18a5a85787c201e801a0059e1e39c8baa2a783060c8a05a2d68ef68c0a63223c80fa40b924e495925a175926d23ccef22748d190b2c6e604a8afa78d870a02f8a86857808616187c2963801a2a785220b2a2362d785223bd87ee1b980391f1c6e619242ff161848613c85da904816d02fc6e61c2a15e0ad80be0bf42cb05b85868ffa411086c31a2db40bf02fa57a00986e600c870a85782b60c9995601340bf00986e600c870a85782b60c9804e04a9e1e39c82ca02f8a520098a922c79ff2058858502fc70a1b9a15e787897a98880261c283221b9a15e7878b9e2a78a8600c821a02f42cb00980321f19f120c982c902fc0261b9803204a870a85782b67878e722ce8a865c9809602f88f29148daa3bd9e368da9ff289c9e7e1b9902e00e926502fc0262a480be7c49e8201348f31c286e68579e1e3c88da9209d34a2099615236c8f25a748d7888898d21acad638e46a71599e8d06ec6a621a84a606e486b6a1849270b483b009a6ee3308bb2320905d1ecc0361778cca161470720e9c49152dc4a1529dd91bfccae58b46eb253952115ecc16191453732b982d137c07a9c8441b37f8e0622543df194881284e9161083c192161403300c916906ac416103a1aa8bb816d011c57a56a816d00ccbba10380460088b96106803206a820e8e696961bf420f06a80322ee840e2e5841a3cb8dde85741ab06a8032103841a08388c68578bba2e59faa3a2420f00d816e105840e99595a906ac03206a820e105841a1f6803605b840e10491821079c326f78746a3691c9083c41610687da00d816e1039c12107918106ac03605b8416103841a06a820e7048536995a5e1083c1aa00c841610687da10387b21c141ab00c8416103841a72e9bf61ba9cbd00cc03200d816e2ec84161038b9606a8cc256a85860a2a90246f41ab7ea91bd00cd10a083917a0f7803246881aa21991c600d816e2ec84161038b964708cc23be95aa231a82506ac0324689c2246e910a00d816e105840e10681a9083c0324689c2246e910a00d816e105840e10687be06ad15e275886a05ca3ba6c0403300c84de46e884e2b94033163910a00f803245e820e06a88d600d816e2ec8b964708cc232b9b75235d10a45e83df0f7a5aa44e44df00d816e137886b442803605b841645789d605c9aed216cb868df47d700984168ae47bb53780065c6474f8e8843e02285291d2c4766b69add1cfce629e346cf96a9faa5f186af00194fd1a8e3ea842a88211143170098ea64778b362b18c21063c28a16140db005832296b82ee5c49599009c02647e404374288b675a40270098316286a03e3c5a8d1009c0261a891ea450800644d402700d8026010818e2e480da00d8bae2e48cc5036c44603646a31a8916e00d83162eb8ba22e48f2e7ea8cce25580da446a14e46540db05b8bae010858690480da145452b14a8583160816d1a8c0260108191158c5623fd46470eb83ed161c5868f0816d138c6b61c9886e1b3a63629a419b1239c9105bd70253580065bb9fdaa5194d600196ee5c092c20cb8a265bca17aa408aa62c0874a05b8a1a56396fa3c6a96a80189225c293ea5b48e468c1416f5c094d600196ee066874a85e8b020cb96f22a98942289a946))) (q (q (ReplayFast.packedGroup 6 0x23ee2e6301a4f20d8439f10380363ca8b36829a17a1d7a94223488de29e8a7e2a08a869248a46218884a17e85ea310839e3a98eae39788f90e7e9421038bfe1118752006801e3aa839e7b088f9291cb3600d8f2a1a281da8c988c2536a609290ca7e2a68a9611b49fb211a022a169eb9276c3560fe49d77b28d69151dd1247c85466ed9db228f9dd5138cc9a086402700984e120bc02620b445f009845d274c02657841fb00981f907dc02607d49b3009959d269c02656f477f009877d267c026543497b00993cd257c0264c7495b0098db9255c0264174453009845124dc026368491f009a0550b5c0260b5490b009a7c923ec0269ab48f3009a1a123ac026a3e48a3009a84d0fcc0260fc485f009a5d91e8c02642e4797009a1451e1c026267477b0098cf51dac02642d4753009a13114dc02680944df009a0c90dcc02682d42f70099e610b2c02632d421b0098bbd013c02601341db0bd821a19f81da34582ca00483728299faa1d78b363ca8a7a319828a0a384dea229dc9137cc661379aa234b9a91137cc6668b803614d9dce3489dc60e684dd14dcd2e76d894e5da8ce233998a9137c3926c582c2137437300d8cca0dc44771de96b90dcc4760bd803605b8372633447711d82f6086867e0768d1600d816ea40828e14d8cae6a587370d59d6914dd79e62896ae0389a9911dc04a11d947114cd46231393d5137c03605b9bb24aa853111dc03605b8cae0bd804a33283723cb9476776437332b8c66a229dc50bde31a3cb98d2086867e076a31a3ca8f2e00d816e3328d166338cae7748ce25e141db0048a1aa4081da286875ea4098ce00d816e01282ca286a9021d7a7863198cca32b9dc652d8c690b2c2ca286a90255342cb53082f6555821a19f804a34583727ea875e31982ca0a394ee33892ca6aa4373086867e34594c20bd955601280361fb8cca11da9023cb828e5398ce27829ab23be8372038954111dcd1631982ca77d8ce253b42f78c68f2e553421b01288de23290523bd821a0bd84de11d96be00d816e19688ea60e879652044df2378f2a41498e60bd88de3ca8ef641488ca01285350bdc8ca1fc88de3ca8ef6414804a00d82f605b421b23288de3ca9052004832e012873608684de557421b00d9d867d687520868c06111a506006a81a14a421b00d816e086a4111d4c03605ba3d68b9a81a56a44df00d816e01280120cb90522378f2a1cd875238494c61968cae1da80921118b862ff8bf2137847e97d84811dac8de3ca8012012803605b991e0218a411d4c0361cb9e8e00d816e531865a74447370c194c6540938a1e8932d0bde5f643988461cd875251f90020f482f51d4c75250e909e50347530f495b63a195f11cdd48624294163a1943d14dc03605b947e60d8df614d997e0f4986a213963914dc7be8ca44771fc803605b8e46a1890c67fda20a3b1942e33883d21ef95dd0f6ddd20bfcd36771404b96a803633282fe01290525aa42ff00482fe95f92e664b971695f867e012834600d816e08896ae32b9a9676c8f5a59e965a55e9dc620c8c6686d803605b8cae76788c657e9dd90bfc04a71b96a9086c03605b872e94a9d861d295a906ecd5e76f404b00d83da0128ad60b18362086867e86184768818f6629a8c49012c3da086867e0128ef606ea7b24b98aca50da64e31985b106ed99a06e803601283da086867e1118bfe4b98ffe0bf85367598d4612b9a7d14ddc7e3519c810bfc2fe13584a672442ff6a4821312a9a3906ec03681e8bf25c48445012c3da086867e00d804a5c481ba54da5163d941bb0f682fe06e821269c84c640e421306e82fe0f684d61309a1906ec2fe08681ba23183da0128362881971219f803605b84461c482122ff876a2b2a0a61d484d612a9a326919a3e1cd85351d4c76a71d84ae69f9a7669b874614d42ff0f682fe4829c910bfc21a19f87520bf84751d4c3da4b942131c4a8663ff41bb01297120f6821a19f803606e84462fc9dce00d821a19f804a0f681ba7a397121118bf2955a889012c3da086867e00d816e04f81ba231875240e841e0129d6612f9a91012c03604f95ee0f68362086867e00da702955a0ce8558c9601286ce5ea8cca8de9ba25728212687475395f8c650f6c21a19f80360f687522aa87865ada4aa1f4c7d213093791f4dbde12a9c191e1caaa00d8cca5ad8f267daa4aa066dd660669c391d4c21a0f688c609d81120a3803605b8aca71ba0a696d8c661d49dc61bf8c666dc83ae766475371b8112a2246df77a9ca612a9d810f6d77608641bb06e95366f6431b70e8cde74142cb313953d086c03605b88de23282ca04f97121118b8a2ff8bf20c683da1b7821a1d287527419c6212a88e9137dcf21379d291d4d12e1d49caa1339c811d4c52e716474b00d99d1086c03608685291b7d1fe00d816e0a1852a6a786121b784ce1269caa34a9cad1b7dd0612a9c61175ceda34344df12a9c710f6c02613782ca00d813e5c484462fc831a47f8bfe10388ca) (ReplayFast.packedGroup 6 0x2b08b661ab97c619294fd1b3dfaa1d38c6514fc13e038853e7ea86ce1d395ee049828e1d788da759474f2cd8f9514fc13e0388b4620b858635d853e05486860a385e6770453f0388b46161813e14f8f2e71b88d2196c5de1a2453f0388b46161813e00c95ee14f8112043868a17689b21f4956d14fcb425089d6a6e6807a4f483060048115120c12602da8b28d5848104fc0e22d1858a1ab813e237839b3ca882d04fd7c67ea882d038c74e038813e0e6882e162439b0319ef632d8ca236e854504fc74e2cd813e2ce8ca278d8cf504fc0e21ab865a0e69b0604f99e90e6c53e0e69ce669784be599465b7009ad6196839a599413f12f8356599a5aa4ef40e31d380e22cd8d4a3e285de1a18e1a04f4f8b9b38f89352c0e27ea874e1ab8d4a38685de9b397c5386c6861a29f460764d4b2cd8cf63e4868604fcf2a35240e304f874e0388f9a3f7a9724db864a23485de386868a3d9910e0764fdf36e93d23d98cf2176a4a13e6c0e204f93be52c864a8e68306a5c40e304f874e05486861788296287882e2d080e23e2c6ae59940e31ab941a5ee80e26a5413f1d3813e1ab8f8a1a196663e4c5da3d94f8b1d3804a1a285da04f992e3d9956d1d3c74e04f85861b3882d1d3c74e3e2858620b8b367ea8f9257b8f9779f8ac282981513e4cf8a161882e7ea8d367da91d13e2cdba3d6e972507474f1d385753cfc03a53e4d5f00da54a35785891eecf3e4b18f5a4ff804a1ee4f5b3cf92c61ab971a076a05251e95a13cfd4de1ee864a0fa93fe8168b0264883d65684eff3c5a2110d7c4f20d748d72878ac204488d5149ced6149402738180250f7cefe0f743173c8831504ac6e604a4f279038045192cf2a1924a4b1698a493c6c0729b44ebf1048ebd138c4161384dcb37280353c3d96e00c4d27349803515fd8ea15f4c97325803515de2ee15d4ed7570803138be5fa00c4c2f30b8e2d114c33a1144ed31d48ead162e4121624ecb2bf9afd239c8e63b2967d14bd976660852e66d4ecb410945103ec6e603e4ec7034804d21bc70a85783060ada37521ad58a00c435f21ba8da21a835e1f64b1b21ba021236c8da6ce45436a59a5e1509a19206cb1a2064ec309d86913afc142030804d1e0c0061e095153aac00653944e330784e1377cb6e37749af0ca8e062b589ad236c6e640d88d93a8c25a05f4e9391596f53a2e2fe7864e8764e8e861319bfd3a1c4d264e4dc700186712aec0360e246cb01584210d7c6ca013435b32685150d3c35e0d38d4e0d64a6b1299c6123eca6a370872505bcaba371816d148c52223e4e7314899d91cfc5221cf46a314886a120ec52220e474f148874d396c5228ef42eb14882e905bc522579413f148813d00dc03605b4e43148a0bd30cc52230c4e1b1489121380c5223864df7148911937cc5226724197148819537ac52240a4ddf14890e1374c5224894dcf148a505372c5223724dbb148a70d36bc5229d14dab148a1c5368c52281147ef14887ed35fc5226b940c714880c535ad45e05b4d5f14899dd352c5226734d3714896b5349c5226464d1b1489b551fdc5221fd412f148812d33dc5224734ceb1489b69337c5227d84ccf148a1f9332c52293c4cc7148a92d330c522a4e4cb71489f011acc5221ac4cb3148a079328c5228f34c9f148a285325c522a064c7f1488c9d31ac5229e34c4b148a7b9310c5223284c3b148a655308c5227db485f217816d300c52293d4bbf148a2f12eec5229424baf148a5312e8c5228fd4b93148a3b12dbc5228eb4b5714890252d4c52287a4b47148a2c52d0c5228de4b3b148a3a12cbc5228b94b27148a18d2bcc5228424aef14890812b9c5227cd4aaf1489f752a5c5227814a771489e8d274c5223b042cb0b2816d15cc57205b456b15a816d10dc43605b444f148844d156c55a05b4567159816d15bc56e05b455f157816d153c54e05b4553154816d13ec4fa05b44f713d816d110c5221104447148844510fc52210f468714886851a2c5221a2450f148850d1a3c5221a3467b19e816d20bc522332419f148819d146c52214645171488515162c58a05b457f15f816d10ec43a05b457715d816d13cc4f205b4187061816d062c18a05b44ff13f816d14dc82e05b447311c8535244c9d205b48a301d808668348072018f9121ac86e30046db89e86da2e38b9e37e8c6221a40db22880da26c48cf818804d149c91e38e451365d9982149994d0e6c03605b839e05a839a24485127399c0212f84c21239a5e8fca4ce71845130e7839a700803605b891205aa4121448f2673984c2123a3f29389c61144c03605b816a8bba41232385122334a5b1ad8725244c39e00d816e05aa2ee9048c8e64681da244803605b816a0e7920e8bba4122968e9e5744a5b00d816e0e7816a8bba412987a5aa3a89571244c03605ba5aa81b994205c89110e6cf2a00d816e196816a00d816e0e7a2ee9048c8e4838b360e68ea264681da96a9571151c5460cb4a5355ca7920764a474828d91)) (q (ReplayFast.packedGroup 6 0x1c6816625e88c513bc06e230997613b857266d48c301b858315799b513bd9921038532003871e01b870613b84da16089422a28a7a230897e265a63a932497f103a71a6b3a4ce231d9aa64298fa66e99160198136132a47a93ea699230c70666044ef00d8a8e29e88c238e9992528998213b969d230c4da160a71a22e898266099ba35099ad22ed982642996a63e99ba04d849e1f3470714c806e10e800e1c48092250840e159854e15a99761c188ba06099b522eca2a28d8a7a30a905a17c9b2a93fa22a0c0418300d8a8e2a4877666a9992662990a65a8bd204d873a2cf81811c1c532003871e1418a8a29e898a265828e003806e2c3854e1598036024840e2c18a3602d804e05985ee1a445072a38a7a38e99921c199b101bc53200387121c78a8a29e850614b89962aa850629e8532003871e1c4852e2a38e3a01b99b614e999266c99767a987075aa84aa65a452f2fc8af101bc06e642450701b800e3f7990a0f3c506660406f2a28a7a01b83ce14ba6b223082862ee89950f3ca8a29e9e32265898a0a195cd01bcfde003c00e2a4806e7958a7a2a2898e28789b1003c06e0038706660406f003806e2aa998101bc75e3018cca003875e301894264c99aa66099b61598cee2f4990a65d81360e88181003c942103800e0f3997622ea5de464993266a991666d806e2f488c522ecd9a14c43cf14c863e7bc9201003c5321d78a7a2a289960038c066428dce63e999213290de003990a2a49e5618f803615c93ca0f388ba3ef99c1231d78e89d8fd1230c40e28d8a8a29e898e2628c02040885d207ca2a0cb45372c38b0628d810209e8166013453314da7c228c8a2a2a38a7a14c8c068668de63c88e3d14dc81e29e8a8a2658bf21038a3228a8af614d853314c875d207ca7a2a28cb226545378668de63898c5214d475f28a8d820cb4753199864e53847072bd8b0e00d8a7a2a2898e2c28b062a4a5d61b791da0ef85f69ba46df28788190f3d9b60f399811a7c6ae5064533024a48d0edc07a01343931799f8106cc03620b83923e588de91180363228c8e349875e8248b4a07681b229e8a7e2f289fd0e4c8c600d882e34d83b67ea8b363e5a17e8168c5a23788c20768392474881e9db870634b869e3338bf629485320faa8910e4c03620b8f9623188de23081da34d9faa2cda17e316a05a30e8bfe2aa8cce1d4a0362cb8392a5c8e0d0e4e9724e2a92227e83910edc03625f83b633788c63678bfe47480ba20b89ca7ea81da06ca76e55287061b789fb34b9b1d0edc03620b8b3625f80ba2348c823218036322882e2728b5e076999606c8a7e0ed89fd25fcf9623748c700d95ce3cf803620b8ae21d747d31359a151f1ce9e20b46ff1b9a15e7cb87091b7cd0e333448375a853a6c140bb00d80ba36e439b3c781d90bcc532771421300d8f2a38640e3291911e03840bb02e8a0219f88c60bc839a0848f2a4d18a0a62e439b082a3160f28b1686c421339f867e00d8f2e32b82110bccf2e0bc962a0f5954d0bccf2a19f80360bc8cae4d142f33cb8f2a19f821300d95ce9db882e6c640e36a4821269c40bb00d839a00d87d2103839e5a080e202e852203695d61118bf212082f218ec4e677142f300d867e32b95520bc86fd139dd6a12a9c9502ec7d20e7803619f80ba32b82aa55483ea4d140bb120968244a867ea0280b9045c51a2e28baa1a840bb1f49682038803629d848219f88c601f8cca300812604580b202b80ba2e18b8a2e38c061b7897e3c78f2e3468a120cb8e1234284e618e8aa214689fa38740e300d8e5a2d18cb20e78f2e03887c65578cae1be47db2a48a8a28d8ec51f4cf2e5aa867e00d87d25738f411f4c03612087da3cb8c6a16c87d233a8d7531ae6663d947db12088c600d85864228eea40c8f2a3cb8c6a5a08f66331a6661f6a31e40783ae12a84c258e8cae6fa4c6b3cb8036120867e5aa8f6604989821f4901d1f6cfea6dd44832318f963ca8f2e31a85ee17c85da19f8036400858629d9112120a34695583ca55c8e1a1beddc646b9a95120c03612087ee32b86faa229b15120c58600d8482111809268383621d3448300d858629d8d1a2e184821d3a9721f680925e247db1f6a5e23fda3ca6c5500319f8fff573803531ac5f2176867e00d8c6a00d8c0257390663fdd5ce9db9b1a3479b1d3f8d09a97f807e1614fdf2ff8f9b0248445120caca120a7b288192e67114f970e680353e2cf8a00d48c300d882e230a0ad3e4c0363c78f8b07695cd3cfd92a0764e1b1bf8cae8b482a936ecf1e0768689230cdba2304c8b20b8c8a4d38bf63674dbb20b8cce17e8bf69e48d0d352c68a00d4cf7140954e0f593e1143cc421f2850d31ad5ce1614b3b67b84a66b849b3573990a437a9211c1c7066bd474f20b95cea4882aa6c6450f3108c6a7c7850d192c6ae5ef453f5418efa542413f5049b19038c0e22d1813e14f86ce192874e2ef828e3cb868a1ec88d11d3e902a348ef63c586ae3cf464b14f80e29998c66) (ReplayFast.packedGroup 6 0x27c82760b642f33cf81b25aaa31a319804a2bf8b620a382db053818f1db92c904ac12a9d9414f3a084766a4412b237886635240e39818036038913e39d409f13788de0638a7e2b28ab2027a76606c812a038858600d8022219814e2d895ce3688afa8f88282969a9724529422379886d053c28a1a2412b0388586981a0520088ee29ca8afe3998b62376828a04aa3ea8b240e398180362e48eee2198de9027c18e2aca60600d80220278ee29ca8e6637686a2053409f008818e2b082da0bc8ab2243832e0278036332802219f820692e84465aa809203842f300d8cca0638aca2b081b20088b2ea5c82aa0bc418f06ca60600d80228e68b5e2d984aa0818afe2198ee22e48cc2161809e28684424528dda1a8409f00d84aa2198689008cac6008818e02782f600d845e1a242f7063809e0bd8691121d40a49742f70278f16a558ee5027c18e87d80223c58dfe2b182f613585069da8af62bf8b022cca06a3bf809e3698dc2435877a14c8d961c784fa38f8d0646d852a1fa808a5ce81921219fd6a028d0114cc58a011814a8749e161c844fb4628dfe38f8d0646d852a5ce8591027e76a2bf8efe3c5a06a2cc8af613585060bd818e87d8dfe2b18c2e0278c067aa8536328a68235a861279c85327f493527b6940a19584f914de7c238f453318489ea05593ed13eda5e13e9af9121c8924fe8819027c4d6141a76a2bf8efe2cc8ac63c58c2e81a82f6063a1f61628046083814a1d6a332785965287486123c99e728789f7e7f484860278bea7b6409f6848536027853259c453714d867652f45371ab8f069f645339f686f63519d0513edd0a7419b622719cfd135c4d69da44e36978a6a73944d72bf8a663bf42f73c58dfe2b180367ea82f690888390bdcf1600d9fbe0088ac61178dde06395ce14a418f13e8b7e3cf8ac63c584fa37f82f6a3fa31a9da8afe0638e3d0bdcac63c59faa51a84fa0bd84d6011a76a2bfa06a1848efd135cf160bda1f60088c060b584e218484d5138e1f63018f160bd8ac67ea946a13e802214a84e236990d613544e39a0a1f50bdc2f63c596a50bddfba2b18f167ea946a13ea1f60088dfe14c93f281688922c0a77e452885a38f8e7a138804636582f514cd3ba50044fb3c58ac613e9faa51a45072cd8f0913ecf16a348f1637f8ac60a28a1e286a76a2bf8efe3b9914a2168e3e39e84e28538585135e9563bf420f3268c82011418f3c5a06a3bf9eda80c8a3a2e280461848f25008c032105840e3c58ac636f802251a8045008c03236f84161038f162b180222d9946a063402300c8dbe2b18f16105840e008803e51a820d10ec43a00d84d61d344ef391a00e7f1a861137cf123958b3606c8ead135dfaa48e44ab23480ba232443b48c8006485443302b804d0f0c006499430b0858eba0c29faa39b430b0858f024c9421751381b20c280363bd82169648ea65db92662cda54a48e93161e283d241a928a405a0a62798a861ef83c1085cef63a980320c284322cd8eae397926636d8ac624d891e38f821630a81260e78f6649244330c28ef67ea92f248e84322cd930695290064c544333bd976e0c2923a0f4a0064a2430b96a944d0b2c5f21a441672078af60b2816615a8a2a0039eae29e8b5e20b8e9a36042cb05980922aa818328a8a369ec8301059ca2a28d8166060816628a800e7ab82ca1c58d810b2ca2a0039eae2bd8d822c281663658eae3018a323c88de5060c0921c48309059d9b62c18a2a0039eae12a840e2c38a362a28a8e2a48a7a0609ea60b299aa10c8fe2891956a05984dd10ce66a63e800e8228a8e29e8e3a66c894e62742cb7a999760b284ee0038431060c4d612a843a642854e28a800e7ab9976060813665a98fa66a84fa424999113ec00e25399b228e99b910ec4d610e8a8e2a4877628a800e7ab996a66299922cb873a66a99be63e86f260697a2253852e66c44d710ea66a13e8c02141443b135843a3018cca13ec0362a38a921dd9992662996a13e873a2cf44fb530952a1e3951113bd0de00da5d628b9381135e5d62a38a921dd996a66299921ce90de50a44ab13b800e6649e3266c84aa2a38a7a1598b2e38e96a912ac4d612a98fa426996913bca2a0039eae7098d8110eca2a0039eae1d742cb66d853a642409f9b8975e4ca400f9fd8706003998101bd2ea61f400f14c800e1c4806e0b284ee6648caa10e840e28c853613384ca12699b265a8c2a08698fa92a809e13e9059027cc2a933a4aa187809d14dc06e00d969a22d99910b2d9921c199822c28532003871201b871e2bd8eb215785721038a320b2870602485822a38a921dd997600d8af614da71a31488ba23989829ad453700d8a8a2a38a7a265898a38e85365288815160cb0a14c800e01b871e2bd8eb21038a320b28a8e29e8c2a23144ef01b84ee160997513bc706660999214c800e1c48a8e13b806e1c78092250840e29e99b615c88c2231ce3a66c84ce5aa48c31368a8e2a487760278b0e2c18a369c68c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x7679db21ba9dc62fc857e0b98afe04aa3620dc87fd026c26e6c69cd204d858609f9dbe09d9a9666d851a250894a2549db2771809a30291b628e84467259dd244987cd146c26e6c69cd204d858609d9a96014827e08899b616b851a26491b6725873602980ea3d28f6205f861b05c8685146c26e161827e14645af54e800605c986d15ac4ca75a438f300838d151c4ce75a451b3349ea9117c49a75a438f37c80450d4c08e0674343250894e2459db1085c49e1349c96a049dc505cc15e04fc03677680120768172085926e573813d05cc012076803657380366c681720d0824a6a58df6553434316180366c686627428342178822a6dd434300481da3524317001925e0f982e50c0c65e53a418f0c0a2a105bc0d63598ffe05441671118cb2024872a1ad8115007c0220078ea61439ba5007c58614a81522b186862fc844632c8c020458b1a85d816e007801605995d679f83428b6a14d05bcb4e8d885f60a5411732c872a2fc811608486b288e8bf2111801a15181168538b9a1468cb21ca82121ac8c262b18bf2063816630087561179b0aa5c88ae51141171518cb205b8bf21118a76300840e2b385ae1a1832e0458e0645f83169748a9a0ce86de31d43170c584de6f991f20e39dd5045c01a04586a20638d6e0c5801a04589421b995d66f990fe0d4856916bc0ba81f8e3637e86a115adbb6775890276c454732c816e29d8545155c8f2968443301d814210c454b0a08151150c0b6928453f16b83ae22c95ad14ec0623a2450f14193e513bc0564af44d719e8ab907bce06074861a07b87a292644437409106743441f2e58bb232f84f90f3c08e308430b4c880061fe40c7054803b00d801207680c6057a39a00e8ac67ea81b257383ce162854a161830a10784aa15585de3ad8b263489d49107c012076803a7ea83ce0c2803657381b2161858a057a39a031803612aa58e10785de4759956145441f1c2a75a1bb430b00d95ce06c8b420578036152830a1ed853d00ec03a06c815e1358ea500ec41e0048039107c0c600d844200d84ee00481da5aa841e9db9ad513bc1b213580360318c9e057a15e1c280864a444d7057a39a03180323788de62e78399113c15e23743cf031844200d42f72cd82f50e6cb363b440c705780360e680c60f380925a582ae2d1a96e0c143cf00483ce0e68c0600d8cb603181da0cb95ce9db91f10f3c39a30191010e6c1b20e6403b5fc97ee3be803a540430b0c292f50e6c0120768036573858a161868a17784a90d3c0123e2431b2878915084cb8e2e78c61060e1622c1a1b9058ce722e48589057c0361b481820e68dd202e88ca06c80ba162818200d8cca2e28b860e78c020e686d23258162055870e00382122e28c96057816200d850e1f28b1e219a65d084c0ba0048b4e78f8539060cf2e1b481b202e8182162803615088ca1d2a66e0c6856a5aa41830e680ba23286d2084834e0e1a6b206043873269edd060c0ba060935200d81b20e1843a58283620848bf236b94ba9ec8f2a1b4834e31088ca27f9eaa2b2850e2d3898e625934632b84d50e1c3ce6a7418300d86d20d38c420848bf202e88ca0558b5604b884e97a893a11381822d3850d0d3c21202e88ca00d834e1b4860e4d481b26a78bf20e1843a0f3c35657a99e90e1cf9a0d8434f9ac86d1084c21202e88ca1fc86d213680363bd91fe0d388661838856218884a0e193521d28b8a37343874a892724ad929e0e1933e7f0434f0e786d202e80362eba51221388520d39352055a5ea3258b8a111434f4ac92724ad929600d8ef613b9249084cf2e4448211060c182480421302e86f61b488ca1c182921808dca06c80360d38b4e1438a922c383ce643a7b20ef82111c1c03604b88462bb46f71b4839a9ac45971bd8d5216546f776e8d4e74043db0f69d091bcdd6a1339dc51b4c0ba06c8f9214a46af030a66119dc35610e465716e86e9190c0a6253805a03b86425f68f45004cf1e004459300b830e78a438316483824e745934fd94990dcc3723bc45839ad8b5a2b1945115fcb5a2b1931115cc50600e456b1f48e85157c14a2ab453b342834d14dc156050857d14ccfc63dfa489141c5060018531141dfaa14145335099881141c37a54c8f0255844fb103841601144df24180061fb44d720b9dbd07ec1fa985804d120c1a606b4477146867a147445f2fc8446024a1490e3ca3e49e853a76c42f73ab8e6231f42f34a092490b6c3220ef85f686242070e381f20ef418f4228dce038414f178858504acafa32940971e080965a740e375a80e214e9cbd038c4826ba409f40f9a51012cd5677640131b4801235288dd004c09e2a08e0a8148036008a31a3cf804a004867e7d1a0922d98c6606c8cc20a380e2053818e5aa40e37618dda39d8c06161409f0278b8604a8f3e19f820611e81b28c680223198b8a03882da30185860a085b25aa42db9e4809e2e1812a3cf867e06ca31a0088c660128b8a81496aa0bc8ee2344a3262868afa2d98a7e) (ReplayFast.packedGroup 6 0x19e867e17a8446024801e389824d016c09a0a080f678c86fa02682826a580f604f805a1a99db104fc09a0a29dbe0a09a9603d9e32771895215981720259b76028822203b8f467b28686163840277085f272540f704f9c3e02682826a59d6a015828a76f80966dd80a212f8bb63d28fa61b09dd605c82221a180f6174818613b83fe1b29dc676c86e615f8e2610a88d904fc09a75a82826a59c3e015828a76f80966dd80a212f8bb63d18f6e088858e04f9cd204e81c606f89c20eb9dd217e9d9d04fc09a75a82826a59c3e015828a76f80966dd80a212f8bb63d19eca2e985da774a47672540f705c809a1a19c3e0259b760a09a96028828a76f822204fa8d28c69db2319894a77184c69f4409f3509dbd026c09a0f69d0a0599c96117809e6a59d0a0269dd23509dbe0a1858a03d8529027c0966dd809e742809a77485b61278d3e776815e0c08ab9059c09e0259b76742809a77485b666d8c2a11f911692a91b600a8b8a6a59c3e011851612d8ab9027c09a7749d0a13e80966dd809e70f80461628d4234f83da76f9dda0a1815e6a584b60599c961809d9e22c83ae55d90ae33f8785059c09e70f858a0269dd27428d4276f82866a5805608885ad027c096742809a0279c9618c845e03dc0966dd9d0a0269dd216da4767b28fe60f681626c680f630080427bf41632ee855903dc0960a4409f02780f66c680966dd9d0a0269dd216d822266d8d4234f83da76f9dda4448bf28228ace3898e2225089827539a9605981ba99040f774280f682286f103dc09e28780960a6409f02683da022809a7749d0a13e99b64448bf230a8bba31880360618ace0278e2275387a2350896276f409f7768956072409b74284fa66d809a7258c3603d809e46d91122fc860a1878a3a14a9d9e2b3808a2ee9c0a00d81860938e220589d6a75384ca1e890d26a5424f77682d6072c39a14341632b399b63898e2275a9d4e22a877e00984524d0409f77180f60269c96742816214a835203d809a72581620259b76734813a742859a0889a96028809e1879d9e22c83ae06f8f7a3e789da75a409f74280f60269c960589cd26a580960a781ca14a808a216809e0c69db1027dd0a6a580961349b760288222016894e03b809e3d241cb13480966dd80a204e859a08889ba28581c67ac8f7676c8f4e0168e15058cc361829e76394a4aa9a140f70269c9630d9d0a13e80966dd8046162820e182814a41e8a96062851e00d855603d853e9f3887676740f70269c960119e760259781026dd0a0259b7603d81620269c3e01181ca3fb805601c9a9675f9db1072c8be22c9dda7b89d9d026c1620259b7674285a6088809a6a58292127855a734907e3f9804219c409b03d8bf205884fa02599b69f08a3a2ca81022618e6a0a6809a2178e2606d82ba0ab8729058c0f67428162127848a6a58c0270f416303d9d0a0259b760729a963008046162820e0588ba20a1a176184809a767815e22c83ae55d41cb03d80966dd80aa08880d60a782921dc9db201681ca1cd80e5072c0f602580d60a48c1e6dd9d0a16980aa0888f463db90222ee804608381622e887ae1849d9e22c83ae21081ca3ae89ba34241bb3d28f563d88ff237189a103dc0966dd9d0a16980aa771824e3f18f7e088827a734813a07189ba1288c160fb852a011808a7b28fe63d58fba3f3864676781ba0a19a963569dda3b6827e19c84ea0f88c6e03d8d0a2e1834109fc2866a59d0a77184a208886420dc41bb06e9d0909edd0a771827a6a5827e0d4c28606e427f74280966dd824e3f18f7e16980aa0889b1a04c8a4a06f89ba0eb9d9e1848d163b68d5a776427b0358c9a74280966dd824e3ee8fa60a4814a09e88b276786121458e522039c3d09ec14a0259b760939eca3f984a2169822219c86420d49db1025c2220259d0a09f827a09c9a9614a8406146896618586262d589de79d8c0e7719d9e72584d222c80a6168922d146c27e09e9a9609c9b1a014809614a858a742822266d9dd20f6851a72585af1cd8465146c60646d446712780a616a8fb5101c27e025827214a9d0a776840634f9dd1101ddda1858d5a771427f76f80967428d42774809a057827e0018096742979275a9c96126969909fc096026815e0109529026ddbe7428d62776409709f9dbe0259dda8c6a8d2319809904fddda76f851a2fb809b3559dc5025c13e70f809a178827e76f82766a5822202580ba771868613184ee0299c965e49dc1025c13e70f809a09d9a9609b9b1a014827e76f8222a049c960298492101803615f894236c8f463d29eca3e984227868b6a2f784667758732389809675a457f3198e2675a9dd62eda4ea1b0451b42fa31a24344071788ae61a1a90299b413f02685e209b9b1a09f9dbe09d9a967a9854e7258ae60298b9a04f837329d9db104fc736014822225280ea3d2903ea4988fe7718bda3b79dd61a18e2604f409b09b9b1a09f82766a58222161840e026858e19e85fe17b840607985f629d9c96)) (q (ReplayFast.packedGroup 6 0x249a9600b809a1549cd26dd9f4e34c9dc63f48f3a3ea807670f801e66d8d3a77680c630aa4ce97fa2ae0ca898625d90d276c9f669638f19031db7672580bb425a475026c02e00795cd024c02e6dd9c3e00795ce1549cd204e85c27d38fd23f58faa3df880e77180920ff9db21dc9dbe270823d017c01e3ff405b19d9d6900bdb7670f9b1a162858600b805a6a581720078692028822604c858e17785da767805e725405b162805a1619c3e00789822de81263e0a666084817272583462ef869202a85ce30684f217788ee76786e2751874611a8fc24049d6a23d848e1ea405b70f9dc646a8586162805a1768172025c01e1a4405b70f9dc62f39b1a018858a0079c9691d9b963ee86e63e980c681d404b2469bb500bccd6770802e6a59b766c69dbe08c81322de80ce725402f6dd9dbe2709b1a08c81323358d32771802e6dd9b1a76f82320079db24cc9e424ce402f76f8bee0249b7666d824e72585da445401f0129a960259b7600b9dc60169b1a0079c3e0188132088809a0db880d026c04a6a580ca1868099012c09a0a39dbe03b802e771805a00785860259b766c68132088813e725824e77480ba012839102ec09a016801e16182220259b766c6813203b828e76f813e725824e77485e600b9dc670f817a345804b012809a016801e16185e603b80966dd80ba3b6868676785c6135417b2e78b862f3841604c82221de8c3200d853a059c0065a6413f026828e00b81c903bc02e771801e46a9c3d00bc01e70f813e6a5802e024c4be75a402f03b802e2e1809a0249c9611e8096016801e1618b8a11f802a11da0ee380803604f9a962fb9db22f09b1a70f9b7604c82220ff853a3ec8f560e583d2484409304f9a9603b802e2fa9dd60079c3e0248fa61b09d69024c0966dd805a6c6801e70f813e6a584923d2809104fc0ee0079c3e0259b760169b1a04c809a088828e1509dbe725813e0339dd104fc0966dd809a03b854272580aa0a3802e0169b1a0079c3e0188586088885a3ad89ba04f85c676785d6793a8d2319413f04c81c63dc8f6205f80121a140ef0169b1a0079c3e16180966dd8132026822217985da7749c960329a960a39dbe033d09609340cb0259b76016801e161809a1769c9602a85de76785e6774858e70f9b1a04c8222017c49214ca48500bd9b64459c960079c3e425809a0179a960a39dbe66d9116725805a00785860259b766c68132088824e00b9dd1017c0966dd99b64459c960079c3e0169b1a124805e774a4763f18f56024c736484405f007805a161802f3ad802242c401f66d80ca00791b605e401f032801e00b805a6c681ba6a580520259b7602881666ed8092017822277180ce04f9c9692e844611287321b99d6a063834203b418f04c8f463d28f523db8f6240481c205d83d21ea40cf0259b7606e9a96017805a6c68c0a76c894e9908f4a40fa925032c02e0169b1a06e9a9601480966dd80a20599bb6024805e04c809a088858e19e81c61118a763dd8bf276c8f4e771894e03b402f06e9a960599bb6024805e0169b1a02680966dd89ba00b9dd2007867a111843e2cb8a762f08bf21c49dd675a9db27719d460d588e2304840a35c92123368b81007c17a774805e02680966dd9ea60079cd277185c24339dda02e838900bc1666ed8092103809a66d827a2168d16452813e7259ea6007a48230d8cfa99a844a00b80ca0338b721c4833e3b68e320e69e7a2b2818d09ec1ba6a581666ed80920169b1a02680966dd822219e85e617c8a761119cd27259db22fc865677141bb01780966dd805a6c6813202682220a39dbe06e9c960939dd209f827a26e829673482d619e85fa3009d9e15e9dc50b5c1ba05e429733b85e62e19e7109fc2220259b760169b1a04c805e026828e76f81ba725824e774858e16e85c67349d9e1538b6e30c88521a1427b0259b7606e9c9602a805e0169b1a04c809a08881c63dd8f723ce8fce1188b763059dc62fc8c0233b84ea734424f02a85ce6fe41bb026828e7a9801e072416702681667a9801e06e828e072db2a77041bb0179a960b0805a6c683a20d283624d9416701780966dd805a6c68132026822272580aa0599dbe0a39a960e8834a05c92123d19eca3dba476774817a16385fa11681be20294bd05ec13e7254167725805a0258a020a580966dd805a6c6813202682220e8813e19e8c0229d9dc605e9db104fc172017809a0259b761a1838a1539071017c0966dd805a6c68132026822204f9a960599cd206e867a0729bb601783a205d8f5e3f28f6e7d39dd26ca9c9602a85ba07181be26e83aa26a41cb02681ba19e80360599cd204f9a960259b76072a7c200787127259d6a16e97521e9878e501972e4fe9779072c09a04f9a960a39dbe7718d327749b2a13941bb026813e6a5828e3009dc605c868677085f21394167026813e6a5854e7a98c0218e413f026813e7349ea603d413f46b9dc6136801e03dd126725401f2fc840e016809a66d8c2a4459112) (ReplayFast.packedGroup 6 0xcc1720028032153801e054403300c9cd100bc002002801e4a9800600b403300c9a9605c8002002801e05485666c6824a0bc4033000800a103801e01f817200c81526c680526dd822a4a08049014c16652f924a0f983961a485f6257404b04d800a7d3822a3f58f6a00bc176019a44276c4003007804a0148172054802e6dd800a1539cd27d38fd63da80326c6813208a8056000940a05d4057012805205c801e00b9b7600280326c6822a054854e73485c27d38fd63df813206f83aa0c59321014c04a002805a014854e7344053002804a00b9b76015805a6a59b1a0148226028801e04e85c27d395863f48fd626e89c23d38f6a3df9dbe26881be28889420f480e9016c01e05c8151015c01e159805e054404b75a800a012808a742802e335801e66d84ce132849a7719a967258162375a4ce30aa5fe92a86362b4832a25a87662a8404b742800a103801e14a804a6a59d6a133849a7719c969f08c0202d8dd69338c2a0c3a4aa0ca86be244404b15a9d0900bc00a00b9a960128056742821614a405700b9a960159f4a03d405700b86f9012c01e15a9d0a78c816e159402f002801e02b807e047802e00c9d0a1519dc6260800a00b80327428546771800a007807e98a80ae0478ad225aa7f900cc172152856500bc00a00799b601280326c6800a00b804a0078172054854e734813676f807e02b811e72596e63f58f6a1399dc625d9db20198ea1012c01e01fa62a02b811e2b499b6742852a1f5831e012845e725404b1818ecd00bc01e002807e02b811e2609dc600b8546742402f002801e66d802e00cc5ee3cd892e92c402f002801e02b807e047898218e400b70f802e00280320129a9602b8056162858605c85e202540572af91aa771404b13184b6124804900cc032162804674284fa00b801e016805672586ae01884323af9a9602188a209789e210e40631aba342068a3927e74057015806a0189a9501ac0321629d0a0029c3e9c19f3202a406300c802e1628536007a331016c05600c858a011800a00b9c3e33586061839c96767805a3ee8fa60ff9db21dc83d9016dd0a30686aa75a405700b803216280467429c3e007805a76c8072015860672587f66a5825e119834a1579bb5015dc3e007802e162805a76c80720119d0a31281969989fce2bb8b523749c962289a96097846500cc05618680326a580360189b1a015801e092830a4c880220f0406301580326a5800a00b9c3e007861a02a85523e89cd22759c967d28d8a1ab9dc60189d6a00d9a96284992e0d59442001937d018c01e253a38e76c405770f80326a58056002802e007858e17b85e2725858692181423ee8fa602a80ba016c08e2d4403305c802e02b800a00c9dc62af814e3b0403300b817200780321a385e21618142390403370f8bce00b9d6a00c817200784263e8869217b85e272589d6734400b00b9c3e75a800a12c84c2123804b7429dc67d29c95002c02e0169a9675a803202b9c3e00780626ed8e2e01a800a788804aa01842e7758be276c897690980820468a4e1f580930c78369012c05a6a5802ea049c960559c3e6ed806a00c9dbe335801e3e88fae7b28f863e785ca767860e0f19b9a99c804a10c9b1a09683a2492404b0ea801e0ee9bb60a982be0b787c200183a204b83fa6c682661549d09002dc3e0189bb601a805a6a58cd6770804605c801e0028fa20548049018dd6a00b805a6a580ae70f801e01e8092771809a3e880620118172047815225d8bd5018c05a6a5807a00b803202ba8121f59c960a982b6751873a0279d0a1d08fba0188ffa934409f05c85e23b0409b0249dc60169a9600b9d6a76f9c3e7b2800aa049c961729d9e1838d4274281723b0400b3f29eca00b801e734804605c9f4a7258152002409334c9dbd018dc3e109842e01887f66c6403302b9c3e1b988f61c080326ed807a0ad87d610c8585012dd6a70f83fe81d842276c9dc6963870225d8049016ddbe00b9c3e03580560279d0a0169e227d29c9675a8f662f18be22f79db2775809210886e623d87027c59bb5024c0a670f80564a68fb1016c09e7429dbe00b8cd60079e2201681561788c4224e80926c6825275a80d6007992e19d409376f809e7429e22016802e178801e7d29c960299c3e12480568e39db22f8894a75a835603c8f463d29eca3e985ca10b9d9e1b98b2623d405b70f802e7d29c961248056734873616fa4863f18f5602980f228380e500bc092742809e6dd8092742809a6a5823a70f84b601580a200b8046052801e01683460398f4a3e980aa0f380bb76c9d6a2f8842e1c08daa6ed405b6dd8092742809a6a5823a007805902ac80e0ff9dc61dc9db1026c092742809e00b807602480460529d0a6dd9c3e007809a72580aa1228bfa3ee8fa602e83fe2499db102ec09200782e9026c02e0248cd62ba83d9024c02e6dd9c3e00780926a5807602685527349f4e3f48faa3ce80c676f80ba7258aea97f9dc625c9d6a2f39db2130807278640c7))) (q (q (ReplayFast.packedGroup 6 0x38a804a0048002880801e0228bba2fc879606188f200384e2354803209c9f221f689a60ac403375880966a3400f8228c2a1c6818200390760a7401f01280463d986fea048c2a164801e7ca8f59007c72e1c980860688031004d19203080120078d02035829e01c804a32e8c2a287a02d01cc01e004824d007c01215b8ada1f1828a007822e26da53a2ada6263a58d7d007c56e1b3a625004c01e004856d007c0c246481ee007a16e04980b202d804a47b89822618d7a00d401f0a181ee01d80c2464816a1588146061801e98e841e02f9982334819e94e81222f9a02e3178e2a4348e2690b80221e89ce6647859e01c872e1e74123012844208f91ee083805292a807e79f81c61878a6624a862902fc01e107919201d81460618562012828607b80c205a8666193819e0168073334841e98e804a3bd800a04e8ac62bd8b022c88242048804e02fa4ca92a87a2434841e1e88e06013a62232a8e920d78d8e9cf81ba01c8ade32490da0b08f8e0e9806502fc41e47b8be606d8e2690b87a202f833618c87b9090c10202da02e125419f061828601d88f20ef8b020168139007c1ee3a78e9a012828601d919279f8cd27ea89b6048a79a384832e319801e3644147158819e1f1882e1448e9605141ef030919201281ee035866a6d882420919d025948abd090c24a70041ef2b2804a46482860448b5a01489b62cd8c4e98ea02e08f9c3a12c8241030d19207b8ada0129c1612e8cba09480c2935a4e230aa4a21c68036381802280b8fda834833a3c8813a2c38961094c4ba32e80c2935a186938424b0929d0507bd19209a826e09c81ee01489b6413a02e30a825507bc26e09a919209481ee095ccba01241ef09a8272264919210480c25e4a4d69388c2a928871a0fc8e2609aa1861048ef61bf9e7e1f1818a07b80dd094e6ba94e424f46484ba012424b1309ce5090dd5e7588946759423f7409d062519cfd08edf2223342330f580d508ac22a29d81166c582820a2822f264904e014422b1599b1504dcad604d8aa1089c58a98f8575085c92a01440d74be80d5084dfaa01f41db32b8001072d3820018069071cac226241c3278a71e0bb804d004c01215241bf004850d06ec0120e041b300484dd065c01215c418f004850501bc01201b417f004869d05ec0121b7417700488e505cc0120b9416f0048419059c012209415f00494f5055c0122c441530049169053c0121a5414b00487fd04fc012241413b004993504dc01282141330048a7104bc0121f9411b004a691045c01205440f7004869103cc01262040ef004987103ac0125ef40e70049601038c01260240db00491e1035c0124c840cf0049449032c01251640c7004943102ec01222640af004889502ac0125d440a7004889d028c4f614a409f0448051026c012192409712984ca71a408f4188dee014408300483d2160407f004931101cc01261f406b0049445016c012008805a0de9531019c01254a406300491e5017c01260f40570048055016c006008954d015c7520124053014801261b40271ad8a5a7ba8025014c00654e404b0048166530403b01d807e1624037206801300d8012076403705781b200e8036012a5aa2cd8eae9528e5e014873e0bd8d5e274858e178a80a3d991f655c405306c803a0d38585012c03a06c8036573858a1a2803a00d95ce16287b212a403b06c801200e80563ff815e0e7803614a9ba6016804a37d84aa03880522cb8522a5ca9221a282aa17a8b3a52a404b0158ffe05780366e980120e78cf60158ffe05780366e9852a004803a0e7840e1a28502036804a481405b0158ffe00d852a12a884a1a2405700d84aa196844d014ce3214b888a045404b00d8cae05c40431c2a15e0ad8306a1586d900ce3421048ebe1e1402f7c885f68d0401f8f79d061229c39000c0020078172121400b0578f31000c00a7428032000802e7059b7500bc00a0909d09000c02e0029d0a0009dd26c6852a08b98ee6dd40330979a9500bc00a30f9d09002c172002802e6a5400b002824a6c6402f00b9b760009dd21b5800a6c6825a76f402f002822a6c6400b00781520029c960009dd200b9a9600c9dbe0919b7617f8ec100cc56670f80027748ba6734801e00c9b76010870e2499db24258a61010c98225c9dc629b9db100cc0ae17f89de82e402f0009dd2007826208d9dbe6dd85fe2779739002c002774801e05c82c9000c02e76fa09e016802e76f800a6c6825a00d800200782f1002c02e76f800a159a09d00bc02e6a58032742825e012801e0109321012c032113402f05c804a02b803200b852a3358abe0f6404b00c802e0029d0a007804a72591b20bf404b6dd9cd231e80020028cd6306804a7c3402f014802e72540530028032335801e46c83d900bc00a014855a6c6803274280563ee8f620179b7608b813200b405f00c800a01f8cd600780ae93783d9015dd0a16a8c1a75a800200786aa91d9d9e6dd860e01082564b440530028032335804b30083d9) (ReplayFast.packedGroup 6 0x1d814905fdfce018417b001803625b80a905ac32603f87dd059e8ba01382ee03e8361021c3220818086059a71e0d982ee7b5883e00c41670c8820602180b202f8093024804d058cac607f81f264b9fd602483b5057c066055c03600740930b88091052c11696c40030118001051c11600c414328082d2029413f03f80fa0c8811608e413b0428239033c22203341330888c4503dc22203d40d70a880d504ac29a03541270a780d5014c052035409f02780d5048c67a035411f28680d5045c1e6035411307780d5043c1ea035410b07380d5041c186035410306280d503fc0fe03540fb04280d503ac1d203540df09d80d5033c94204740c72508c65014c10201440bf041805102cc10e014409724c8051022d31a038405f4ea80f100fca060b34037031808201f803600f87ae163808a01680ba001816666989ad00fc212031805a163803602280ce030805e02580be00d86b6163808a025837e2868cd204e8f0e2bd8afa2bf8b0201f81e22b18e06a3487e21fa803e1d8846d00fcafa16389f607581a638188fa1dd895a0c48a9a0cc89ee3358c9a0e1835a02c8526217843618f803d02ccaf616387f21d580ba0ec88063b24097286832a2b292e69ad8af63b3807e658802202593f9017c05e02c40bf00180bd033c0d60f580c705c808b017800603ba7860358036030808a01da7860ce8aca1ae9fae850a26a88a83be0bba33208081f61f5840e9d8886a3b585863a6a121022c0c200d8b0e0318aca7eba22a0bb807e381a76202290c226740c79e1807603540c30168195029c05228780d5017c05e023c21201b405f33989ba00d858e0018e7e01f8ac60088e060638d1603c80fa03a808e05c833a21c805e20aa55e66e90ea2a8a0c60dd869a290408f39180360f583d290d80d607290f20caa0ce02340770fa81c900dc07e031817208c80ce00d805203180de05c8006012864e313a6f201da6b628680ed01dc0c20318022045858e0298ac601284562bda64e722403703380c20318022045858e0298ac600d80760359e7e23581122bd9eaa012a64e22140cf03180cb00180e6020c3d2072403703780c603080062cc8122014812601f802205c83d20329aa643c906200d808237b8a1a033412701f802226f819501dc0c601d41230318b3279f8076035411720d883205740c703180df016818d031c0c603583ea01f81ca00880c2163813203781a606b8049031c05a0319e7e2cda31a3bd80c200280fa00180de6a990ee402815203a88ea07290aa01240df00180f1031e7860308052016858e001815602d818e00180c64289ff66a980f1031c18e28182d201240c300180e102fc3d203140b71a080ed02cc00603b409702986b602e402797980262c6408b0c8a8ba1f7a01201e81f5009c0261428471021cad2014407700183d603940730528171010ccae0848041011c21220b40434ba813d00fc58a2fd822500cc2924d480d5007ceaa02a40130c88239003c04a00380d619a8032004807601c801e0108e2200f8d86660999265a9e32123994d00fc07200f80d5010c0720358c6600fc03e20880e60f58065007caca01d8aea933a5fe2d6832a25a8af62cd9d6e4348009004c00e004803600c804a035866a59492e6935801d004d92e00c804a00380d619a80122a18a922a7833a753801f1389e323d9401300c804a00380d619a80120108e260118142007808a064401f0128f667d2801d011c0460354043035804a010804734083ca78c80f617a8f65010c04a050a3928e38192295808a0cb8f6630a9f4a7d99d1100cc04a0038012000803201c80460358076012866a05a804201c80d60f5803e05c4073594a16d011c00e03580660f9817200380d60048002012803201d866a05a803e010c05297f8c4e741822a066403f0c88076041a332705803e08e4033035866a00c8d027418d1e01197927434033035811603d856616c85ee17c80323479a9a08d9b7900cda9208d9b71003c012003804a0108031011cd4e69784ae718403300480020128032359404300080320a2822e1a98cf100cc2860a08595003c04a00480023bd800e010807e38a8e26388803201c8f6630a8c622fb804686182c693540477eaa57a06c818a011407378c8a3a82284e234a9a9a1279c99011d91e1bfa9721cb817d00cced601280023148c56011817a3348b5a7ea802206c818a061a60226689327c980321bf833603740332bf8ed60009c0a0589e321b1829e086821e04a862200c404786187dea0ba4d60c78f662ee885d010c07e011828601d80123bd8e2a3898e220108b5a2bd90d245140430a084fa04480fe01c8186217876aa2e80229f0804203740730a0838d011c0123bd807e38980b22a78a860a084fa008838e21782ae0ae8c721ca80dd003c00e01f40331388d5200c400f0128e2a388800e0a09e323d980462a48b0e8bd4047753833a42b8b71003ce263b58e2238a8012003838e09a9f2201d818621788f227390c1003ce263b58e22)) (q (ReplayFast.packedGroup 5 0x1e98049005c00639fa5c63c19d16003800205f804e00a808a007805e00287921948ce22b19cf6345811e00b401300088a60014003072807e00181520008172008805e0038f06011804a1998012026803a041801604880ea00c812a0278a020478c4e29780b5005c0060038152008805e0128012026803a00081722b28f06011801e79b8ce243c90a60508b5a2bd8afe2c08016015880226b8089005c03601940130018666003804600fa7560f781220074003003992e00580fa03f813e00e8012012800202680de9d540170068322005403f1e68049003c07e018801e01283f60089faa017800e4ed803e05f806a120808900fc66e0fd806203d801e008805e2049cfa3388aca01b80526609d0e01c803e0858d1500fc03e861406301f804a0fd83e601d806205c407701d81720be88020224077008805d011c04607640731eb813501bc7ae05b4063826806101ae86e018406704b8061015c7ae02e40531eb80ad013c87a018403f7ff8e0601e90c2033403b05a816500dc4fe018402b21f8061009c0061e981c9005c02a04e40030008055001c066000c0c2001801603983d6000400f01681bd000c08e000811e029800603b805a01f800639f81be00580e6003832e0568081003cac600180f2248815e00580e60368a262a9a24a0388026018807201283d200fa23201a400300d800602a801603280020039045000c00204880d604a80ea04481aa00580ca2b280fa0244017005806e00e8076000814a00d8006021810202a812204584fa7c88126010804e04f80522b180c605d9ce9021c01600e80020558122045812901dc00200d8006042810604a812202a403b01b80160008156048803a04180a100ec01601b8002029811e055812213e803a455818e045a1720189f220528006013808a03b80f2393862e01a816a01f403b048810200e814501bc03600180aa005807e7ea814e01b8022063800632a814a045a172018811a3a390c67fd808a7f080f1010c12a35e810604088f100bcb5a2be810e27c8a9a35e40030108001005c076001803602a8016848893e411994608285f61078132021401700180da0c882062b28162021802e00580b2070402f00b8322081895e013883e17a80be02580d1058caca012866a0c88206313817a7f587dea2e816224282eea2b8d7a0138b0e2c5813243081fa38885fa741417b0128c4e19a832208180c6741802e0b68b022c5a6b604c820a9e085fa07e82ee7ed414b05e8156) (ReplayFast.packedGroup 2 0x23800601180020d1800e0028122012801e00983de016805d002c0120018e7e9718f06745815200380020118016392801a0078116220888e022805e0028ac601080a6047862e02d401b00180021949ce6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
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
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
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
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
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
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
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
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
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
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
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
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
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
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  intro h16 h30 h38 h56 h60 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28363 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,22,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1576,(zp true [26,28,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z174,(zp true [7,11] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1077,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z1077,Z1077⟩,⟨Z1755,(zp false [3,51] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨Z2831,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z344,(R (R (zp true [37,62] [16] 1 0 (by decide)) u38 38) u102 102),Z344,Z344⟩,⟨Z1185,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1185,Z1185⟩,⟨Z2049,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨bk107.2.2.2.1.2.2,(zp false [51,57,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,26,38] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z1321,Z1321⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z931 u84 84),(zp true [11,31,35] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1596,(R (zp true [28,31,59] [] 0 0 (by decide)) u60 60),Z1596,Z1596⟩,⟨Z2626,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1108,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1837,(zp false [9,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2850 56),(R (R (zp false [24,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [7,11,62] [] 0 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1205 56),(zp true [14,61,62] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,(zp false [3,18,51] [] 0 0 (by decide)),Z2176,Z2176⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z559,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z559,Z559⟩,⟨Z1365,(zp true [22,28,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 44 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z986 u84 84),(R (zp true [11,59,62] [] 0 0 (by decide)) u60 60),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1615,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1615,Z1615⟩,⟨bk113.2.2.1.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z272 u38 38),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1145 u94 94),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1882,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1882,Z1882⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z391,(zp true [7,14,31] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1241,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1241,Z1241⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1414,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2505 49),(zp false [9,17,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1004,(R (R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u38 38) u78 78) u84 84) u102 102),Z1004,Z1004⟩,⟨(R Z1647 u30 30),(R (R (R (zp true [37,41,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R Z2782 u120 120),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z322,(zp true [25,61] [16] 1 0 (by decide)),Z322,Z322⟩,⟨Z1164,(zp true [14,25,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2006,(R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u94 94),Z2006,Z2006⟩,⟨Z2987,(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z459,(zp true [7,21,61] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1286,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1286,Z1286⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1503,(zp true [25,31,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨Z2522,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z2522,Z2522⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 27 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,22,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1581,(zp true [26,31,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(zp true [7,26] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1090,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1090,Z1090⟩,⟨(R Z1779 u102 102),(zp false [6,9] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2836 u120 120),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z349,(zp true [61,62] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1189,(zp true [14,31,61] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u112 Z2080 112),(zp false [3,17,18] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.2.2.2.2,(zp false [54,57,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z512,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z512,Z512⟩,⟨Z1341,(zp true [21,41,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 35 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z936,(R (zp true [11,31,59] [] 0 0 (by decide)) u60 60),Z936,Z936⟩,⟨Z1602,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1602,Z1602⟩,⟨Z2662,(zp false [17,51,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1124,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1856,(zp false [17,51] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2856 56),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z366,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z366,Z366⟩,⟨(R u56 Z1210 56),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2199,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2199,Z2199⟩,bk45.2.2.1.2.2.1⟩,⟨⟨Z579,(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),Z579,Z579⟩,⟨Z1397,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1397,Z1397⟩,⟨(R u112 Z2478 112),(zp false [6,18,53] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z992,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1619,(R (zp true [31,59,62] [] 0 0 (by decide)) u60 60),Z1619,Z1619⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [21,26] [16] 1 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1149,(zp true [14,21,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1886,(R (R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92) u94 94),Z1886,Z1886⟩,⟨Z2952,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z400 u80 80),(zp true [7,14,62] [] 0 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1419,(zp true [22,41,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 61 2 (by decide)),Z139,Z139⟩,⟨Z1008,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u60 60) u102 102),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z329,(zp true [26,62] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1172,(zp true [14,26,28] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2025,(zp false [51,53] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2991,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z475,(zp true [7,22,31] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1301,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1301,Z1301⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u16 Z778 16),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1509,(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),Z1509,Z1509⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 30 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z904,(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),Z904,Z904⟩,⟨Z1585,(R (R (zp true [26,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1585,Z1585⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z191 u84 84),(R (R (zp true [7,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1095,Z1095⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2842 56),(zp false [23,39,53] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z353,(zp true [7,11,22] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1193,(R (R (zp true [14,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1193,Z1193⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1354 u92 92) u94 94),(R (zp true [22,25,59] [] 0 0 (by decide)) u60 60),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2329,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),Z2329,Z2329⟩,(R u112 (zu 63 1 [61,59,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z959,(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),Z959,Z959⟩,⟨Z1606,(zp true [28,38,61] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1131,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u78 78),Z1131,Z1131⟩,⟨Z1869,(zp false [18,24] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2860 56),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1217 56),(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2204,(zp false [3,23,30] [] 0 0 (by decide)),Z2204,Z2204⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1403,(zp true [22,31,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 55 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z996,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),Z996,Z996⟩,⟨Z1624,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1624,Z1624⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [22,25] [16] 1 0 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1153,(zp true [14,22,25] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1890,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1890,Z1890⟩,⟨Z2973,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R Z405 u80 80),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1267,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1267,Z1267⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z682 16),(zp true [11,14,26] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1427,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1427,Z1427⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 62 0 (by decide)),Z161,Z161⟩,⟨Z1057,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1057,Z1057⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [38,61,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u56 Z2796 56),(zp false [23,24,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z333,(R (R (zp true [31,37] [16] 1 0 (by decide)) u38 38) u102 102),Z333,Z333⟩,⟨Z1177,(zp true [14,26,61] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2035,(zp false [3,5,6] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2995,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z488,(zp true [7,22,62] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1306,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1306,Z1306⟩,⟨bk45.1.2.2.1.1,(zp false [5,18,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨(R u16 Z783 16),(zp true [11,21,22] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1515 u94 94),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 31 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z908,(zp true [11,28,31] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1589,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1589,Z1589⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,61] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1101,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u60 60) u78 78),Z1101,Z1101⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2846 56),(zp false [23,53,54] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z357,(zp true [7,11,31] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1197,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1197,Z1197⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1360,(zp true [22,26,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [5,53,63] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z980,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z980,Z980⟩,⟨Z1610,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1610,Z1610⟩,⟨bk49.2.2.1.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z261,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78),Z261,Z261⟩,⟨Z1140,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1140,Z1140⟩,⟨Z1876,(zp false [18,54] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.2.1.1,(R (R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z383,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z383,Z383⟩,⟨Z1222,(R (zp true [19,25,61] [] 0 0 (by decide)) u84 84),Z1222,Z1222⟩,⟨bk43.1.2.1.2.2.2,(R (R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R (zp true [22,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1000,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1000,Z1000⟩,⟨(R u16 Z1633 16),(R (R (zp true [37,38,41] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2759 u38 38),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z310,(R (zp true [22,59] [16] 1 0 (by decide)) u60 60),Z310,Z310⟩,⟨Z1157,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z1157,Z1157⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2982,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1279,(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u38 38) u84 84) u102 102),Z1279,Z1279⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [3,53,54] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z750,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),Z750,Z750⟩,⟨Z1477,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1477,Z1477⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [9,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 62 3 (by decide)),Z165,Z165⟩,⟨Z1070,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2807,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z340,(R (R (zp true [37,41] [16] 1 0 (by decide)) u38 38) u102 102),Z340,Z340⟩,⟨Z1181,(R (zp true [14,28,59] [] 0 0 (by decide)) u60 60),Z1181,Z1181⟩,⟨(R Z2044 u111 111),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2999,(zp false [39,53,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z500,(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),Z500,Z500⟩,⟨Z1311,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1311,Z1311⟩,⟨(R u45 Z2312 45),(zp false [5,20,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z791 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1572,(R (zp true [25,59,62] [] 0 0 (by decide)) u60 60),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 26 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u38 38) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1577,(zp true [26,28,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z176,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z176,Z176⟩,⟨Z1082,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨(R Z1756 u38 38),(zp false [3,54] [40] 1 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2833,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z345,(R (R (zp true [37,62] [32] 0 1 (by decide)) u38 38) u102 102),Z345,Z345⟩,⟨Z1186,(zp true [14,31,38] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R u56 Z2055 56),(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk107.2.2.2.1.2.1,(zp false [53,54,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1322,Z1322⟩,⟨bk109.1.2.1.2.2.2,(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z932 u84 84),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1599,(zp true [28,31,61] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨Z2628,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [11,37] [16] 0 0 (by decide)) u38 38) u102 102),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1111,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1111,Z1111⟩,⟨Z1849,(zp false [17,24] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2851 56),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1206,(R (R (R (zp true [19,21,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),Z1206,Z1206⟩,⟨Z2178,(zp false [3,18,53] [] 0 0 (by decide)),Z2178,Z2178⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z565,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z565,Z565⟩,⟨Z1371,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1371,Z1371⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,17,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z988,(zp true [11,61,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1616,(zp true [31,38,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z276,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Z276,Z276⟩,⟨(R Z1146 u94 94),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1883,(zp false [23,53] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z392,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u38 38) u102 102),Z392,Z392⟩,⟨(R (R Z1249 u84 84) u120 120),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1415,(R (zp true [22,38,59] [] 0 0 (by decide)) u60 60),Z1415,Z1415⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [9,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 61 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1005,(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1660,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u38 38) u102 102),Z1660,Z1660⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z323,(zp true [25,62] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1165,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1165,Z1165⟩,⟨Z2017,(zp false [30,51] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2988,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),Z2988,Z2988⟩⟩,⟨⟨Z466,(zp true [7,22,25] [] 0 0 (by decide)),Z466,Z466⟩,⟨Z1290,(zp true [21,25,26] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1504,(R (zp true [25,31,59] [] 0 0 (by decide)) u60 60),Z1504,Z1504⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,30,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 28 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,22,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1582,(zp true [26,31,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zp true [7,28] [32] 0 1 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1091,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),Z1091,Z1091⟩,⟨(R Z1780 u102 102),(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2837 u120 120),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z350,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z350,Z350⟩,⟨Z1190,(zp true [14,31,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2082,(zp false [3,17,23] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,28,59] [] 0 0 (by decide)) u60 60),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1342,(zp true [21,61,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 36 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z941,(zp true [11,31,61] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1603,(R (R (R (zp true [28,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z1603,Z1603⟩,⟨Z2668,(zp false [17,53,63] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1125,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1125,Z1125⟩,⟨Z1860,(zp false [17,53] [40] 1 0 (by decide)),Z1860,Z1860⟩,⟨(R u56 Z2857 56),(zp false [24,53,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1211 56),(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2201,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2201,Z2201⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,59,61] [] 0 0 (by decide)) u60 60),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1398,(zp true [22,31,38] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [6,18,54] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z993,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1620,(R (R (zp true [35,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1620,Z1620⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z296 u102 102),(zp true [21,28] [16] 1 0 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1150,(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),Z1150,Z1150⟩,⟨Z1887,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1887,Z1887⟩,⟨Z2963,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z2963,Z2963⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1421,(R (zp true [22,59,61] [] 0 0 (by decide)) u60 60),Z1421,Z1421⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 61 3 (by decide)),Z141,Z141⟩,⟨Z1009,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1009,Z1009⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2787,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z330,(zp true [28,31] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1173,(zp true [14,26,31] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2026,(zp false [51,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2992,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z477,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z477,Z477⟩,⟨Z1302,(zp true [21,26,41] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1510,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1510,Z1510⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z905,(zp true [11,26,31] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1586,(R (R (zp true [26,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1586,Z1586⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(R (zp true [7,59] [16] 1 0 (by decide)) u60 60),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1096,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78),Z1096,Z1096⟩,⟨bk43.1.1.2.2.1.2,(zp false [9,23] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 Z2843 56),(zp false [23,39,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z354,(zp true [7,11,25] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1194,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1194,Z1194⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,17,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u60 60),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z960,(R (R (zp true [11,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z960,Z960⟩,⟨Z1607,(R (zp true [28,41,59] [] 0 0 (by decide)) u60 60),Z1607,Z1607⟩,⟨(R (R Z2679 u84 84) u120 120),(zp false [18,23,30] [] 0 0 (by decide)),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z244,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1133,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1870,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1870,Z1870⟩,⟨(R u56 Z2864 56),(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u56 Z1219 56),(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2205,(zp false [3,23,51] [] 0 0 (by decide)),Z2205,Z2205⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1404,Z1404⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [6,24,54] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 55 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z997,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1625,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1625,Z1625⟩,⟨Z2731,(zp false [18,39,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z300,(zp true [22,26] [32] 0 0 (by decide)),Z300,Z300⟩,⟨Z1154,(zp true [14,22,26] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2976,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨Z406,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z406,Z406⟩,⟨Z1275,(R (R (R (zp true [19,37,41] [] 0 0 (by decide)) u38 38) u84 84) u102 102),Z1275,Z1275⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨(R Z696 u30 30),(zp true [11,14,28] [] 0 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1430,(zp true [25,26,38] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 6 (by decide)),Z162,Z162⟩,⟨Z1063,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1063,Z1063⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [59,61,62] [] 0 0 (by decide)) u60 60),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u56 Z2797 56),(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z334,(R (R (zp true [31,37] [32] 0 1 (by decide)) u38 38) u102 102),Z334,Z334⟩,⟨Z1178,(zp true [14,26,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2038,(zp false [3,5,23] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2996,(zp false [30,54,63] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z489,(zp true [7,25,26] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1307,(zp true [21,28,41] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z785 16),(zp true [11,21,25] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1516 u94 94),(R (R (zp true [25,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 11 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z926,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z926,Z926⟩,⟨Z1590,(R (zp true [26,59,61] [] 0 0 (by decide)) u60 60),Z1590,Z1590⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1102,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2847 56),(R (R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1198,(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),Z1198,Z1198⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,35,59] [] 0 0 (by decide)) u60 60),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1361,(R (zp true [22,26,59] [] 0 0 (by decide)) u60 60),Z1361,Z1361⟩,⟨(R u112 bk109.2.2.1.1.2 112),(R (R (zp false [6,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 42 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z983 u84 84),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1611,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1611,Z1611⟩,⟨bk49.2.1.2.2.2.2,(R (R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z268,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z268,Z268⟩,⟨(R Z1142 u94 94),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1879,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1879,Z1879⟩,⟨bk113.2.2.2.1.2.2,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z385,(zp true [7,14,22] [] 0 0 (by decide)),Z385,Z385⟩,⟨Z1229,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1229,Z1229⟩,⟨(R u43 Z2225 43),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1001,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1001,Z1001⟩,⟨(R u16 Z1642 16),(R (R (R (zp true [37,38,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2769,(zp false [20,23,53] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z319,(zp true [22,62] [16] 1 0 (by decide)),Z319,Z319⟩,⟨Z1158,(R (zp true [14,22,59] [] 0 0 (by decide)) u60 60),Z1158,Z1158⟩,⟨(R Z1939 u102 102),(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2983,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u94 94),Z2983,Z2983⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1281,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u60 60) u84 84),Z1281,Z1281⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,54,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z764,(zp true [11,14,61] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R Z1489 u30 30),(zp true [25,28,61] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 62 4 (by decide)),Z166,Z166⟩,⟨Z1071,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨Z1731,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1731,Z1731⟩,⟨Z2827,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z341,(R (R (zp true [37,41] [32] 0 1 (by decide)) u38 38) u102 102),Z341,Z341⟩,⟨Z1182,(zp true [14,28,61] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R Z2046 u111 111),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z501,(zp true [7,25,62] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1315,(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),Z1315,Z1315⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u16 Z794 16),(zp true [11,21,61] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1573,(zp true [26,28,31] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,22,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1578,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1578,Z1578⟩,⟨bk113.1.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z178,(zp true [7,25] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1083,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨Z1771,(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1771,Z1771⟩,⟨(R Z2834 u120 120),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z346,(R (zp true [59,62] [16] 1 0 (by decide)) u60 60),Z346,Z346⟩,⟨Z1187,(zp true [14,31,41] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u56 Z2059 56),(zp false [3,9,51] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.2.1.1,(zp false [53,54,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,26,61] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1323,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1323,Z1323⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 33 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z933 u84 84),(zp true [11,31,38] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1600,(zp true [28,31,62] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u56 Z2634 56),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,37] [32] 0 0 (by decide)) u38 38) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1114,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1114,Z1114⟩,⟨Z1850,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1850,Z1850⟩,⟨(R u56 Z2852 56),(R (R (zp false [24,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1207,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u60 60) u84 84),Z1207,Z1207⟩,⟨Z2180,(zp false [3,18,54] [] 0 0 (by decide)),Z2180,Z2180⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1383,(zp true [22,28,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u112 Z2472 112),(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 Z2472 112),(R u112 Z2472 112)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 10 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z990,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z990,Z990⟩,⟨Z1617,(R (zp true [31,41,59] [] 0 0 (by decide)) u60 60),Z1617,Z1617⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z285,(R (R (R (zp true [19,37] [32] 0 1 (by decide)) u38 38) u84 84) u102 102),Z285,Z285⟩,⟨(R Z1147 u94 94),(zp true [14,21,25] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1884,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1884,Z1884⟩,⟨Z2942,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z395,(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),Z395,Z395⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R (zp true [19,28,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u30 30)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1416,(zp true [22,38,61] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 61 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1006,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1006,Z1006⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z325,(zp true [26,28] [16] 1 0 (by decide)),Z325,Z325⟩,⟨Z1166,(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),Z1166,Z1166⟩,⟨Z2020,(zp false [30,54] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2989,(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z471,(zp true [7,22,26] [] 0 0 (by decide)),Z471,Z471⟩,⟨Z1292,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1292,Z1292⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [5,9,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1506,(zp true [25,31,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 28 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,25,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1583,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1583,Z1583⟩,⟨bk49.2.1.1.1.2.1,(R (R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z189,(zp true [7,31] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1093,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1781,(zp false [6,54] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2838 u120 120),(zp false [23,33,63] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z351,(zp true [7,11,14] [] 0 0 (by decide)),Z351,Z351⟩,⟨Z1191,(R (R (zp true [14,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1191,Z1191⟩,⟨(R u112 Z2084 112),(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,28,61] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1343,(zp true [22,25,31] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 36 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z957,(zp true [11,31,62] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1604,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1604,Z1604⟩,⟨(R Z2675 u120 120),(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1127,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),Z1127,Z1127⟩,⟨Z1862,(zp false [17,54] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2858 56),(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u56 Z1214 56),(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2202,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2202,Z2202⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z593,(R (zp true [7,59,62] [] 0 0 (by decide)) u60 60),Z593,Z593⟩,⟨Z1399,(R (zp true [22,31,59] [] 0 0 (by decide)) u60 60),Z1399,Z1399⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [6,18,63] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z994,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1622,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1622,Z1622⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (zp true [21,37] [16] 0 0 (by decide)) u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1151,(zp true [14,21,61] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1888,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1888,Z1888⟩,⟨Z2965,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),Z1254,Z1254⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,14,22] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1424,(R (zp true [22,59,62] [] 0 0 (by decide)) u60 60),Z1424,Z1424⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 61 4 (by decide)),Z158,Z158⟩,⟨Z1042,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R (R Z1676 u80 80) u92 92),(R (zp true [38,59,61] [] 0 0 (by decide)) u60 60),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u56 Z2790 56),(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z331,(R (R (zp true [28,37] [32] 0 1 (by decide)) u38 38) u102 102),Z331,Z331⟩,⟨Z1175,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1175,Z1175⟩,⟨Z2028,(zp false [53,54] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2993,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z478,(R (zp true [7,22,59] [] 0 0 (by decide)) u60 60),Z478,Z478⟩,⟨Z1304,(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),Z1304,Z1304⟩,⟨bk45.1.2.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u16 Z780 16),(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1513 u94 94),(R (R (zp true [25,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 31 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z906,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z906,Z906⟩,⟨Z1587,(R (R (R (zp true [26,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z1587,Z1587⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(R (zp true [7,59] [32] 0 1 (by decide)) u60 60),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1098,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1098,Z1098⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2844 56),(zp false [23,51,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1195,(R (R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z1195,Z1195⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,17,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,31,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [22,26,31] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,53,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z962,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z962,Z962⟩,⟨Z1608,(R (zp true [28,59,61] [] 0 0 (by decide)) u60 60),Z1608,Z1608⟩,⟨(R (R Z2680 u84 84) u120 120),(zp false [18,23,39] [] 0 0 (by decide)),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R (R (zp true [13,37] [16] 1 0 (by decide)) u38 38) u78 78) u102 102),Z247,Z247⟩,⟨Z1134,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1134,Z1134⟩,⟨Z1873,(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1873,Z1873⟩,⟨(R u56 Z2865 56),(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z380,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z380,Z380⟩,⟨(R u56 Z1220 56),(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2206,(zp false [3,23,63] [] 0 0 (by decide)),Z2206,Z2206⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1407 u92 92),(R (zp true [22,35,59] [] 0 0 (by decide)) u60 60),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 9 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z998,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1630,(zp true [35,38,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2734,(zp false [18,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z308,(zp true [22,28] [16] 1 0 (by decide)),Z308,Z308⟩,⟨Z1155,(zp true [14,22,28] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk45.1.2.1.1.1,(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2978,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1276,(R (R (R (R (zp true [19,37,59] [] 0 0 (by decide)) u38 38) u60 60) u84 84) u102 102),Z1276,Z1276⟩,⟨bk43.2.1.2.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨Z724,(zp true [11,14,31] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R Z1437 u60 60),(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 62 1 (by decide)),Z163,Z163⟩,⟨Z1065,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,9] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2802,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z2802,Z2802⟩⟩,⟨⟨Z335,(R (R (zp true [35,37] [32] 0 1 (by decide)) u38 38) u102 102),Z335,Z335⟩,⟨Z1179,(zp true [14,28,31] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z2041,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),Z2041,Z2041⟩,⟨Z2997,(zp false [39,51,53] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨Z495,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z495,Z495⟩,⟨Z1309,(R (zp true [21,28,59] [] 0 0 (by decide)) u60 60),Z1309,Z1309⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1517 u94 94),(R (zp true [25,38,59] [] 0 0 (by decide)) u60 60),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z927,(R (zp true [11,28,59] [] 0 0 (by decide)) u60 60),Z927,Z927⟩,⟨Z1591,(R (zp true [26,59,62] [] 0 0 (by decide)) u60 60),Z1591,Z1591⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,25] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1105,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1105,Z1105⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2848 56),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z359,(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),Z359,Z359⟩,⟨Z1200,(R (zp true [14,59,61] [] 0 0 (by decide)) u60 60),Z1200,Z1200⟩,⟨Z2155,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2155,Z2155⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1362,(zp true [22,26,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.2.1.2.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z984 u84 84),(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1612,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z1612,Z1612⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z269 u38 38),(zp true [14,25] [16] 1 0 (by decide)),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1143 u94 94),(R (R (R (zp true [14,19,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1880,(zp false [23,24] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z386,(zp true [7,14,25] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1230,(R (R (R (zp true [19,26,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),Z1230,Z1230⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨Z618,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [22,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 6 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 8 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1002,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1002,Z1002⟩,⟨Z1643,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u38 38) u102 102),Z1643,Z1643⟩,⟨Z2778,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z320,(zp true [25,28] [16] 1 0 (by decide)),Z320,Z320⟩,⟨Z1160,(zp true [14,22,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1996,(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),Z1996,Z1996⟩,⟨Z2984,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),Z2984,Z2984⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u38 38) u102 102),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1283,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u60 60) u84 84),Z1283,Z1283⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,6,18] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z767,(zp true [11,14,62] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R Z1490 u30 30),(zp true [25,31,35] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [9,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 62 5 (by decide)),Z167,Z167⟩,⟨Z1072,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨Z1745,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1745,Z1745⟩,⟨Z2828,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨Z342,(R (R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u60 60) u102 102),Z342,Z342⟩,⟨Z1183,(zp true [14,28,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨(R Z2047 u111 111),(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk107.2.2.2.2.1.1,(zp false [51,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z505,(zp true [7,26,28] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1316,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1316,Z1316⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩,⟨⟨(R (R u16 Z802 16) u48 48),(zp true [11,21,62] [] 0 0 (by decide)),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1574,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1574,Z1574⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,22,59] [] 0 0 (by decide)) u60 60),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1579,(R (zp true [26,31,59] [] 0 0 (by decide)) u60 60),Z1579,Z1579⟩,⟨Z2575,(zp false [17,23,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z182,(zp true [7,26] [16] 1 0 (by decide)),Z182,Z182⟩,⟨Z1089,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨(R Z1778 u102 102),(zp false [5,53] [40] 1 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2835 u120 120),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z347,(R (zp true [59,62] [32] 0 1 (by decide)) u60 60),Z347,Z347⟩,⟨Z1188,(R (zp true [14,31,59] [] 0 0 (by decide)) u60 60),Z1188,Z1188⟩,⟨(R u56 Z2068 56),(zp false [3,9,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.1.2.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,26,62] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),Z1327,Z1327⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(zp true [11,31,41] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1601,(R (zp true [28,35,59] [] 0 0 (by decide)) u60 60),Z1601,Z1601⟩,⟨(R u56 Z2647 56),(zp false [17,30,51] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1122,(R (R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u38 38) u60 60) u78 78) u102 102),Z1122,Z1122⟩,⟨Z1853,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1853,Z1853⟩,⟨(R u56 Z2853 56),(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z365,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z365,Z365⟩,⟨(R u56 Z1208 56),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2195,(zp false [3,18,63] [] 0 0 (by decide)),Z2195,Z2195⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z577 16),(zp true [7,38,61] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1385,(R (zp true [22,28,59] [] 0 0 (by decide)) u60 60),Z1385,Z1385⟩,⟨(R u112 Z2475 112),(zp false [6,18,33] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z991,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1618,(R (zp true [31,59,61] [] 0 0 (by decide)) u60 60),Z1618,Z1618⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [18,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [21,25] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1148,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z1148,Z1148⟩,⟨Z1885,(zp false [24,54] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2946,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z398,(zp true [7,14,61] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R Z1251 u120 120),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u30 30)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1418,(R (zp true [22,41,59] [] 0 0 (by decide)) u60 60),Z1418,Z1418⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 7 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1007,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1007,Z1007⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u38 38) u60 60) u102 102),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2785 u102 102),(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z328,(R (R (zp true [26,37] [32] 0 1 (by decide)) u38 38) u102 102),Z328,Z328⟩,⟨Z1167,(zp true [14,25,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2021,(zp false [33,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2990,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z472,(zp true [7,22,28] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1293,(R (zp true [21,25,59] [] 0 0 (by decide)) u60 60),Z1293,Z1293⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (R (zp true [11,19,37] [] 0 0 (by decide)) u38 38) u84 84) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,(zp true [25,31,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk49.1.2.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 28 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z894,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z894,Z894⟩,⟨Z1584,(R (zp true [26,35,59] [] 0 0 (by decide)) u60 60),Z1584,Z1584⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [7,37] [16] 1 0 (by decide)) u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1094,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨(R Z1782 u102 102),(zp false [9,17] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2841 56),(zp false [23,39,51] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z352,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z352,Z352⟩,⟨Z1192,(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),Z1192,Z1192⟩,⟨(R u112 Z2093 112),(zp false [3,17,30] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,28,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1353,(zp true [22,25,41] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z958,(R (R (zp true [11,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z958,Z958⟩,⟨Z1605,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1605,Z1605⟩,⟨(R (R Z2676 u84 84) u120 120),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1128,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u60 60) u78 78),Z1128,Z1128⟩,⟨Z1867,(zp false [18,23] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2859 56),(R (R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1216 56),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2203,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2203,Z2203⟩,bk109.2.2.2.1.1⟩,⟨⟨Z606,(zp true [7,61,62] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1400,(zp true [22,31,61] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 3 (by decide)),Z88,Z88⟩,⟨Z995,(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z995,Z995⟩,⟨Z1623,(R (R (R (zp true [35,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z1623,Z1623⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [18,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [21,37] [32] 0 1 (by decide)) u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1152,(zp true [14,21,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1889,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1889,Z1889⟩,⟨(R Z2970 u60 60),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1255,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u60 60) u84 84),Z1255,Z1255⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R Z665 u78 78),(zp true [11,14,25] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1425,(zp true [22,61,62] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk113.1.1.2.2.1,(R (R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 61 5 (by decide)),Z160,Z160⟩,⟨Z1044,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (zp true [38,59,62] [] 0 0 (by decide)) u60 60),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2795 56),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z332,(zp true [28,62] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1176,(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),Z1176,Z1176⟩,⟨Z2032,(zp false [53,57] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2994,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u94 94),Z2994,Z2994⟩⟩,⟨⟨Z480,(zp true [7,22,61] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1305,(zp true [21,26,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk45.2.1.1.1.1,(zp false [5,18,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1514 u94 94),(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 31 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z907,(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),Z907,Z907⟩,⟨Z1588,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1588,Z1588⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z194,(zp true [7,61] [16] 1 0 (by decide)),Z194,Z194⟩,⟨Z1099,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2845 56),(zp false [23,51,54] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z356,(zp true [7,11,28] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1196,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1196,Z1196⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,31,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk45.2.2.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z979,(R (R (R (zp true [11,37,59] [] 0 0 (by decide)) u38 38) u60 60) u102 102),Z979,Z979⟩,⟨Z1609,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1609,Z1609⟩,⟨Z2681,(zp false [18,23,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z249,(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u38 38) u78 78) u102 102),Z249,Z249⟩,⟨Z1137,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1137,Z1137⟩,⟨Z1875,(zp false [18,51] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2893,(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z382,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z382,Z382⟩,⟨(R u56 Z1221 56),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u60 60) u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1408 u92 92),(zp true [22,35,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z999,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z999,Z999⟩,⟨(R u16 Z1631 16),(R (zp true [35,59,61] [] 0 0 (by decide)) u60 60),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2749 56),(zp false [18,51,54] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z309,(R (R (zp true [22,37] [32] 0 1 (by decide)) u38 38) u102 102),Z309,Z309⟩,⟨Z1156,(zp true [14,22,31] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R Z1913 u38 38),(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2979,(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u60 60) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1278,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u38 38) u84 84) u102 102),Z1278,Z1278⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1466,(zp true [25,26,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 62 2 (by decide)),Z164,Z164⟩,⟨Z1067,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,18] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2804,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2804,Z2804⟩⟩,⟨⟨Z336,(R (R (zp true [37,38] [32] 0 1 (by decide)) u38 38) u102 102),Z336,Z336⟩,⟨Z1180,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1180,Z1180⟩,⟨(R Z2043 u111 111),(zp false [3,5,53] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2998,(zp false [39,51,54] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z499,(zp true [7,25,38] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1310,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1310,Z1310⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z789 16),(zp true [11,21,41] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1518,(R (zp true [25,59,61] [] 0 0 (by decide)) u60 60),Z1518,Z1518⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z930 u84 84),(zp true [11,28,62] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1592,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1592,Z1592⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1107,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78),Z1107,Z1107⟩,⟨Z1833,(zp false [9,51] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2849 56),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z360,(zp true [7,11,61] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1201,(R (zp true [14,59,62] [] 0 0 (by decide)) u60 60),Z1201,Z1201⟩,⟨Z2175,(zp false [3,18,30] [] 0 0 (by decide)),Z2175,Z2175⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1363,(zp true [22,28,31] [] 0 0 (by decide)),Z1363,Z1363⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 44 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z985 u84 84),(R (zp true [11,59,61] [] 0 0 (by decide)) u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1614,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1614,Z1614⟩,⟨bk49.2.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z270 u38 38),(R (R (zp true [14,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1144,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u84 84),Z1144,Z1144⟩,⟨Z1881,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1881,Z1881⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z389,(zp true [7,14,26] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1235,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u84 84),Z1235,Z1235⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1412,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1412,Z1412⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1003,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),Z1003,Z1003⟩,⟨(R u16 Z1645 16),(R (R (zp true [37,38,62] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92) u94 94),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z321,(R (zp true [25,59] [16] 1 0 (by decide)) u60 60),Z321,Z321⟩,⟨Z1161,(zp true [14,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2000,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),Z2000,Z2000⟩,⟨Z2985,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),Z2985,Z2985⟩⟩,⟨⟨Z455,(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),Z455,Z455⟩,⟨Z1284,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u84 84),Z1284,Z1284⟩,⟨bk107.2.1.2.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1492,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2521 113),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [7,11] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1076,(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1076,Z1076⟩,⟨(R Z1754 u38 38),(zp false [3,30] [40] 1 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2830,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z343,(R (R (zp true [37,61] [32] 0 1 (by decide)) u38 38) u102 102),Z343,Z343⟩,⟨Z1184,(zp true [14,31,35] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R Z2048 u111 111),(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.2.2.1.2,(zp false [51,54,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1317,Z1317⟩,⟨bk109.2.1.1.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,22,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1575,(R (zp true [26,28,59] [] 0 0 (by decide)) u60 60),Z1575,Z1575⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 24 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
